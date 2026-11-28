---
title: "#explode, eval% and small elaborators"
kind: api
modules:
  - Mathlib.Tactic.Explode
  - Mathlib.Tactic.Explode.Datatypes
  - Mathlib.Tactic.Explode.Pretty
  - Mathlib.Tactic.Eval
  - Mathlib.Tactic.FastInstance
  - Mathlib.Tactic.FBinop
  - Mathlib.Tactic.HigherOrder
  - Mathlib.Tactic.Eqns
  - Mathlib.Tactic.IrreducibleDef
  - Mathlib.Tactic.ExtendDoc
explains:
  E2: [Mathlib.Explode.explode, Mathlib.Explode.explodeCore, Mathlib.Explode.Entry, Mathlib.Explode.Status, Mathlib.Meta.elabEvalExpr, Mathlib.Elab.FastInstance.elabFastInstance, FBinopElab.SRec, Mathlib.Tactic.mkHigherOrderType, Mathlib.Tactic.mkComp, eqnsAttribute]
  E1: auto
families: []
requires: [V00]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## #explode, eval% and small elaborators

### Overview

This section explains a group of small tools of the library. The command `#explode` shows a proof term as a table of steps, in the style of a Fitch proof. The term elaborator `eval% e` computes the value of $e$ when the file is elaborated and puts the value into the term. The elaborator `fast_instance%` rewrites an instance into a nested application of constructors, so that the unifier compares instances fast. The elaborator `fbinop%` builds notation such as the product of sets. The attribute `@[higher_order]` turns a lemma $\forall x,\ f (g\, x) = h\, x$ into the lemma $f \circ g = h$. The attribute `@[eqns]` replaces the equation lemmas of a definition. The command `irreducible_def` makes a definition that does not unfold, and `extend_docs` adds text to the doc string of a declaration.

None of these tools proves a theorem of mathematics. They change how a proof term is shown, how a term is built, or which lemmas `rw` and `simp` see. The section tells what each tool does and where the user meets it.

### The library around it

#### The table of #explode

The command `#explode e` takes a theorem name or a term. For a theorem, it takes the value of the declaration. Then `Mathlib.Explode.explode` turns the term into a value of `Mathlib.Explode.Entries`, a list of rows. Each row is a `Mathlib.Explode.Entry`. It has the type of the subterm, the number of the row, the depth of nesting, a `Mathlib.Explode.Status`, the name of the step, and the list of the rows that the step uses. The function `Mathlib.Explode.entriesToMessageData` of `Mathlib.Tactic.Explode.Pretty` prints the table, and `Mathlib.Explode.padRight` aligns the columns.

The table has four columns: the number of the step, the steps that it uses, the rule, and the statement. For `#explode iff_of_true`, the last rows are as follows.

```lean
4│         │ x✝        │ ┌ a
5│4,3      │ ∀I        │ a → b
6│         │ x✝        │ ┌ b
7│6,2      │ ∀I        │ b → a
8│5,7      │ Iff.intro │ a ↔ b
```

Row 4 opens a box with the hypothesis $a$. Row 5 closes it with the rule `∀I`, the introduction of an implication, from row 4 and the proof `hb` of $b$ in row 3. Row 8 applies `Iff.intro` to rows 5 and 7.

#### How the term is split

The function `Mathlib.Explode.explodeCore` reads the term by its form.

1. A lambda `fun h : p => s` gives a row for the hypothesis `h`, the rows of the body $s$ at a greater depth, and a row `∀I`. The status `Mathlib.Explode.Status.intro` draws the box `┌`. At the top of the term, the status `sintro` keeps the bound variables at depth 0, so that the table does not move to the right for each argument of the theorem.
2. An application `f a₁ … aₙ` with a constant `f` gives a row with the name of `f`, which uses the rows of the arguments. If `f` is a local hypothesis or a lambda, the rule is `∀E`, the elimination of an implication or of a universal statement.
3. A `let` gives the rows of the value, and the variable becomes a synonym of the row of the value, through `Mathlib.Explode.Entries.addSynonym`.
4. Any other term, such as a constant or a variable, gives one row with no dependencies.

By default, `explode` keeps only the subterms that are proofs. So the arguments that are data, such as the variables $x$ and $y$ of `foo x y pA pB`, do not appear in the column of dependencies. When the same subterm appears twice, `Mathlib.Explode.Entries.find?` finds the old row, so it is printed once.

#### eval%

The term `eval% e` of `Mathlib.Tactic.Eval` evaluates $e$ in the interpreter, and puts the result back into the term as an expression. The function `Mathlib.Meta.elabEvalExpr` does this, and it needs an instance of the class `ToExpr` for the type of $e$. For example, in `example : 2 ^ 10 = eval% 2 ^ 10`, the goal becomes `2 ^ 10 = 1024`. The result is a literal, so a proof must still show the equality, for example by `norm_num` or `rfl`. The value is computed by code, not by the kernel, so `eval%` gives no proof of its own.

#### fast_instance% and inferInstanceAs%

An instance that is built by a function, such as `Function.Injective.ring`, is a large term. When Lean checks that its field `toSemiring` equals another instance of `Semiring`, it must unfold this term, which can be slow. The elaborator `fast_instance% inst` of `Mathlib.Tactic.FastInstance` replaces `inst` by a nested application of the constructors of the class. The function `Mathlib.Elab.FastInstance.elabFastInstance` does the work. For each field that is an instance, it first tries to find an instance by synthesis. If it finds one, it checks that the found instance is equal by definition to the field, and it uses the found instance. Else it reduces the field to a constructor and continues inside it. A field that is a proof stays as it is.

So in `instance instRing : Ring X := fast_instance% Function.Injective.ring ..`, the field `toSemiring` of the result is the instance `instSemiring` of the context, and the unifier sees this at once. The term `inferInstanceAs% A` is short for `fast_instance% inferInstanceAs A`. The linter option `linter.fast_instance_existing` warns when an instance of the class already exists, because then `inferInstance` is enough.

#### fbinop%

The term `fbinop% f x y` of `Mathlib.Tactic.FBinop` elaborates `f x y` for $x$ of type $S\ \alpha$ and $y$ of type $S'\ \beta$, where $S$ and $S'$ are type constructors, such as `Set` and `Finset`. It finds the smallest common constructor and inserts the coercions. A value of `FBinopElab.SRec` stores such a constructor: a constant with its arguments, with the last type argument removed. The main use is the product notation `s ×ˢ t` for sets and finsets. With `s : Finset α` and `t : Set β`, the product is a `Set (α × β)`, because a finset coerces to a set. The function `FBinopElab.elabBinOp` copies the method of the `binop%` elaborator of Lean, with the type constructor in place of the type.

#### The attribute higher_order

The attribute `@[higher_order]` of `Mathlib.Tactic.HigherOrder` applies to a lemma of the form $\forall x,\ f (g\, x) = h\, x$. It adds the lemma $f \circ g = h$. The function `Mathlib.Tactic.mkComp` reads the term $f (g (h'\, x))$ as the composition $f \circ g \circ h'$, and it gives `id` for the term $x$ itself. It fails when $x$ occurs inside one of the functions. The function `Mathlib.Tactic.mkHigherOrderType` builds the new statement. The proof is `funext` followed by the old lemma. The new lemma has the name of the old lemma with a prime, or a name that the user gives with `@[higher_order name]`. If the old lemma is a `simp` lemma or a `functor_norm` lemma, the new one is too. The extension `Mathlib.Tactic.higherOrderAttr` stores the names.

For example, from the lemma $\forall l,\ \mathrm{map}\ g\ (\mathrm{map}\ f\ l) = \mathrm{map}\ (g \circ f)\ l$ about the map of lists, the attribute gives $\mathrm{map}\ g \circ \mathrm{map}\ f = \mathrm{map}\ (g \circ f)$, which `simp` can use on a composition with no argument.

#### The attribute eqns

The equation lemmas of a definition are the lemmas that `rw [f]`, `unfold f` and `simp [f]` use. Lean makes them from the definition. The attribute `attribute [eqns h₁ h₂] f` of `Mathlib.Tactic.Eqns` replaces them by the lemmas $h_1$ and $h_2$. The map `eqnsAttribute` stores the lemmas of each declaration. Then the module registers a function with Lean, which returns these lemmas when Lean asks for the equations of `f`. The lemmas should be in the form `f x₁ … xₙ = …`, with `f` applied to all its arguments. For example, with `transpose_apply : transpose A i j = A j i` as the equation of `transpose`, `rw [transpose]` needs the full application `transpose A i j`, so a goal about `transpose A` alone needs `funext` first.

#### irreducible_def and extend_docs

The command `irreducible_def foo := v` of `Mathlib.Tactic.IrreducibleDef` makes a constant `foo` and a theorem `foo_def : foo = v`. The constant does not unfold to $v$: it is the value of an opaque constant, so a proof must use `foo_def`. The form `irreducible_def foo (lemma := h) := v` names the theorem `h`. The command is deprecated in Mathlib, and the replacement is `@[no_expose] def`.

The command `extend_docs decl before "s₁" after "s₂"` of `Mathlib.Tactic.ExtendDoc` adds the string $s_1$ at the start and $s_2$ at the end of the doc string of `decl`. At least one of the two parts must be present. It is used when a later file adds a feature to a tactic, and the doc string should mention it.

#### Common errors

1. `eval% e` fails with a message that no instance of `ToExpr` exists. The value of $e$ must be turned back into a term. Use a type with a `ToExpr` instance, such as `ℕ`, `ℤ`, `String` or a list of these, or derive one with `deriving ToExpr`.
2. `fast_instance%` fails with "Provided instance does not reduce to a constructor application". The class is not a structure, or the term does not reduce at reducible transparency. Define the instance with a separate `instance` command, or unfold the term by hand.
3. `@[higher_order]` fails with "not an equality" or "mkComp failed occurs check". The lemma must end in an equality, and the variable must occur only as the last argument of the last function on each side. Restate the lemma so that both sides have the form $f (g\, x)$.

### Exercises

1. (A) Write the table of `#explode` for the term `fun (h : p ∧ q) => And.intro h.2 h.1`, with the rules `∀I`, `And.right`, `And.left` and `And.intro`.
2. (A) Give the lemma that `@[higher_order]` makes from $\forall x,\ \mathrm{succ} (\mathrm{succ}\ x) = x + 2$ over `ℕ`.
3. (B) Explain why `mkComp` must fail on the term $f\,x\,(g\,x)$ with the variable $x$, and give the lemma that a user can state in its place.
4. (B) Show that two terms of type `Ring X` that are built in different ways can have the same fields but need a long unfolding to be seen as equal. Explain how `fast_instance%` makes the check short.
5. (B) For `s : Finset ℕ` and `t : Set ℕ`, give the type of `s ×ˢ t` and the coercion that `fbinop%` inserts.
6. (C) Prove that from an irreducible constant `foo` with `foo_def : foo = v`, each statement $P(v)$ gives $P(\mathrm{foo})$. Explain why `rfl` cannot prove `foo = v` while `foo_def` can.

### Reference

<?reference?>

---
title: The inclusion tactic
kind: api
modules:
  - Mathlib.Tactic.Inclusion.Core.ToSet
  - Mathlib.Tactic.Inclusion.Core.Types
  - Mathlib.Tactic.Inclusion.Core.Expr
  - Mathlib.Tactic.Inclusion.Core.DiscrTreeExt
  - Mathlib.Tactic.Inclusion.Core.Extensions
  - Mathlib.Tactic.Inclusion.Core.Inclusion
  - Mathlib.Tactic.Inclusion.Core.Core
  - Mathlib.Tactic.Inclusion.Core.Elab
  - Mathlib.Tactic.Inclusion.ExtensionAPI.Basic
  - Mathlib.Tactic.Inclusion.ExtensionAPI.Attr
  - Mathlib.Tactic.Inclusion.Extension.Core.Core
  - Mathlib.Tactic.Inclusion.Extension.Core.Init
explains:
  E2: [Inclusion.IntervalBool.and_mem, Inclusion.true_of_mem_intervalBool_eq_true, Inclusion.Cover.mem_coverMap]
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

## The inclusion tactic

### Overview

The tactic `inclusion` proves a proposition by computation of enclosures. An enclosure of a term $e$ is a set $S$ from a class of sets that a computer can handle, with a proof of $e \in S$. For a real term, $S$ is often an interval with rational endpoints. For a proposition, $S$ is one of three values: "true", "false" or "unknown". The tactic builds an enclosure for each subterm of the goal, from the leaves to the root. When the enclosure of the goal is "true", the goal holds, and the kernel checks this by evaluation.

This section is about the general frame: the classes that link a computable type to sets, the data of an enclosure, the two phases of the tactic, and the attributes that add new rules. The next section is about the families of rules for intervals of integers and of dyadic rationals, and about the tactic `dyadic_interval` that uses them. The frame has no fixed type of numbers. Each family of rules adds a type of sets and the rules for it.

### The library around it

#### Sets that a computer can handle

The module `Mathlib.Tactic.Inclusion.Core.ToSet` holds the classes of the frame. An instance of `Inclusion.ToSet` for a pair of types $I_\alpha$ and $\alpha$ gives a map `Inclusion.ToSet.toSet` from $I_\alpha$ to `Set α`. The type $I_\alpha$ is computable, for example intervals with dyadic endpoints, and $\alpha$ is the type of the user, for example `ℝ`. With this instance, $x \in s$ for $x : \alpha$ and $s : I_\alpha$ means $x \in \mathrm{toSet}(s)$. The lemma `Inclusion.ToSet.mem_def` states this. The lemma `Inclusion.ToSet.mem_of_eq_of_mem` moves an enclosure along an equality.

Three classes add operations on the sets.

| Lean name | Operation | Law |
| --- | --- | --- |
| `Inclusion.Univ` | an element `univ` | $x \in \mathrm{univ}$ for each $x$ (`Inclusion.Univ.mem_univ`) |
| `Inclusion.Refine` | `refine s t` | $x \in s \to x \in t \to x \in \mathrm{refine}(s, t)$ (`Inclusion.Refine.mem_refine`) |
| `Inclusion.Coarsen` | `coarsen s t` | $x \in s \to x \in \mathrm{coarsen}(s, t)$, and the same for $t$ |

So `refine` encloses the intersection and `coarsen` encloses the union. The tactic uses `univ` for a variable with no hypothesis, `refine` to merge two hypotheses about one variable, and `coarsen` to merge the results on the pieces of a cover. The two laws of `Inclusion.Coarsen` are `Inclusion.Coarsen.mem_coarsen_left` and `Inclusion.Coarsen.mem_coarsen_right`.

A structure `Inclusion.Cover` gives a way to split a set into pieces. It has a function `coverMap s F`, which evaluates an enclosure function $F$ on each piece of a cover of $s$ and merges the results with `coarsen`. Its law is `Inclusion.Cover.mem_coverMap`: if $x \in s$, and if $y \in F(t)$ for each $t$ with $x \in t$, then $y \in \mathrm{coverMap}(s, F)$. The law is all that the tactic needs. It does not need the list of pieces, so a cover can be a recursive function that the kernel evaluates fast.

#### Three values for a proposition

A proposition has the enclosure type `Inclusion.IntervalBool`, with the constructors `true`, `false` and `undetermined`. The map `Inclusion.IntervalBool.toPropSet` sends them to the sets $\{\mathrm{True}\}$, $\{\mathrm{False}\}$ and $\{\mathrm{True}, \mathrm{False}\}$. So $p \in \mathrm{true}$ is equivalent to $p$ (`Inclusion.IntervalBool.mem_true_iff`), $p \in \mathrm{false}$ is equivalent to $\lnot p$ (`Inclusion.IntervalBool.mem_false_iff`), and each $p$ is in `undetermined` (`Inclusion.IntervalBool.mem_undetermined`).

The connectives have their versions on three values: `Inclusion.IntervalBool.not`, `Inclusion.IntervalBool.and` and `Inclusion.IntervalBool.or`. This is the logic of Kleene. The law of the conjunction is `Inclusion.IntervalBool.and_mem`: if $p \in a$ and $q \in b$, then $p \land q \in a \mathbin{\mathrm{and}} b$. Proof sketch: if $a$ or $b$ is `false`, then $p$ or $q$ is false, so $p \land q$ is false and the value `false` is correct. If both are `true`, then $p$ and $q$ hold. In each other case the value is `undetermined`, which holds each proposition. The laws `Inclusion.IntervalBool.or_mem` and `Inclusion.IntervalBool.not_mem` have the same form and the same kind of proof. The function `Inclusion.IntervalBool.union` is the `coarsen` of this type: it keeps a value when both values agree, and else gives `undetermined`.

The last step of the tactic is `Inclusion.true_of_mem_intervalBool_eq_true`: if $p \in b$ and $b = \mathrm{true}$, then $p$. The proof is one line: rewrite $b$ with the equality and apply `Inclusion.IntervalBool.mem_true_iff`. The equality $b = \mathrm{true}$ is proved by reflection, through the test `Inclusion.IntervalBool.isTrue`: the kernel computes $b$.

#### The data of an enclosure

The module `Mathlib.Tactic.Inclusion.Core.Types` holds the data. An `Inclusion.IType` records the element type, the set type and the instance of `Inclusion.ToSet`. An `Inclusion.IExpr` is a term with its `Inclusion.IType`. An `Inclusion.ExprInclusion` is the result for one term $e$: a term for the set and a proof of $e \in$ set. The structure `Inclusion.ExprInclusionBody` is the same data while it is under construction.

An `Inclusion.IVar` is an inclusion variable: an atom of the goal, such as a real variable $x$, with a variable for its set and a variable for the proof of $x \in$ set. It can also carry a cover. The tactic first builds the enclosure of the goal as a function of these variables. Then it fills each variable with an enclosure from the hypotheses. This gives two monads: `Inclusion.InclusionM` for the first phase and `Inclusion.HypothesisM` for the second. The module `Mathlib.Tactic.Inclusion.Core.Expr` holds small helpers, such as `Inclusion.toSetMem?`, which reads a term of the form $x \in s$, and `Inclusion.IType.synthRefine`, `Inclusion.IType.synthCoarsen` and `Inclusion.IType.synthUniv`, which find the instances.

#### Families and extensions

The rules come in families. The module `Mathlib.Tactic.Inclusion.Core.Extensions` defines `Inclusion.InclusionFamily`, made by `Inclusion.registerInclusionFamily`, with a name such as `core` or `interval_dyadic_real`. A family holds two kinds of rules. An `Inclusion.InclusionExt` takes a term and returns its enclosure body, with recursive calls on the subterms. An `Inclusion.HypothesisExt` takes a hypothesis and adds an enclosure for an inclusion variable. The rules are stored in discrimination trees by the pattern of the term, with the helpers of `Mathlib.Tactic.Inclusion.Core.DiscrTreeExt` such as `DiscrTreeExt.EnvExt.register`. A family can also declare a parameter, as an `Inclusion.InclusionParamDecl` in `Inclusion.inclusionParamExt`, such as a precision.

The module `Mathlib.Tactic.Inclusion.Extension.Core.Init` makes the family `core` as `Inclusion.coreFamily`. The module `Mathlib.Tactic.Inclusion.Extension.Core.Core` gives it rules for the connectives and for membership, such as `Inclusion.andHyp`, which splits a hypothesis $p \land q$ into two hypotheses, and `Inclusion.instMembershipHyp`.

The module `Mathlib.Tactic.Inclusion.ExtensionAPI.Attr` gives the attributes. The attributes `inclusion_ext` and `hypothesis_ext` register a rule written as a program. The attributes `inclusion_op` and `hypothesis_op` make a rule from a theorem, with no program. A theorem for `inclusion_op` ends with $e \in I$, and each hypothesis $x \in X$ becomes a recursive call on $x$. For example, a theorem with the hypotheses $x \in I$ and $y \in J$ and the conclusion $x + y \in I + J$ becomes the rule for sums. A theorem for `hypothesis_op` has one hypothesis that is not an inclusion, such as $x \le y$, and it gives an enclosure for $x$. The functions `Inclusion.deriveInclusionOp` and `Inclusion.deriveHypothesisOp` run such theorems. The attribute `inclusion_param` declares a parameter. The module `Mathlib.Tactic.Inclusion.ExtensionAPI.Basic` holds safe helpers for rule writers, such as `Inclusion.addInclusionHyp` and `Inclusion.InclusionM.getParam`.

#### The run of the tactic

The module `Mathlib.Tactic.Inclusion.Core.Inclusion` holds the two phases. The function `Inclusion.toExprInclusion` builds the enclosure of the goal in the first phase. It tries the rules of the enabled families on the head of the term. When no rule applies, the term becomes an inclusion variable. The function `Inclusion.collectHyps` runs the second phase: it passes each hypothesis of the context to `Inclusion.runHypothesisExts`. Then `Inclusion.combineHypBodies` merges all the enclosures of one variable with `refine`. A variable with no enclosure gets `univ`.

The module `Mathlib.Tactic.Inclusion.Core.Core` holds `Inclusion.inclusionCore`, which runs both phases and checks the result. The configuration `Inclusion.InclusionConfig` has the families, the values of the parameters, and two flags. The check `Inclusion.compileInclusionCheck` first evaluates the closed term of type `Inclusion.IntervalBool` with compiled code. If the value is `true`, `Inclusion.mkInclusionTrueProof` makes the proof by reflection, and the kernel computes the value again. If the value is `false`, the tactic reports that the goal is false at the computed enclosures. The flag `kernel` skips the compiled check. The flag `native` trusts the compiled result, and so adds the compiler to the trusted code.

The module `Mathlib.Tactic.Inclusion.Core.Elab` holds the syntax. The call `inclusion [core, fam, x := e]` enables the families and sets the parameter $x$ to $e$. The call `inclusion? [...]` runs the compiled check only, and reports success or failure. It is fast, so it helps to choose the families and the parameters.

#### Common errors

1. The goal is true, but the tactic reports that the check failed. An enclosure is wider than the true range, because the same variable occurs twice: for $x \in [0, 1]$, the enclosure of $x - x$ is $[-1, 1]$, not $\{0\}$. Rewrite the term to use each variable once, or split the variable with a cover parameter.
2. The family `core` is not in the list. Then a goal $p \land q$ has no rule, and it becomes one opaque variable. Put `core` first in the list.
3. A hypothesis bounds a term that is not an atom of the goal, such as $|x| \le 1$ when the goal uses $x$. The hypothesis rules give enclosures only to the inclusion variables. State the hypothesis on the atom.

### Exercises

1. (A) Write the truth table of `Inclusion.IntervalBool.or` that makes `Inclusion.IntervalBool.or_mem` true, and check that no entry can be sharper.
2. (A) Prove `Inclusion.IntervalBool.not_mem` from the definition of `Inclusion.IntervalBool.toPropSet`.
3. (B) Show that for $x \in [0, 1]$ the interval rules give $x (1 - x) \in [0, 1]$, while the true range is $[0, 1/4]$. Explain the difference.
4. (B) Show that `Inclusion.Cover.mem_coverMap` follows from the laws of `Inclusion.Coarsen` when the cover of $s$ is a finite list of sets whose union contains $s$.
5. (C) Prove: if each rule of a family is correct, then the enclosure that `Inclusion.toExprInclusion` builds for a term $e$ contains the value of $e$ at each point that satisfies the hypotheses.

### Reference

<?reference?>

---
title: Attributes, maintenance and the base of the tactics
kind: api
modules:
  - Mathlib.Tactic
  - Mathlib.Tactic.Common
  - Mathlib.Tactic.Core
  - Mathlib.Tactic.Attr.Register
  - Mathlib.Tactic.Attr.Core
  - Mathlib.Tactic.CrossRefAttribute
  - Mathlib.Tactic.AdaptationNote
  - Mathlib.Tactic.DeprecateTo
  - Mathlib.Tactic.DuplicateDecls
  - Mathlib.Tactic.DefEqAbuse
  - Mathlib.Tactic.DeclarationNames
  - Mathlib.Algebra.Expr
explains:
  E2: [Mathlib.CrossRef.Database, Mathlib.CrossRef.Tag, Mathlib.CrossRef.addCrossRefDoc, Mathlib.Tactic.DeprecateTo.deprecateTo, Mathlib.Tactic.DuplicateDecls.lintDuplicateDeclarations, Mathlib.Tactic.DefEqAbuse.defeqAbuse, reportAdaptationNote, Lean.Elab.Tactic.iterateUntilFailure, Mathlib.Linter.getNamesFrom, Expr.instAdd]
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

## Attributes, maintenance and the base of the tactics

### Overview

This section collects the modules that the other tactics stand on, and the tools that keep the library in order. A reader who writes proofs meets three of them. The first is the import: `import Mathlib.Tactic` gives all tactics of Mathlib, and `Mathlib.Tactic.Common` gives the tactics that need no theory. The second is the simp sets with a name, such as `zify_simps` and `mfld_simps`, which some tactics use in place of the full simp set. The third is the attributes for references, such as `@[stacks 01AB]`, which put a link to a database in the documentation of a theorem.

The other modules serve the people who maintain the library. `#adaptation_note` marks code that was changed for a new version of Lean. `#deprecate to` writes the aliases for a renamed theorem. The function `Mathlib.Tactic.DuplicateDecls.lintDuplicateDeclarations` finds theorems with the same statement. The combinator `#defeq_abuse` finds proofs that need a definitional unfolding which a stricter setting forbids. Last, the module `Mathlib.Tactic.Core` gives the small functions from which other tactics are made, and `Mathlib.Algebra.Expr` gives arithmetic on expressions inside a tactic.

These modules prove no theorems of mathematics. The section tells what each one does and when a user needs it.

### The library around it

#### The imports

The module `Mathlib.Tactic` has no declarations. It imports each module of tactics in Mathlib, more than four hundred of them. A file that starts with `import Mathlib.Tactic` can use every tactic of this volume, but it also loads the theory that some tactics need. The module `Mathlib.Tactic.Common` imports only the tactics that need no large theory, so files low in the library can import it. For example, it leaves out `norm_num` and `positivity`, because their modules import results on the integers, on casts and on factorials. It also registers the tactics that `hint` tries, with a priority for each: `trivial`, `split`, `intro` and `decide` first, then `simp_all?`, `exact?`, `tauto`, then `grind`, `omega` and `fun_prop`, and `aesop` last. In the same way it registers `tauto`, `fun_prop` and `aesop` for `try?`. Chapter 4, Section 6 explains `hint`.

#### Simp sets with a name

A simp set is a list of lemmas with its own attribute. The command `register_simp_attr` makes the attribute. The tactic `simp only [zify_simps]` then uses only the lemmas with this attribute. A rule of Lean is that an attribute cannot be used in the file that declares it. So Mathlib declares its simp sets in one early module, `Mathlib.Tactic.Attr.Register`. The sets include `functor_norm` and `monad_norm` for monads, `parity_simps` for parity, `rclike_simps` for the classes of real and complex numbers, `zify_simps`, `qify_simps` and `rify_simps` for the cast tactics, `mfld_simps` for manifolds, `integral_simps` for integrals, and `nontriviality` for the tactic of the same name. Each set also has a set of simprocs with the suffix `_proc`, for example `Parser.Attr.zify_simps_proc`. The module also declares the label attribute `is_poly`.

The module `Mathlib.Tactic.Attr.Core` puts these attributes on lemmas of Lean core and of Batteries, which cannot see the attributes of Mathlib. For example, it adds `bind_assoc` and `pure_bind` to `monad_norm`, and `Function.comp_apply` and `and_true` to `mfld_simps`.

#### References to databases

The module `Mathlib.Tactic.CrossRefAttribute` defines seven attributes for references: `@[stacks]` and `@[kerodon]` with a tag of four characters, `@[wikidata]`, `@[lmfdb]`, `@[pibase]`, `@[dlmf]` and `@[oeis]`. For example, `@[stacks 00DT]` on a theorem states that the theorem is the result with the tag `00DT` in the Stacks project. The attribute checks the form of the tag. It stores the reference, an element of the structure `Mathlib.CrossRef.Tag`, in an extension of the environment. The function `Mathlib.CrossRef.addCrossRefDoc` appends a link to the documentation of the theorem. The inductive type `Mathlib.CrossRef.Database` lists the databases, and `Mathlib.CrossRef.Database.url` gives the address of a tag. The commands `#stacks_tags`, `#kerodon_tags` and the other commands of this form list all references to one database in the current environment.

#### Notes for a new version of Lean

The command `#adaptation_note /-- text -/` marks a place in the code that was changed because of a change in Lean. It also works inside a tactic proof and inside a term. The text is required. Without it, the function `reportAdaptationNote` gives an error with a suggestion that adds an empty comment. A search for `#adaptation_note` finds all such places when a new version of Lean comes.

#### Renamed and duplicate declarations

When a theorem gets a new name, the old name must stay for a time as a deprecated alias. The command `#deprecate to new_name` before a declaration gives a suggestion that renames the declaration to `new_name` and adds the line `@[deprecated (since := "...")] alias old_name := new_name`, with the date of the day. If the declaration makes more declarations, such as the lemma `F_assoc` of `@[reassoc]`, the command adds an alias for each one, from the further names in the command. The function `Mathlib.Tactic.DeprecateTo.newNames` finds these generated declarations, and the function `Mathlib.Tactic.DeprecateTo.deprecateTo` is the syntax of the command.

The function `Mathlib.Tactic.DuplicateDecls.lintDuplicateDeclarations` finds declarations with the same statement. Its argument is one of the targets `Mathlib.Tactic.DuplicateDecls.Target.theorems`, `Mathlib.Tactic.DuplicateDecls.Target.instances` and `Mathlib.Tactic.DuplicateDecls.Target.defs`. Before it compares two statements, it puts the hypotheses in a fixed order, it forgets which arguments are implicit, and it erases the universe levels. So two theorems that differ only in the order of their hypotheses, or in the kind of brackets around them, count as duplicates. A declaration whose value is another constant is an alias, and the function skips it, because an alias is a duplicate on purpose. Two hypotheses of the same type keep their order, so some duplicates stay hidden. The function runs inside `run_meta`, in a file that does not use the module system.

The module `Mathlib.Tactic.DeclarationNames` gives helpers for linters. The function `Mathlib.Linter.getNamesFrom` returns the names of the declarations that start after a position in the file. The function `Mathlib.Linter.getAliasSyntax` returns the names in an `export` command, and `Mathlib.Linter.logLint0Disable` writes a warning for a linter that is turned off with the value `0`.

#### The test for definitional unfolding

The module `Mathlib.Tactic.DefEqAbuse` defines the combinators `#defeq_abuse in tac` and `#defeq_abuse in cmd`. They are experimental. Each one runs the tactic or the command twice: with the option `backward.isDefEq.respectTransparency` on and with it off. If the run succeeds only with the option off, the combinator lists the checks of definitional equality that fail with the option on. Such a check is a place where a proof relies on the unfolding of a definition that the stricter rules hide. For a command, it also groups the failures by the instance that type class search tried. The syntax is `Mathlib.Tactic.DefEqAbuse.defeqAbuse` for tactics and `Mathlib.Tactic.DefEqAbuse.defeqAbuseCmd` for commands.

#### The base of the tactics

The module `Mathlib.Tactic.Core` gives functions for the authors of tactics. The tactic `repeat1 tac` runs `tac` once, which must succeed, and then repeats it on the new goals as `repeat` does. The functions `Lean.Elab.Tactic.iterateAtMost`, `Lean.Elab.Tactic.iterateRange` and `Lean.Elab.Tactic.iterateUntilFailure` repeat a step a bounded number of times or until it fails. The function `Lean.Elab.Tactic.allGoals` runs a step on each goal, and `Lean.Elab.Tactic.andThenOnSubgoals` runs a second step on each goal that the first step makes. The function `Lean.MVarId.rintroWithPats` gives the patterns of `rintro` to other tactics. The functions `Mathlib.Tactic.getSimpArgs` and `Mathlib.Tactic.getUsingArg` read the arguments `[...]` and `using e` of a syntax.

The module `Mathlib.Algebra.Expr` lets a tactic write arithmetic on expressions. For a type `α` with an addition, the definition `Expr.instAdd` is an instance of `Add` on the expressions of type `α`, with `x + y` equal to the expression `$x + $y`. The definitions `Expr.instMul`, `Expr.instZero` and `Expr.instOne` are the same for multiplication, zero and one. They are definitions and not global instances, so a tactic must put them in its local context.

#### Common errors

1. A file declares a simp set with `register_simp_attr` and uses it in the same file. Lean rejects the attribute in this file. Declare the set in `Mathlib.Tactic.Attr.Register`, or in another module that comes earlier in the imports.
2. `@[stacks 1A2]` fails, because a tag of the Stacks project has exactly four characters, and each one is a digit or a capital letter. Copy the tag from the page of the database.
3. `#adaptation_note` without a comment gives an error. Write the reason in a comment `/-- ... -/` directly after the command.

### Exercises

1. (A) A file imports only `Mathlib.Tactic.Common`. Can it use `rcases`, `lift` and `positivity`? Which import gives all three, and what does this import cost?
2. (A) A theorem of Mathlib proves the result with tag `00DT` of the Stacks project. Write the attribute that records this, and tell where the link appears. Which command lists all such references in the environment?
3. (B) Two theorems state $\forall\, a\, b,\ a \le b \to 0 \le a \to 0 \le b$ and $\forall\, a\, b,\ 0 \le a \to a \le b \to 0 \le b$. Explain why `Mathlib.Tactic.DuplicateDecls.lintDuplicateDeclarations` reports them as duplicates, and why an alias of one of them is not reported.
4. (B) A theorem `old_name` has the attribute `@[reassoc]`, so it also makes `old_name_assoc`. Write the command `#deprecate to` that renames both to `new_name` and `new_name_assoc`, and write the two aliases of its suggestion.
5. (B) On a goal where `tac` fails at once, `repeat tac` succeeds and `repeat1 tac` fails. Explain this from the definition of `repeat1`. Which of `Lean.Elab.Tactic.iterateAtMost` and `Lean.Elab.Tactic.iterateRange` can fail, and when?
6. (C) In a tactic, the expressions `x y : Q(ℕ)` stand for natural numbers. With `Expr.instAdd` and `Expr.instMul` as local instances, the term `x * y + x` is an expression. Write it with explicit quotations, and explain why this is not a computation of a number.

### Reference

<?reference?>

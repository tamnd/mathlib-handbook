---
title: Commands for the work on the library
kind: api
modules:
  - Mathlib.Tactic.TacticAnalysis
  - Mathlib.Tactic.TacticAnalysis.Declarations
  - Mathlib.Tactic.MinImports
  - Mathlib.Tactic.SuppressCompilation
  - Mathlib.Tactic.SudoSetOption
  - Mathlib.Tactic.UnsetOption
  - Mathlib.Tactic.ScopedNS
  - Mathlib.Tactic.StacksAttribute
  - Mathlib.Tactic.Variable
  - Mathlib.Tactic.TypeStar
  - Mathlib.Tactic.PPWithUniv
  - Mathlib.Tactic.Trace
  - Mathlib.Tactic.TryThis
  - Mathlib.Tactic.TypeCheck
  - Mathlib.Tactic.SuccessIfFailWithMsg
explains:
  E2: [Mathlib.TacticAnalysis.Config, Mathlib.TacticAnalysis.ComplexConfig, Mathlib.TacticAnalysis.TacticNode, Mathlib.TacticAnalysis.terminalReplacement, Mathlib.TacticAnalysis.rwMerge, Mathlib.Command.MinImports.getIrredundantImports, Mathlib.Command.Variable.completeBinders, Mathlib.Command.Variable.variableAliasAttr, Lean.Elab.Term.mkFreshLevelParam, Mathlib.Tactic.successIfFailWithMessage]
  E1: auto
families: []
requires: [V00]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Commands for the work on the library

### Overview

A file of Mathlib contains more than definitions and theorems. It has commands that set the variables of a section, find the imports that a declaration needs, turn off the compiler, and give a scope to notation. It also has linters that read the proofs and suggest shorter ones. This section explains these commands. A reader who only writes proofs in a project needs three of them: `Type*`, `variable?` and `#min_imports`. The others are for the maintenance of the library and for the tests of tactics.

### The library around it

#### Universes and variables

The term `Type*` elaborates to `Type u` with a new universe variable $u$, and `Sort*` elaborates to `Sort u`. In `variable (X Y : Type*)`, each variable gets its own universe. This is the usual way to state a theorem for all types in Mathlib, because a theorem stated for `Type` holds only in the lowest universe. The function `Lean.Elab.Term.mkFreshLevelParam` makes the new universe name and adds it to the list of the declaration.

The command `variable?` adds the missing instance arguments. The command `variable? [Module R M]` is the same as `variable [Semiring R] [AddCommMonoid M] [Module R M]`, but it omits each instance that the context gives already. It suggests a replacement of the form `variable? [Module R M] => [Semiring R] [AddCommMonoid M] [Module R M]`. With the part after `=>`, the command checks that the completed list is still the same, so a change in the hierarchy of classes gives an error at this place.

```lean
@[variable_alias]
structure VectorSpace (k V : Type*) [Field k] [AddCommGroup V] [Module k V]

variable? [VectorSpace k V]
```

The attribute `@[variable_alias]` makes a structure with no fields an abbreviation for a list of classes. The last line adds `{k V : Type*} [Field k] [AddCommGroup V] [Module k V]`.

| Lean name | Statement |
|---|---|
| `Mathlib.Command.Variable.completeBinders` | elaborates the binders one at a time and adds a binder for each failed instance search |
| `Mathlib.Command.Variable.variableAliasAttr` | the attribute `variable_alias` |
| `Mathlib.Command.Variable.elabVariables` | the elaborator of the command |
| `Lean.Elab.Term.mkFreshLevelParam` | a new universe name for `Type*` and `Sort*` |

The algorithm prints the instances that it adds and reads them again. If a term in a binder does not print back to the same term, the command can fail.

The attribute `@[pp_with_univ]` makes the pretty printer show the universe of a constant, as in `Ordinal.{u}`. It is for the types where the universe is important and cannot be deduced from the arguments.

#### Imports, options and scopes

The command `#min_imports in cmd` elaborates the command and prints a list of imports that is sufficient for it. It reads the constants of the syntax and, for a declaration, the constants of its type and value. It also reads the notation and the tactics, which `#find_home` does not. The function `Mathlib.Command.MinImports.getIrredundantImports` removes each import that another import of the list implies. The command does not see all the dependencies of attributes, so its result can miss an import.

| Command | Effect |
|---|---|
| `suppress_compilation` | no executable code for the definitions in the section or file |
| `unsuppress_compilation in def foo ...` | executable code for one definition |
| `sudo set_option n v` | sets an option that is not declared |
| `unset_option n` | puts an option back to its default value |
| `scoped[NS] notation ...` | the notation is active only after `open NS` |

The compiler can use much time on a complicated definition that nobody runs. The command `suppress_compilation` turns code generation off for these definitions. It does not work with `notation3`, which needs the prefix `unsuppress_compilation`. The command `scoped[NS]` puts notation, an instance or an attribute in the namespace $NS$, and not in the current namespace. For example, `scoped[Foo] notation "⋆" => Foo.star` makes `⋆` available only after `open Foo`.

#### The analysis of tactic proofs

The linter `linter.tacticAnalysis` reads the sequences of tactics in each proof and runs passes on them. A pass is a value of `Mathlib.TacticAnalysis.Config` with the attribute `@[tacticAnalysis]` and an option that turns it on. The framework gives the pass each sequence as an array of `Mathlib.TacticAnalysis.TacticNode`, with the goals before and after each step. The pass can run new tactics on these goals and report a message.

| Option, after the prefix of the linter | Report |
|---|---|
| `rwaSuggestion` | `rw` followed by `assumption` can be `rwa`; on by default |
| `rwMerge` | two adjacent `rw` can be one |
| `introMerge` | adjacent `intro` steps can be one |
| `mergeWithGrind` | `tac; grind` can be `grind` |
| `terminalToGrind` | a sequence of tactics at the end of a proof can be `grind` |
| `omegaToLia` | `omega` can be `lia` |
| `tryAtEachStepGrind` | the places where `grind` closes the goal |
| `verifyGrind` | the suggestion of `grind?` closes the goal |

The options with `regressions` in their names do the reverse: they report the places where the new tactic fails and the old one succeeds, for example `linarith` and `grind`. The function `Mathlib.TacticAnalysis.terminalReplacement` builds a pass that replaces one terminal tactic by another and reports the result. The pass `Mathlib.TacticAnalysis.rwMerge` uses the structure `Mathlib.TacticAnalysis.ComplexConfig`, which splits a pass into a trigger that selects the steps, a test and a report. The documentation of the module says that this interface can change.

These passes are for the maintenance of the library. With `linter.tacticAnalysis.tryAtEachStep.fraction`, a pass runs on one goal in $n$ only, which makes a test of the whole library faster.

#### Small tactics for tests

The tactic `success_if_fail_with_msg "msg" tac` succeeds only if `tac` fails with exactly the message `msg`. The tests of a tactic use it to check the error that the tactic gives. The function `Mathlib.Tactic.successIfFailWithMessage` is the same check for use in other programs.

The tactic `try_this tac` runs `tac` and shows the message `Try this: tac` with a link that inserts it. A macro uses it to suggest the tactic that it found. The tactic `trace e` prints the value of the term $e$, which must have a `ToString` instance, as an information message.

The modules `Mathlib.Tactic.StacksAttribute` and `Mathlib.Tactic.TypeCheck` are deprecated and have no declarations. The first is replaced by `Mathlib.Tactic.CrossRefAttribute`, which gives the attribute for references to the Stacks project and other sources. The deprecation of the second names no replacement, so new code must not import it.

#### Common errors

1. A theorem stated with `(α : Type)` does not apply to a type in a higher universe. The type `Type` is the lowest universe only. State the theorem with `Type*`.
2. `variable?` adds an instance that a later variable implies, for example `[Semiring R]` before `[Field R]`. The command checks only that each variable is not implied by the earlier ones. Write the strongest class first, or remove the extra binder by hand.
3. `#min_imports in` gives a list that does not compile. The command reads the syntax and the terms, but not each attribute. Add the import of the attribute by hand.

### Exercises

1. (A) State that the composition of two injective functions is injective, for three types with `Type*`, and check with `#check` that the statement has three universe variables.
2. (A) Run `#min_imports in theorem foo (a b : ℕ) : a + b = b + a := Nat.add_comm a b` and explain the result.
3. (B) Write `variable? [Algebra R A]` in a new section, read the suggestion, and explain each binder that it adds.
4. (B) Use `success_if_fail_with_msg` to check the message of `exact rfl` on the goal `1 = 2` in `ℕ`.
5. (B) Turn on `linter.tacticAnalysis.rwMerge` for a proof with two `rw` steps in a row, and merge them when the linter suggests it.
6. (C) Write a pass of `Mathlib.TacticAnalysis.Config` that reports each `exact` step whose goal `rfl` also closes, and turn it on with a new option.

### Reference

<?reference?>

---
title: The linters of Mathlib
kind: api
modules:
  - Mathlib.Tactic.Linter
  - Mathlib.Tactic.Linter.AuxLemma
  - Mathlib.Tactic.Linter.CommandRanges
  - Mathlib.Tactic.Linter.DeclType
  - Mathlib.Tactic.Linter.DeprecatedModule
  - Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
  - Mathlib.Tactic.Linter.DirectoryDependency
  - Mathlib.Tactic.Linter.DocPrime
  - Mathlib.Tactic.Linter.DocString
  - Mathlib.Tactic.Linter.EmptyLine
  - Mathlib.Tactic.Linter.FindDeprecations
  - Mathlib.Tactic.Linter.FlexibleLinter
  - Mathlib.Tactic.Linter.GlobalAttributeIn
  - Mathlib.Tactic.Linter.HashCommandLinter
  - Mathlib.Tactic.Linter.HaveILetI
  - Mathlib.Tactic.Linter.HaveLetLinter
  - Mathlib.Tactic.Linter.Header
  - Mathlib.Tactic.Linter.InternalConstructor
  - Mathlib.Tactic.Linter.Lint
  - Mathlib.Tactic.Linter.MinImports
  - Mathlib.Tactic.Linter.Multigoal
  - Mathlib.Tactic.Linter.NumericProjection
  - Mathlib.Tactic.Linter.OldObtain
  - Mathlib.Tactic.Linter.OverlappingInstances
  - Mathlib.Tactic.Linter.PPRoundtrip
  - Mathlib.Tactic.Linter.PrivateModule
  - Mathlib.Tactic.Linter.Style
  - Mathlib.Tactic.Linter.SyntaxBased
  - Mathlib.Tactic.Linter.TacticDocumentation
  - Mathlib.Tactic.Linter.TextBased
  - Mathlib.Tactic.Linter.TextBased.UnicodeLinter
  - Mathlib.Tactic.Linter.UnusedInstancesInType
  - Mathlib.Tactic.Linter.UnusedTactic
  - Mathlib.Tactic.Linter.UpstreamableDecl
  - Mathlib.Tactic.Linter.ValidatePRTitle
  - Mathlib.Tactic.Linter.Whitespace
explains:
  E2: [Mathlib.Linter.linter.flexible, Mathlib.Linter.linter.unusedTactic, Mathlib.Linter.UnusedTactic.allowUnusedTactic, Mathlib.Linter.linter.style.multiGoal, Mathlib.Linter.declTypeLinter, Mathlib.Linter.haveLet.nonPropHaves, Mathlib.Linter.copyrightHeaderChecks, Mathlib.Linter.TextBased.lintModules, Mathlib.Linter.TextBased.UnicodeLinter.isAllowedCharacter, Batteries.Tactic.Lint.structureInType]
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

## The linters of Mathlib

### Overview

A linter is a check that runs after Lean elaborates a command. It does not change the proof. It reads the syntax, the info tree or the new declarations, and it gives a warning when the code breaks a rule of style or has a probable fault. Mathlib has many linters in the folder `Mathlib.Tactic.Linter`. Each linter has an option of the form `linter.name`, and `set_option linter.name false in` turns it off for one command.

Most of these linters are off by default in Lean. The linter set `linter.mathlibStandardSet` turns on the main ones, and the build of Mathlib sets this option for each file. A project that uses Mathlib can set the same option to get the same checks. A few linters, such as `linter.unusedTactic` and `linter.dupNamespace`, are on by default everywhere.

This section sorts the linters into five groups: the linters on tactic proofs, the linters on declarations, the linters on syntax and text, the environment linters of `#lint`, and the tools for the maintenance of the library. For each linter, it tells what the linter flags and how to fix the code.

### The library around it

#### Linters on tactic proofs

The linter `Mathlib.Linter.linter.flexible` of `Mathlib.Tactic.Linter.FlexibleLinter` sorts tactics into three kinds. A flexible tactic, such as `simp`, `split`, `abel` or `norm_cast`, works on many goals, and its result can change when the library changes. A rigid tactic, such as `rw` or `exact`, needs an exact form of the goal. A stopper, such as `ring_nf`, `abel_nf` or `field_simp`, puts the goal into a normal form, so a rigid tactic may follow it. A tactic that closes the goal, such as `linarith`, counts as flexible, but no tactic follows it. The linter warns when a rigid tactic acts on a goal or a hypothesis that a flexible tactic made. So `simp; rw [h]` gives a warning, but `rw [h]; simp`, `simp; linarith` and `simp; ring_nf` do not. The fix is to replace `simp` by the output of `simp?`, which is a `simp only` call, or to state the goal after `simp` with `suffices ... by simpa`.

The linter `Mathlib.Linter.linter.unusedTactic` of `Mathlib.Tactic.Linter.UnusedTactic` compares the goals before and after each tactic. If they are the same, the tactic did nothing, and the linter warns. Some tactics may leave the goals unchanged on purpose, for example `guard_target` and `extract_goal`, which check or print. The command `allow_unused_tactic`, with the syntax `Mathlib.Linter.UnusedTactic.allowUnusedTactic`, adds a kind of syntax to this list, and `#show_kind tac` shows the kind of a tactic. The linter also flags `<;>`, `all_goals` and `any_goals` when there is only one goal.

The linter `Mathlib.Linter.linter.style.multiGoal` of `Mathlib.Tactic.Linter.Multigoal` warns when a tactic runs while more than one goal is open. The style of Mathlib asks for each goal to be focused with `·`, `focus` or `on_goal`. Tactics that act on all goals, such as `all_goals`, or that reorder them, such as `swap`, are allowed.

Other linters on tactics:

1. The module `Mathlib.Tactic.Linter.DeprecatedSyntaxLinter` flags `refine'`, `cases'` and `induction'` with the options `linter.style.refine`, `linter.style.cases` and `linter.style.induction`. It also flags `admit`, `native_decide` and the options for `maxHeartbeats` that are not set for one command.
2. The module `Mathlib.Tactic.Linter.HaveLetLinter` flags a `have` whose type is not a proposition, because the value of data is lost after `have`, and `let` keeps it. The function `Mathlib.Linter.haveLet.nonPropHaves` finds these `have` steps in the info tree. The option `linter.haveLet` is a number: 0 turns it off, 1 runs it only on a declaration that already has warnings, and 2 runs it always.
3. The module `Mathlib.Tactic.Linter.HaveILetI` flags `haveI` and `letI` in the proof of a proposition. These forms inline the value, and in a proof this has no effect, so `have` and `let` are enough.
4. The module `Mathlib.Tactic.Linter.OldObtain` flags an `obtain` with a type but no proof, such as `obtain h : p` followed by a proof of `p` on the next lines. Use `obtain h : p := proof` or `have`.
5. The show linter of `Mathlib.Tactic.Linter.Style` flags `show` when it changes the goal and not only states it. In that case use `change`.

#### Linters on declarations

The module `Mathlib.Tactic.Linter.DeclType` runs several linters in one pass over the info tree, through `Mathlib.Linter.declTypeLinter`. The concrete instances linter flags an instance argument with no variable, such as `[Fact (1 < 2)]`: if such an instance exists, it should be global, and if it does not exist, the theorem can never be applied. The module `Mathlib.Tactic.Linter.OverlappingInstances` flags two local instances that give the same class, such as `[Ring R] [CommRing R]`, because the two can give different multiplications. This is an instance diamond in the context. The module `Mathlib.Tactic.Linter.UnusedInstancesInType` flags an argument `[DecidableEq α]` or `[Fintype α]` of a theorem when the statement does not use it. The proof can use `classical` in its place, and the theorem is then more general.

Other linters on declarations:

1. The module `Mathlib.Tactic.Linter.DocPrime` flags a declaration whose name ends with a prime and that has no doc string. The doc string should tell how it differs from the version without the prime.
2. The module `Mathlib.Tactic.Linter.InternalConstructor` flags the use of a constructor that is marked internal, even through the notation `⟨...⟩`.
3. The module `Mathlib.Tactic.Linter.NumericProjection` flags a projection such as `p.2` and asks for the field name, such as `p.snd`. A structure with the attribute `allow_numeric_proj` is exempt, and `Mathlib.Linter.allowsNumericProj` checks this.
4. The module `Mathlib.Tactic.Linter.GlobalAttributeIn` flags `attribute [instance] foo in`, because this form adds a global attribute, not a local one.
5. The module `Mathlib.Tactic.Linter.AuxLemma` flags a reference to a name that Lean makes, such as `_proof_1` or `match_1`, because such names change when the code changes.
6. The module `Mathlib.Tactic.Linter.PrivateModule` flags a module that has only private declarations, and suggests `public section`.
7. The module `Mathlib.Tactic.Linter.UpstreamableDecl` flags a declaration that uses no definition of its own file, so it could move to an earlier file. This linter only gives information.

#### Linters on syntax and text

The module `Mathlib.Tactic.Linter.SyntaxBased` runs several linters on the syntax of a command in one loop. The `cdot` linter asks for `·` in place of `.` as a bullet. The `dollarSyntax` linter asks for `<|` in place of `$`. The `lambdaSyntax` linter asks for `fun` in place of `λ`. The `extendedBinder` linter checks binders such as `∀ x > 0`. This module also defines the options of the auxiliary lemma linter and of the old obtain linter.

The module `Mathlib.Tactic.Linter.Style` has the linters on the form of a file. The `setOption` linter flags `set_option` for the options of the groups `pp`, `trace`, `profiler` and `debug`, which are for debugging. The `missingEnd` linter flags a `section` or `namespace` that is not closed at the end of the file. The `longLine` linter flags a line of more than 100 characters, and the `longFile` linter flags a file of more than 1500 lines in Mathlib. The `openClassical` linter flags `open Classical` that is not limited to one declaration. The `nameCheck` linter flags a name that contains the string `__`.

Other linters on the form of the code:

1. The module `Mathlib.Tactic.Linter.Header` checks the start of each file: the copyright comment, the line of the license, the authors, then the imports and a module doc string. The function `Mathlib.Linter.copyrightHeaderChecks` checks the comment.
2. The module `Mathlib.Tactic.Linter.DocString` checks the form of doc strings, for example the indentation, and flags an empty doc string.
3. The module `Mathlib.Tactic.Linter.EmptyLine` flags an empty line inside a command.
4. The module `Mathlib.Tactic.Linter.Whitespace` flags a command that does not start at the start of a line, and a part of a declaration before the colon whose spaces differ from the form of the pretty printer.
5. The module `Mathlib.Tactic.Linter.PPRoundtrip` flags a command whose text differs much from its pretty printed form. It is a tool for tests.
6. The module `Mathlib.Tactic.Linter.HashCommandLinter` flags a command that starts with `#`, such as `#check`, when it gives no message. Such commands are for development and should not stay in the file.

The module `Mathlib.Tactic.Linter.TextBased` has the linters that read only the text of a file, not its syntax. They check for the string "adaptation note" in place of the command `#adaptation_note`, for line ends of Windows, for spaces at the end of a line and before a semicolon, and for module names that are in upper camel case and valid on Windows. The function `Mathlib.Linter.TextBased.lintModules` runs them on a list of modules. It is used by the script `lake exe lint-style`, not by the elaborator. The module `Mathlib.Tactic.Linter.TextBased.UnicodeLinter` gives the list of the characters that are allowed. The function `Mathlib.Linter.TextBased.UnicodeLinter.isAllowedCharacter` accepts printable ASCII, the space and the line end, and the symbols on the list, such as `ℕ`, `→` and `∘`. The function `Mathlib.Linter.TextBased.UnicodeLinter.replaceDisallowed` gives a replacement for some characters that are not allowed.

#### Environment linters

The command `#lint` of Batteries runs the environment linters on the declarations of the file. These linters read the declarations, not the syntax. The module `Mathlib.Tactic.Linter.Lint` adds `Batteries.Tactic.Lint.structureInType`, which flags a structure in `Type` whose fields are all proofs, because it should be in `Prop`, and `Batteries.Tactic.Lint.deprecatedNoSince`, which flags a deprecation with no date. It also adds the option `Mathlib.Linter.linter.dupNamespace`, which flags a name such as `Nat.Nat.foo` with the same part twice. The module `Mathlib.Tactic.Linter.TacticDocumentation` adds `tacticDocs`, which flags a tactic with no doc string, and `tacticAlt`, which flags two tactics with the same name and no attribute `tactic_alt`.

#### Tools for the maintenance of the library

1. The module `Mathlib.Tactic.Linter.MinImports` defines the linter `linter.minImports`, which computes the smallest imports that the file needs so far and warns when a command makes them larger. The command `#reset_min_imports` starts the count again, and `#import_bumps` turns the linter on for the rest of the file.
2. The module `Mathlib.Tactic.Linter.DirectoryDependency` flags an import from a folder that the rules forbid for the current folder, for example an import of a file of a later area of mathematics. The function `Mathlib.Linter.directoryDependencyCheck` does the check.
3. The module `Mathlib.Tactic.Linter.FindDeprecations` defines `#clear_deprecations`, which removes the declarations that were deprecated in a range of dates. The module `Mathlib.Tactic.Linter.CommandRanges` logs the position of each command, for this tool.
4. The module `Mathlib.Tactic.Linter.ValidatePRTitle` checks that the title of a pull request has the form `kind(scope): title`, with a kind such as `feat` or `fix`. The function `validateTitle` returns the list of the faults.

The module `Mathlib.Tactic.Linter` only imports the linters that `Mathlib.Init` does not import. The module `Mathlib.Tactic.Linter.DeprecatedModule` is deprecated and has no content.

#### Common errors

1. A proof gives the warning of the flexible linter after `simp at h; rw [h]`. Run `simp? at h`, and replace `simp` by the `simp only` call that it prints. Then the result of the step no longer depends on the full simp set.
2. A proof gives a warning of the multiGoal linter after `constructor`. The tactic made two goals, and the next tactic runs on the first one while the second is still open. Write each goal in a block that starts with `·`.
3. A theorem gives a warning about an unused `[DecidableEq α]` argument, but the proof fails without it. Remove the argument from the statement and add `classical` at the start of the proof, which gives a decidability instance for each proposition.

### Exercises

1. (A) Mark each sequence as accepted or flagged by the flexible linter: `simp; rw [h]`, `rw [h]; simp`, `simp; linarith`, `norm_num at h; exact h`.
2. (A) Give the fix for each flagged form: `refine' ⟨_, _⟩`, `fun x ↦ f $ g x`, `λ x => x + 1`, and a line of 120 characters.
3. (B) A theorem has the arguments `[Ring R] [CommRing R]`. Explain why the overlapping instances linter warns, and give two multiplications on $R$ that these instances can give.
4. (B) Explain why a `have n : ℕ := 5` in a proof can make a later step fail, while `let n : ℕ := 5` does not. Use the fact that `have` forgets the value.
5. (B) A theorem about `Finset.card` has `[DecidableEq α]` in the statement, and the statement does not use it. Explain how `classical` gives the instance in the proof, and why the theorem without the argument applies in more cases.
6. (C) Describe an algorithm that finds the smallest set of imports of a file from the constants that its declarations use. Explain why the linter `linter.minImports` must also look at the syntax and the tactics that the file uses.

### Reference

<?reference?>

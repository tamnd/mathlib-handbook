---
title: "#click_suggestions and unfold?"
kind: api
modules:
  - Mathlib.Tactic.ClickSuggestions
  - Mathlib.Tactic.ClickSuggestions.Apply
  - Mathlib.Tactic.ClickSuggestions.ApplyAt
  - Mathlib.Tactic.ClickSuggestions.FindPremises
  - Mathlib.Tactic.ClickSuggestions.GRewrite
  - Mathlib.Tactic.ClickSuggestions.Rewrite
  - Mathlib.Tactic.ClickSuggestions.SectionState
  - Mathlib.Tactic.ClickSuggestions.TryPremises
  - Mathlib.Tactic.ClickSuggestions.Unfold
  - Mathlib.Tactic.ClickSuggestions.Util
explains:
  E2: [Mathlib.Tactic.ClickSuggestions.librarySearchSuggestions, Mathlib.Tactic.ClickSuggestions.computeImportDiscrTrees, Mathlib.Tactic.ClickSuggestions.RwLemma.try, Mathlib.Tactic.ClickSuggestions.RwKey.isDuplicate, Mathlib.Tactic.ClickSuggestions.mkRewrite, Mathlib.Tactic.ClickSuggestions.suggestUnfold]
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

## #click_suggestions and unfold?

### Overview

Section 1 of this chapter describes `exact?` and `apply?`, which search the library for a lemma that closes or reduces the whole goal. Often the user knows a smaller thing: a part of the goal, such as the term $\sin(x + y)$ or the factor $\lvert a \rvert^2$, must change, and some lemma of the library does it. The command `#click_suggestions` makes a search of this kind. The user selects a subterm in the goal display, and a panel lists the tactics `rw`, `grw`, `apply` and `apply at` that act on it, each with a button that pastes the tactic into the file.

The modules of this section hold this command and its parts: the index of the lemmas, the test of each candidate, the sort and the filter of the results, and the text of the tactic. The module `Mathlib.Tactic.ClickSuggestions.Unfold` adds `unfold?`, which suggests the unfoldings of a selected term. These tools do not prove anything new. They find a lemma, and the proof uses the lemma by name. So the section is about the method of the search, which tells the user what the search can find and what it cannot find.

### The library around it

#### The command and the panel

The module `Mathlib.Tactic.ClickSuggestions` defines the command `#click_suggestions`. It adds the widget `Mathlib.Tactic.ClickSuggestions.clickSuggestionsComponent` to the infoview of the current file. After this command, the user selects a subterm of the goal or of a hypothesis: in VS Code with shift and click. The widget calls `Mathlib.Tactic.ClickSuggestions.generateSuggestions` with the position of the selection. The record `Mathlib.Tactic.ClickSuggestions.Context` holds the goal, the hypothesis if the selection is in one, the position of the subterm and the position of the cursor in the file. The monad `Mathlib.Tactic.ClickSuggestions.ClickSuggestionsM` carries this context and a state `Mathlib.Tactic.ClickSuggestions.State` with the progress of the search.

The panel shows the results in groups, one group for each pattern that the lemmas match. The group of the most specific pattern comes first. Inside a group the order is fixed: lemmas with fewer new goals first, rewrites from left to right before rewrites from right to left, shorter lemma names first, shorter results first, and then the alphabetic order. A suggestion that closes the goal goes to the top of the panel.

#### The index of lemmas

The module `Mathlib.Tactic.ClickSuggestions.FindPremises` builds the index. A lemma is a *premise*, of type `Mathlib.Tactic.ClickSuggestions.Premise`: a constant of the library (`Mathlib.Tactic.ClickSuggestions.Premise.const`) or a local hypothesis (`Mathlib.Tactic.ClickSuggestions.Premise.fvar`). For each premise and each kind of tactic, the index stores a key. For `rw` the key is each side of the equation or the equivalence. For `grw` it is each side of a relation such as $\leq$. For `apply` it is the conclusion, and for `apply at` it is the last hypothesis. The structures `Mathlib.Tactic.ClickSuggestions.RwLemma`, `Mathlib.Tactic.ClickSuggestions.GrwLemma`, `Mathlib.Tactic.ClickSuggestions.ApplyLemma` and `Mathlib.Tactic.ClickSuggestions.ApplyAtLemma` are the entries, and `Mathlib.Tactic.ClickSuggestions.PreDiscrTrees` holds the four trees before they are complete.

The index is a refined discrimination tree. A term is read as a sequence of keys in prefix order: each constant with its number of arguments, and a labelled star for each variable of the lemma. A repeated variable gets the same label each time, so the pattern $x + x$ has the stars $*0$ and $*0$ at its two arguments, and the pattern $x + y$ has $*0$ and $*1$. A lookup with a term $e$ returns each stored pattern whose key sequence agrees with the keys of $e$. A star accepts any subterm, but two stars with the same label must accept subterms with the same keys. The lookup also gives a score to each match, the number of keys that had to agree, and the panel uses the score to order the groups. This gives the main property of the method.

**Fact.** If a pattern $p$ unifies with a term $e$ up to reducible unfolding and the normal form of numerals, then the lookup of $e$ returns $p$. The converse is false.

*Reason.* A unifier $\sigma$ with $\sigma(p) = e$ keeps each constant of $p$ in its place, and it replaces only the variables of $p$, which are stars. So the key sequence of $e$ agrees with that of $p$ at each constant, and two copies of one variable become equal subterms, with equal keys. The converse fails because the keys show only the reducible structure of a term. The keys do not record the instance arguments and the types. So a lemma about $x + 0$ in a ring is returned for a term $a + 0$ in a type that is not a ring, and only the test of the candidate rejects it. $\square$

So the lookup is a filter that loses no candidate, and each candidate must still be tested. Two kinds of lemmas are not stored. A lemma whose pattern has a variable at the head, such as a general equation $f\,a = b$, matches every term and would make the search useless. The automatically generated lemmas and the lemmas of metaprogramming are also left out. The function `Mathlib.Tactic.ClickSuggestions.computeImportDiscrTrees` builds the tree of the imported library. With all of Mathlib this takes seconds, so it computes the entries in parallel and inserts them in one thread while the other threads work. The function `Mathlib.Tactic.ClickSuggestions.computeLCtxDiscrTrees` adds the hypotheses of the goal and the declarations of the current file, and `Mathlib.Tactic.ClickSuggestions.getImportMatches` makes the lookup.

#### The test of each candidate

The module `Mathlib.Tactic.ClickSuggestions.TryPremises` holds the search itself, `Mathlib.Tactic.ClickSuggestions.librarySearchSuggestions`. It takes the whole expression, the selected subterm and the local context. It makes the lookup and tests the candidates in parallel tasks, and it updates the panel when a result arrives. The modules `Mathlib.Tactic.ClickSuggestions.Rewrite`, `Mathlib.Tactic.ClickSuggestions.GRewrite`, `Mathlib.Tactic.ClickSuggestions.Apply` and `Mathlib.Tactic.ClickSuggestions.ApplyAt` hold one test each.

For a rewrite, `Mathlib.Tactic.ClickSuggestions.RwLemma.try` replaces the variables of the lemma by new metavariables, unifies the chosen side with the subterm, and fills the instance arguments. The result is the new subterm and the list of the side goals, the hypotheses of the lemma that remain open. The record `Mathlib.Tactic.ClickSuggestions.RwInfo` holds the data of the position, and the key `Mathlib.Tactic.ClickSuggestions.RwKey` holds the data for the sort: the number of new goals, the length of the name and the size of the new subterm. For `apply`, `Mathlib.Tactic.ClickSuggestions.ApplyLemma.try` unifies the conclusion with the whole goal. When no new goal remains and the lemma has only implicit arguments, the suggestion is `exact` and not `apply`. For `grw`, `Mathlib.Tactic.ClickSuggestions.getGrwPos?` asks the machinery of `gcongr` (Chapter 2) which relation the subterm must satisfy at its position, so that a rewrite with $a \leq b$ there makes the goal easier and not harder.

The results go through a filter. A rewrite that does not change the goal is left out. Two suggestions are duplicates when their results are equal up to the names of the metavariables, as `Mathlib.Tactic.ClickSuggestions.RwKey.isDuplicate` tests, and only the first one stays. A suggestion that leaves a goal with a metavariable is also hidden. A filter button at the top right of the panel shows the full list. The module `Mathlib.Tactic.ClickSuggestions.SectionState` keeps the state of each group (`Mathlib.Tactic.ClickSuggestions.SectionState`, with the results of type `Mathlib.Tactic.ClickSuggestions.Result`) and draws it with `Mathlib.Tactic.ClickSuggestions.renderSection`.

#### The text of the tactic

The module `Mathlib.Tactic.ClickSuggestions.Util` writes the tactic. The function `Mathlib.Tactic.ClickSuggestions.mkRewrite` chooses the form from a value of `Mathlib.Tactic.ClickSuggestions.RwKind`:

| Case | Tactic |
| --- | --- |
| the subterm contains a bound variable (`Mathlib.Tactic.ClickSuggestions.RwKind.hasBVars`) | `simp_rw`, because `rw` cannot rewrite under a binder |
| the subterm is the $n$-th of several equal subterms | `nth_rw n` |
| the motive of the rewrite is not type correct | `rw!` from Chapter 1, which inserts casts |
| otherwise (`Mathlib.Tactic.ClickSuggestions.RwKind.valid`) | `rw` |

A rewrite from right to left gets the arrow `←`, and a rewrite in a hypothesis gets `at h`. The function `Mathlib.Tactic.ClickSuggestions.mkInsertion` computes the place in the file where the button pastes the text, and `Mathlib.Tactic.ClickSuggestions.mergeTactics?` merges the new step with the step before it, so that two clicks on two rewrites give one call `rw [a, b]`.

#### unfold?

The module `Mathlib.Tactic.ClickSuggestions.Unfold` defines `unfold?`, the command `#unfold?` for a term, and the function `Mathlib.Tactic.ClickSuggestions.suggestUnfold`, which also gives a group of the panel of `#click_suggestions`. For a selected term $e$ it unfolds the head definition again and again, with a reduction to weak head normal form after each step, and it lists the results. It also tries an eta reduction and the evaluation of natural numbers. For the term `1 + 1` in `ℕ` the list is `Nat.add 1 1` and `2`, and a click pastes `rw [show 1 + 1 = 2 from rfl]`. Each such rewrite holds by `rfl`, so it is always correct. The list leaves out the steps that only unfold a notation class, such as the step from the notation $+$ to the operation of its class, and the results with a `match` or a raw projection, which are not readable.

#### Common errors

1. `#click_suggestions` is a command, not a tactic. It goes before the theorem, and it shows nothing until the user selects a subterm in the infoview.
2. The search finds only lemmas whose pattern agrees with the subterm up to reducible unfolding. A lemma stated for $x^{-1}$ does not appear for the term $1 / x$, because the two terms have different head constants. Select the term after a `simp only` or a `rw [one_div]`.
3. A pasted suggestion can leave side goals, shown after `⊢` in the panel. The filter hides only the side goals with metavariables, so a pasted `rw` can still need a proof of a hypothesis such as $x \neq 0$.

### Exercises

1. (A) Write the key sequences, with labelled stars, of the patterns $x + 0$, $x + x$ and $a \cdot (b + c)$. Find which of them the lookup returns for the term $2 + 0$ and for the term $3 + 3$.
2. (A) Give a goal where `Mathlib.Tactic.ClickSuggestions.mkRewrite` must choose `simp_rw`, and explain why `rw` fails there.
3. (B) Explain why a lemma of the form $f\,a = b$ with $f$ a variable is left out of the index, and give a lemma of Mathlib of this form.
4. (B) Two rewrites give the results $?m + 1$ and $?n + 1$, where $?m$ and $?n$ are metavariables. Explain why `Mathlib.Tactic.ClickSuggestions.RwKey.isDuplicate` treats them as duplicates.
5. (B) For the term `2 * 3` in `ℕ`, list the unfoldings that `unfold?` can suggest, and say which ones the filter leaves out.

### Reference

<?reference?>

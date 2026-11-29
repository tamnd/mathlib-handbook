---
title: interval_cases, fin_cases and small tactics
kind: api
modules:
  - Mathlib.Tactic.IntervalCases
  - Mathlib.Tactic.FinCases
  - Mathlib.Tactic.ENatToNat
  - Mathlib.Tactic.ExistsI
  - Mathlib.Tactic.Generalize
  - Mathlib.Tactic.Have
  - Mathlib.Tactic.HaveI
  - Mathlib.Tactic.Inhabit
  - Mathlib.Tactic.InferParam
  - Mathlib.Tactic.FailIfNoProgress
  - Mathlib.Tactic.GuardGoalNums
  - Mathlib.Tactic.GuardHypNums
  - Mathlib.Tactic.Lemma
  - Mathlib.Tactic.ExtractGoal
  - Mathlib.Tactic.Ext
explains:
  E2: [Mathlib.Tactic.IntervalCases.intervalCases, Mathlib.Tactic.IntervalCases.Bound, Mathlib.Tactic.IntervalCases.Methods, Mathlib.Tactic.IntervalCases.Methods.bisect, Lean.Elab.Tactic.finCasesAt, Mathlib.Tactic.ENatToNat.coe_sub, Mathlib.Tactic.runAndFailIfNoProgress, Mathlib.Tactic.ExtractGoal.goalSignature]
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

## interval_cases, fin_cases and small tactics

### Overview

This section explains two tactics that split a goal into a finite list of cases, and a group of small tactics and commands that support the structure of a proof. The tactic `interval_cases n` finds a lower and an upper bound for an integer or a natural number $n$ in the context, and makes one goal for each value between the bounds. The tactic `fin_cases h` makes one goal for each element of a finite list, finset, multiset or finite type. The tactic `enat_to_nat` moves a goal about `ℕ∞` to goals about `ℕ`.

The small tactics are `existsi`, `generalize'`, the extended `have`, `haveI'` and `letI'`, `inhabit`, `infer_param`, `fail_if_no_progress`, `guard_goal_nums`, `guard_hyp_nums` and `extract_goal`, and the command `lemma`. Each one does one simple thing, and this section tells what that thing is.

The main mathematical fact of the section is simple: if $a \le n \le b$ with integers $a, b, n$, then $n$ is one of the $b - a + 1$ values $a, a + 1, \dots, b$. The interest is in how `interval_cases` proves this with a small proof term.

### The library around it

#### What interval_cases does

The tactic `interval_cases n` works when $n$ has the type `ℕ` or `ℤ`. It searches the context for hypotheses of the forms $a \le n$, $a < n$, $n \le b$ and $n < b$, and also their negations such as $\neg (n < a)$, where $a$ and $b$ evaluate to numerals. For `ℕ` the lower bound $0 \le n$ is always present. If it finds both bounds, it makes one goal for each value $v$ in the interval, and it substitutes $v$ for $n$ in each goal. For example, with `w₁ : n ≥ 3` and `w₂ : n < 5`, the tactic leaves the goals for $n = 3$ and $n = 4$.

The form `interval_cases h : n` keeps the hypothesis `h : n = v` in each goal. The form `interval_cases using hl, hu` takes the two bounds from the given proofs. The argument $n$ may be a term, not only a variable: the tactic first generalizes the term to a new variable.

#### Bounds and their normal form

The module `Mathlib.Tactic.IntervalCases` reads a hypothesis with `Mathlib.Tactic.IntervalCases.parseBound`. This function returns the two sides of the inequality and two flags: one for a strict inequality, one for a negated inequality. It uses only `≤` in the proofs, so it writes a strict bound $a < n$ as $\neg (n \le a)$.

The result is a `Mathlib.Tactic.IntervalCases.Bound`, with two constructors: `.le z` for a bound $\le z$ and `.lt z` for a strict bound. The function `Mathlib.Tactic.IntervalCases.Bound.asLower` gives the least value that a lower bound allows: $z$ for `.le z` and $z + 1$ for `.lt z`. The function `Mathlib.Tactic.IntervalCases.Bound.asUpper` gives the greatest value that an upper bound allows: $z$ or $z - 1$. The module keeps the two constructors and does not normalize to `.le`, because on `ℕ` the bound $n < 0$ gives the upper value $-1$, which is not a natural number.

The function `Mathlib.Tactic.IntervalCases.Methods.getBound` turns a proof of a bound into a proof in the normal form. It uses the eight small lemmas `Mathlib.Tactic.IntervalCases.of_le_left`, `Mathlib.Tactic.IntervalCases.of_le_right`, `Mathlib.Tactic.IntervalCases.of_lt_left`, `Mathlib.Tactic.IntervalCases.of_lt_right`, `Mathlib.Tactic.IntervalCases.of_not_le_left`, `Mathlib.Tactic.IntervalCases.of_not_le_right`, `Mathlib.Tactic.IntervalCases.of_not_lt_left` and `Mathlib.Tactic.IntervalCases.of_not_lt_right`. Each one takes the bound and an equality $a = a'$ from `norm_num`, which replaces the expression $a$ by the numeral $a'$. For example, `of_le_left` states that $a \le b$ and $a = a'$ give $a' \le b$. When there are several lower bounds, the tactic keeps the one with the largest value of `asLower`, and in the same way it keeps the best upper bound.

#### The methods of a type

The structure `Mathlib.Tactic.IntervalCases.Methods` collects the operations that depend on the type. The field `initLB` gives a default lower bound, and `initUB` a default upper bound. The fields `proveLE` and `proveLT` prove an inequality between two numerals, `roundUp` and `roundDown` turn a strict bound into a bound with `≤`, `eval` evaluates an expression to a numeral, and `mkNumeral` makes the numeral of an integer.

The module gives two instances. The value `Mathlib.Tactic.IntervalCases.natMethods` is for `ℕ`. Its `initLB` returns the bound $0 \le n$ from `Nat.zero_le`, and its `mkNumeral` fails on a negative integer. The value `Mathlib.Tactic.IntervalCases.intMethods` is for `ℤ`. It has no default bound, and its rounding uses `Int.add_one_le_of_not_le` and `Int.le_sub_one_of_not_le`. Both use `norm_num` for `eval` and `decide` for the comparisons of numerals. A new type needs a new value of `Methods` and a new case in the function that selects it.

#### The proof by bisection

The function `Mathlib.Tactic.IntervalCases.intervalCases` does the work. It finds the best bounds, with values $l$ and $u$. If $l > u$, the bounds contradict each other, and `Mathlib.Tactic.IntervalCases.Methods.inconsistentBounds` proves `False` from them, with `Mathlib.Tactic.IntervalCases.le_of_not_le_of_le` in one case. Then the tactic closes the goal and makes no new goals. Else it makes one goal of the form $n = v \to P$ for each $v$ from $l$ to $u$. Each new goal is stored in a `Mathlib.Tactic.IntervalCases.IntervalCasesSubgoal`, with the numeral `rhs`, the integer `value` and the metavariable `goal`.

The proof of the original goal $P$ from these goals comes from `Mathlib.Tactic.IntervalCases.Methods.bisect`. Suppose that there are $k > 1$ values. Let $m = l + \lfloor k/2 \rfloor$. The function splits on the proposition $m \le n$ with `dite`. In the branch $\neg (m \le n)$, the new upper bound is $n < m$, and the values $l, \dots, m - 1$ remain. In the branch $m \le n$, the new lower bound is $m$, and the values $m, \dots, u$ remain. The function calls itself on each half. When one value $v$ remains, the bounds are $v \le n$ and $n \le v$, after a step of rounding if a bound is strict. Then `le_antisymm` gives $n = v$, and the goal for $v$ gives $P$.

The depth of this tree is about $\log_2 k$, and the tree has $k - 1$ splits. A linear chain of $k - 1$ splits would also have $k - 1$ splits, but it would have a depth of $k - 1$. The tree keeps the proof term balanced, so the kernel checks it fast for large intervals.

#### fin_cases

The module `Mathlib.Tactic.FinCases` gives `fin_cases h`. The function `Lean.Elab.Tactic.getMemType` checks whether `h` has the form $x \in A$, where $A$ is a `List`, a `Finset` or a `Multiset`. In this case, `Lean.Elab.Tactic.unfoldCases` runs `cases` on `h` again and again. Each step of `cases` on $x \in a :: l$ makes two goals: one with $x = a$, which it keeps, and one with $x \in l$, on which it continues. For a finset or a multiset, the membership unfolds to the membership in a list, so the same steps apply.

If `h : A` is a variable of a type with an instance of `Fintype A`, then `Lean.Elab.Tactic.finCasesAt` adds the hypothesis $h \in$ `Fintype.elems`, with the proof `Fintype.complete h`, and continues with it. So `fin_cases p` with `p : Fin 3` gives three goals, with `p` replaced by `0`, `1` and `2`. The form `fin_cases *` works on each hypothesis that it can. The goals often need `simp` after the split, because the elements of `Fintype.elems` can have a form that is not simple.

#### enat_to_nat

The module `Mathlib.Tactic.ENatToNat` gives `enat_to_nat`, for goals about `ℕ∞`. It runs `cases` on each variable of type `ℕ∞`: the variable is `⊤` or the cast of a natural number. In each case, it simplifies with the simp set `enat_to_nat_top`, which removes `⊤` from the arithmetic. For example, `Mathlib.Tactic.ENatToNat.not_lt_top` states that `⊤` is less than no element. Then it moves the remaining goals to `ℕ` with the simp set `enat_to_nat_coe`. This set has lemmas such as `Mathlib.Tactic.ENatToNat.coe_add`, `Mathlib.Tactic.ENatToNat.coe_mul` and `Mathlib.Tactic.ENatToNat.coe_sub`, which states $\uparrow m - \uparrow n = \uparrow (m - n)$ with truncated subtraction. After `enat_to_nat`, a goal is often closed by `omega`.

#### Small tactics

1. The tactic `existsi e₁, e₂` of `Mathlib.Tactic.ExistsI` gives the witnesses of an existential goal. It is a macro for `refine ⟨e₁, e₂, ?_⟩`. Use `use` or `exists` in new code.
2. The tactic `generalize' h : e = x` of `Mathlib.Tactic.Generalize` is a copy of `generalize` with an older setting of transparency. It is a shim for old proofs.
3. The module `Mathlib.Tactic.Have` extends `have`, `let` and `suffices` so that the proof term may be absent: `have h : t` adds `h` to the context and adds `t` as a new goal. The function `Mathlib.Tactic.haveLetCore` does the work. Mathlib style uses the forms with `:=`.
4. The module `Mathlib.Tactic.HaveI` gives `haveI'` and `letI'` as elements of a `do` block. They make a binding that is inlined in the term, as the term forms `haveI` and `letI` do.
5. The tactic `inhabit α` of `Mathlib.Tactic.Inhabit` adds an instance of `Inhabited α` from an instance of `Nonempty α`. It uses `Lean.Elab.Tactic.nonempty_to_inhabited`, which uses choice when the goal is not a proposition.
6. The tactic `infer_param` of `Mathlib.Tactic.InferParam` closes a goal of the form `optParam α a` with the default value $a$, and a goal `autoParam α stx` by the tactic `stx`.
7. The tactic `fail_if_no_progress tacs` of `Mathlib.Tactic.FailIfNoProgress` fails if `tacs` makes no progress. Progress means that the number of goals changes, that the context changes, or that a type is no longer equal to the old type at reducible transparency. The function `Mathlib.Tactic.runAndFailIfNoProgress` runs the tactic and compares, and `Mathlib.Tactic.lctxIsDefEq` compares the two contexts. So a step from `1 - 1` to `0` is not progress. The tactic stops loops such as `repeat (fail_if_no_progress simp <;> ring_nf)`.
8. The tactics `guard_goal_nums n` of `Mathlib.Tactic.GuardGoalNums` and `guard_hyp_nums n` of `Mathlib.Tactic.GuardHypNums` succeed when there are exactly $n$ goals, or $n$ hypotheses in the main goal. They are for tests.
9. The tactic `extract_goal` of `Mathlib.Tactic.ExtractGoal` prints the goal as a separate statement, such as `theorem extracted_1 (i j k : Nat) (h₀ : i ≤ j) (h₁ : j ≤ k) : i ≤ k := sorry`. The function `Mathlib.Tactic.ExtractGoal.goalSignature` builds the statement. With `extract_goal *` it keeps all hypotheses, and with `extract_goal h` it keeps only the hypotheses that the goal and `h` need. The output comes from the pretty printer, so it can fail to elaborate to the same statement.
10. The command `lemma` of `Mathlib.Tactic.Lemma` is a synonym for `theorem`. The macro `expandLemma` turns it into `theorem`. Section 8 of this chapter treats it in full.

The module `Mathlib.Tactic.Ext` holds only the library note `LibraryNote.«partially-applied_ext_lemmas»`. It tells how to state an extensionality lemma for a structure of morphisms, such as a linear map out of a tensor product, so that `ext` applies it at the right level.

#### Common errors

1. `interval_cases n` fails with "could not find upper bound". The bound may contain a variable, or it may be about a term that is not syntactically $n$ at reducible transparency. Prove a bound of the form `n < 10` with a numeral first, for example with `have : n < 10 := by omega`.
2. `interval_cases x` fails with "unsupported type" for `x : ℝ` or `x : Fin 5`. The tactic works only on `ℕ` and `ℤ`. For `Fin 5`, use `fin_cases x`. For a real number, there is no finite list of values.
3. `fin_cases h` fails with "Hypothesis must be of type `x ∈ (A : List α)`" when `h : x ∈ S` with `S : Set α`. A set has no list of its elements. Prove the membership in a `Finset` first, or use `simp` to get a disjunction of equalities and then `rcases`.

### Exercises

1. (A) Give the goals that `interval_cases n` leaves for `n : ℕ` with `h : n * n < 10`. Explain why the tactic needs a bound `n < 4` first, and prove it.
2. (A) Give the values of `Bound.asLower` and `Bound.asUpper` for the hypotheses $2 < n$, $n < 7$ and $\neg (n \le 1)$.
3. (B) Draw the tree of splits that `Methods.bisect` makes for the values $0, \dots, 6$, and count its depth. Prove that for $k$ values the depth is $\lceil \log_2 k \rceil$.
4. (B) Prove $m - n \le m$ for $m, n$ in `ℕ∞` by hand, in the four cases that `enat_to_nat` makes.
5. (B) Give a tactic sequence where `repeat simp` loops but `repeat (fail_if_no_progress simp)` stops, or explain why `simp` alone always fails when it makes no progress.
6. (C) Prove that if $l \le n \le u$ in `ℤ`, then $n \in \{l, \dots, u\}$, by induction on $u - l$. Compare the proof term of this induction with the balanced term of `bisect`.

### Reference

<?reference?>

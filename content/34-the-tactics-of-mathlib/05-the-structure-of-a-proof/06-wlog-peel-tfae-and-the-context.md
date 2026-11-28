---
title: wlog, peel, tfae and the tactics of the context
kind: api
modules:
  - Mathlib.Tactic.WLOG
  - Mathlib.Tactic.Peel
  - Mathlib.Tactic.TFAE
  - Mathlib.Tactic.ModCases
  - Mathlib.Tactic.Set
  - Mathlib.Tactic.Setm
  - Mathlib.Tactic.Replace
  - Mathlib.Tactic.Recover
  - Mathlib.Tactic.Rename
  - Mathlib.Tactic.RenameBVar
  - Mathlib.Tactic.SwapVar
  - Mathlib.Tactic.Substs
  - Mathlib.Tactic.Nontriviality
  - Mathlib.Tactic.Nontriviality.Core
  - Mathlib.Tactic.Subsingleton
explains:
  E2: [Lean.MVarId.wlog, Mathlib.Tactic.WLOGResult, Mathlib.Tactic.Peel.eventually_imp, Mathlib.Tactic.TFAE.proveTFAE, Mathlib.Tactic.ModCases.IntMod.onModCases_start, Mathlib.Tactic.Nontriviality.subsingleton_or_nontrivial_elim, Lean.MVarId.subsingleton, Mathlib.Tactic.renameBVarTarget]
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

## wlog, peel, tfae and the tactics of the context

### Overview

A written proof often says "without loss of generality", "the two statements have the same form, so it is sufficient to compare their bodies", "the following conditions are equivalent", or "consider the cases $n \equiv 0, 1, 2 \pmod 3$". Each phrase has a tactic in Mathlib: `wlog`, `peel`, `tfae_have` with `tfae_finish`, and `mod_cases`. This section explains these four tactics and the theorem that each one uses.

The second half of the section is about the small tactics that change the context and not the goal: `set` and `setm` give a name to a term, `rename_bvar` and `swap_var` change names, `replace` changes a hypothesis, and `nontriviality` and `subsingleton` handle the types with at most one element. The tactic `recover` is a tool to find a fault in another tactic.

### The library around it

#### Without loss of generality

The tactic `wlog h : P` splits the goal in two. The main goal gets the new hypothesis `h : P`. The side goal comes first. In it, the hypothesis `h : ¬ P` holds, and the hypothesis `this` says that the goal follows from $P$ for all values of the variables. The side goal is the reduction: it shows that the case $\lnot P$ follows from the case $P$, usually by symmetry.

```lean
example (a b : ℕ) : min a b ≤ max a b := by
  wlog h : a ≤ b generalizing a b
  · rw [min_comm, max_comm]
    exact this b a (by omega)
  · simp [h]
```

The option `generalizing a b` reverts only $a$ and $b$, so that `this` is a statement for all $a$ and $b$, and the side goal can apply it to $b$ and $a$. With no option, the tactic reverts the whole context. The variant `wlog! h : P` also applies `push Not` to the hypothesis `h : ¬ P`.

| Lean name | Statement |
|---|---|
| `Lean.MVarId.wlog` | the function that splits the goal, for use in other tactics |
| `Mathlib.Tactic.WLOGResult` | the two new goals, the names of the new hypotheses, and the reverted variables |
| `Mathlib.Tactic.WLOGResult.reductionGoal` | the goal with $\lnot P$ that reduces to the case $P$ |
| `Mathlib.Tactic.WLOGResult.hypothesisGoal` | the goal with the hypothesis $P$ |

#### Peel

The tactic `peel h` removes the same quantifiers from a hypothesis $h$ and from the goal. If $h$ is `∀ ε > 0, ∃ N, ∀ n ≥ N, f n < ε` and the goal is the same statement with $\le$, then `peel h with ε hε N n hn h'` introduces the variables and leaves the goal `f n ≤ ε` with `h' : f n < ε`. The tactic works with $\forall$, $\exists$, and the quantifiers of filters $\forall^f$ and $\exists^f$.

The step for each quantifier is a monotonicity lemma. For $\forall$ and $\exists$ the lemmas are in the core of Lean. For filters, the module has `Mathlib.Tactic.Peel.eventually_imp`: if $p(x) \to q(x)$ for all $x$, then $\forall^f x, p(x)$ implies $\forall^f x, q(x)$. The lemma `Mathlib.Tactic.Peel.frequently_imp` is the same for $\exists^f$. The tactic is weaker than a proof by hand: it cannot prove the goal from $h$ when the bodies are equivalent only for some values of the variables. On a goal `(∀ x, p x) ↔ ∀ x, q x`, the form `peel with x` leaves the goal `p x ↔ q x`, with `Mathlib.Tactic.Peel.eventually_congr` for filters.

#### The following are equivalent

The statement `TFAE [P₁, P₂, P₃]` says that the propositions of the list are equivalent in pairs. A proof needs a set of implications whose graph is strongly connected. The tactic `tfae_have 1 → 2 := t` adds the hypothesis `tfae_1_to_2 : P₁ → P₂`. The forms `tfae_have 1 ← 2` and `tfae_have 1 ↔ 2` give the reverse implication and the equivalence. When the context has enough implications, `tfae_finish` closes the goal.

```lean
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (h₃ : R → P) : TFAE [P, Q, R] := by
  tfae_have 1 → 2 := h₁
  tfae_have 2 → 3 := h₂
  tfae_have 3 → 1 := h₃
  tfae_finish
```

The function `Mathlib.Tactic.TFAE.proveTFAE` builds the proof. It reduces `TFAE` to a chain $P_1 \to P_2 \to \dots \to P_n$ and the implication $P_n \to P_1$. It proves each step by a search by depth in the graph of the hypotheses, with `Mathlib.Tactic.TFAE.dfs`. The old form `tfae_have 1 → 2` with no `:=` is deprecated, because it puts the new goal of the implication in a place that a reader does not expect. It gives a warning that names the option to turn it off.

#### Cases modulo n

The tactic `mod_cases h : e % 3` splits the goal in three cases, with `h : e ≡ 0 [ZMOD 3]`, `h : e ≡ 1 [ZMOD 3]` and `h : e ≡ 2 [ZMOD 3]` for `e : ℤ`. For `e : ℕ` the hypotheses use `[MOD 3]`. The modulus must be a positive numeral.

The proof is a chain. The predicate `Mathlib.Tactic.ModCases.IntMod.OnModCases n a b p` says that $p$ follows if $a \equiv z \pmod n$ for some $z$ with $b \le z < n$. The function `Mathlib.Tactic.ModCases.IntMod.onModCases_start` gives $p$ from the case $b = 0$, because each integer has a residue in $[0, n)$. The step `Mathlib.Tactic.ModCases.IntMod.onModCases_succ` splits off the case $z = b$ as a new goal, and `Mathlib.Tactic.ModCases.IntMod.onModCases_stop` ends the chain at $b = n$, where no case is left. The functions for `ℕ` are in the namespace `Mathlib.Tactic.ModCases.NatMod`.

#### Names in the context

The tactic `set x := e with h` adds a local definition $x := e$, replaces each $e$ in the goal and the context by $x$, and adds `h : x = e`. The form `with ← h` adds `h : e = x`, and `set!` makes no replacement. The tactic `setm` takes a pattern with named holes: `setm ∃ _, _ = ?a` on the goal `∃ n, n = 2 ^ 10 - 1` adds `a := 2 ^ 10 - 1` and gives the goal `∃ n, n = a`.

The tactic `rename' h => h'` renames a hypothesis, and `rename' a => b, b => a` swaps two names. The tactic `swap_var a ↔ b` swaps two names in all the hypotheses and the goal. The tactic `rename_bvar n → m` changes the name of a bound variable in the goal, and `rename_bvar n → m at h` does it in $h$. The function `Mathlib.Tactic.renameBVarTarget` does this in the goal. The kernel does not see these names, so the change has no effect on the proof.

The tactic `replace h : t := e` replaces the hypothesis $h$ by a new one with the same name. The form `replace h : t` with no proof is deprecated, because the new goal appears in a place that a reader does not expect: use `replace h : t := _` instead. The tactic `substs h₁ h₂` is deprecated, because `subst h₁ h₂` now does the same.

#### Nontrivial and subsingleton types

Many lemmas need `Nontrivial R`: a type with two distinct elements. The tactic `nontriviality R` adds this instance. It first looks for an instance, then for a hypothesis `a ≠ b` or `a < b` in $R$. If this fails, it uses `Mathlib.Tactic.Nontriviality.subsingleton_or_nontrivial_elim`: a proposition $p$ follows from `Subsingleton R → p` and `Nontrivial R → p`. It proves the case of a subsingleton with `simp` and the lemmas with the attribute `@[nontriviality]`. For example, an equation in $R$ holds in a subsingleton, because all elements are equal.

The tactic `subsingleton` proves a goal `x = y` when the type of $x$ has at most one element. It uses proof irrelevance, an instance `Subsingleton α`, and the fact that two lawful instances of `BEq α` are equal. The function `Lean.MVarId.subsingleton` is the same procedure for use in other tactics. The form `subsingleton [inst]` adds instances for the search.

The tactic `recover tac` runs `tac` and then puts back the goals that `tac` removed with no proof. A tactic with this fault gives the error that the declaration has metavariables. With `recover`, the lost goal comes back and the user can see it. The function `Mathlib.Tactic.getUnassignedGoalMVarDependencies` finds these goals.

#### Common errors

1. The side goal of `wlog` cannot use `this` with the arguments in the other order. The variables were not reverted. Add `generalizing a b`.
2. `tfae_finish` fails with all the implications in the context. The hypotheses must refer to the same propositions as the list, with no change of form. Check that each `tfae_have` names the indices of the list, and that the graph of the implications is strongly connected.
3. `mod_cases h : n % k` fails with a variable $k$. The modulus must be a numeral. Bound `n % k` with the lemma that a remainder is less than the divisor, and use `interval_cases` on it, or state the cases by hand.

### Exercises

1. (A) Prove `∀ n : ℤ, n ^ 2 % 3 ≠ 2` with `mod_cases h : n % 3`. In each case, use `Int.ModEq` to rewrite the square.
2. (A) Use `set y := x + 1 with hy` on the goal `(x + 1) ^ 2 = (x + 1) * (x + 1)`, and close the goal with `ring`.
3. (B) Given `h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |f n| < ε`, prove `∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ ε` with `peel h with ε hε N n hn h'`, and explain why `peel` cannot prove the converse.
4. (B) Prove `TFAE [a ≤ b, ¬ b < a, max a b = b]` in a linear order with three `tfae_have` steps and `tfae_finish`.
5. (B) Prove `max a b = max b a` in a linear order with `wlog h : a ≤ b generalizing a b`.
6. (C) Prove `Mathlib.Tactic.Nontriviality.subsingleton_or_nontrivial_elim` by hand, from the fact that a type either has two distinct elements or has at most one.

### Reference

<?reference?>

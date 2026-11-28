---
title: Simprocs, simps and push
kind: api
modules:
  - Mathlib.Tactic.Simproc.Divisors
  - Mathlib.Tactic.Simproc.ExistsAndEq
  - Mathlib.Tactic.Simproc.Factors
  - Mathlib.Tactic.Push
  - Mathlib.Tactic.Push.Attr
  - Mathlib.Tactic.SimpIntro
  - Mathlib.Tactic.SimpRw
  - Mathlib.Tactic.SimpLibraryNote
  - Mathlib.Tactic.Simps
  - Mathlib.Tactic.Simps.Basic
  - Mathlib.Tactic.Simps.NotationClass
  - Mathlib.Tactic.Says
explains:
  E2: [Mathlib.Tactic.Push.push, Mathlib.Tactic.Push.pull, Mathlib.Tactic.Push.not_forall_eq, Mathlib.Tactic.Push.not_and_or_eq, ExistsAndEq.existsAndEq, Nat.primeFactorsList_ofNat, Simps.Config, Mathlib.Tactic.Says.says]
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

## Simprocs, simps and push

### Overview

Section 1 of this chapter explains `simp` as a rewriting with lemmas. Mathlib adds three kinds of tools around it. A simproc is a program that `simp` runs on a term, and that returns a proof of an equation; it can compute where no finite set of lemmas can. The attribute `@[simps]` writes the `simp` lemmas for a new definition. The tactics `push` and `pull` are `simp` calls with a restricted set of lemmas, which move one operation inward or outward.

This section also explains the small tactics `simp_rw`, `simp_intro` and `says`. They change how `simp` runs, but not what it can prove.

### The library around it

#### Simprocs that compute

A simproc is declared with a pattern. When `simp` meets a term that matches the pattern, it runs the program. If the program returns a result, `simp` uses its proof. The modules of this section give three simprocs for numbers.

| Lean name | Statement |
|---|---|
| `Nat.primeFactorsList_ofNat` | rewrites `Nat.primeFactorsList n` for a numeral $n$ to the explicit list |
| `Nat.divisors_ofNat` | rewrites `Nat.divisors n` for a numeral $n$ to the explicit finite set |
| `Nat.properDivisors_ofNat` | the same for the proper divisors |
| `ExistsAndEq.existsAndEq` | removes a quantifier $\exists a$ whose body forces $a = a'$ |

The simproc `Nat.primeFactorsList_ofNat` is in the default `simp` set. So `simp` proves `Nat.primeFactorsList 360 = [2, 2, 2, 3, 3, 5]`. Its proof uses the predicate `Mathlib.Meta.Simproc.FactorsHelper`: `FactorsHelper n a l` says that $l$ is the sorted list of prime factors of $n$, and that all of them are at least $a$. The lemma `Mathlib.Meta.Simproc.FactorsHelper.cons` adds one factor $b$: if $n = b m$, $a < b$, the least prime factor of $b$ is $b$ itself, and $l$ is the list for $m$, then $b :: l$ is the list for $n$. The program finds the factors, and the kernel checks only the products and the comparisons.

The simprocs for divisors are declared with `dsimproc_decl`. They are not in the default set, so a proof names them: `simp [Nat.divisors_ofNat]` proves `Nat.divisors 12 = {1, 2, 3, 4, 6, 12}`.

The simproc `ExistsAndEq.existsAndEq` is in the default set. It looks inside the body of `∃ a, P a` for an equation `a = a'` or `a' = a` under conjunctions and other quantifiers $\exists$. If it finds one, it replaces $a$ with $a'$ and removes the quantifier. For example it rewrites `∃ a, p a ∧ ∃ b, a = f b ∧ q b` to `∃ b, p (f b) ∧ q b`. This is the step of a written proof that says "take $a = f(b)$".

#### push and pull

The tactic `push c` moves the head `c` deeper into a term. It uses the lemmas with the attribute `@[push]`, which have the form `c (...) = ... c ...`. The tactic `pull c` uses the same lemmas from right to left, and moves `c` up. The most common use is `push Not`, which moves negations inward.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.Push.push` | the main function of the tactic `push` |
| `Mathlib.Tactic.Push.pull` | the main function of the tactic `pull` |
| `Mathlib.Tactic.Push.not_forall_eq` | $(\lnot \forall x, s(x)) = (\exists x, \lnot s(x))$ |
| `Mathlib.Tactic.Push.not_and_eq` | $\lnot (p \land q) = (p \to \lnot q)$ |
| `Mathlib.Tactic.Push.not_and_or_eq` | $\lnot (p \land q) = (\lnot p \lor \lnot q)$, used with the option `+distrib` |
| `Mathlib.Tactic.Push.Config` | the options of the tactic, with the field `distrib` |

The default rule for $\lnot (p \land q)$ is the implication $p \to \lnot q$. This form is constructive and fits the use with `intro`. The option `push +distrib Not` gives the disjunction $\lnot p \lor \lnot q$ instead. The goal `¬ ∀ ε > 0, ∃ δ > 0, δ < ε` becomes `∃ ε > 0, ∀ δ > 0, ε ≤ δ`, and the names of the bound variables stay the same.

The tactic works with other heads too. `push _ ∈ _` rewrites `x ∈ {y} ∪ zᶜ` to `x = y ∨ ¬ x ∈ z`. `pull _ ∈ _` does the inverse. `push (disch := positivity) Real.log` rewrites $\log(a b^2)$ to $\log a + 2 \log b$, and it proves the side conditions $a \ne 0$ and $b \ne 0$ with `positivity`. The commands `#push` and `#pull` show the result on a term, and `#push_discr_tree` shows the lemmas that `push` knows for a head.

The module `Mathlib.Tactic.Push.Attr` declares the attribute `@[push]`. It sorts each lemma by its head with the type `Mathlib.Tactic.Push.Head`, which can be a constant, a quantifier $\forall$ or a function. The lemma is a push lemma for the head of its left side, and the module also records it as a pull lemma for the head that its right side brings up.

#### The attribute simps

A definition of a structure, such as an equivalence or a homomorphism, has projections. A proof needs lemmas such as `(e.trans f) x = f (e x)`. The attribute `@[simps]` writes these lemmas. For a definition `foo` with value `⟨a, b⟩`, it adds the lemmas `foo_fst` and `foo_snd` with the attribute `@[simp]`. With an argument, `@[simps apply symm_apply]` makes only the lemmas for these projections.

The options are in `Simps.Config`. The field `Simps.Config.fullyApplied` chooses between the form `foo x = ...` and the form `⇑foo = fun x => ...`. The field `Simps.Config.isSimp` chooses whether the new lemmas get the attribute `@[simp]`. The variant `@[simps?]` prints the lemmas that it adds.

A structure with a coercion to functions has projections with custom names. The command `initialize_simps_projections` tells `@[simps]` which names to use. For example the projections of `Equiv` are `apply` and `symm_apply`, not `toFun` and `invFun`. The library note `LibraryNote.custom_simps_projection` explains this. The module `Mathlib.Tactic.Simps.NotationClass` declares the attribute `@[notation_class]`. A class with this attribute, such as the class of the notation `+`, gives `@[simps]` a default projection, so that the lemma is stated with `+` and not with the field name.

#### simp_rw, simp_intro and says

The tactic `simp_rw [h₁, h₂]` rewrites with each lemma in order, as `simp only [h₁]` and then `simp only [h₂]`. Unlike `rw`, it rewrites under binders, such as inside `∀ x` or `∑ i ∈ s`. The tactic `simp_intro x y` introduces the variables `x` and `y` and simplifies the type of each one.

The combinator `says` keeps a proof stable. A user writes `simp? says simp only [foo, bar]`. In normal use Lean runs only the second tactic. When the option of verification is on, as in the checks of the library, Lean runs `simp?` as well and checks that it still prints the same suggestion. Thus a change in the `simp` set shows up as an error, and not as a slow proof.

The library note `LibraryNote.Simp_lemmas_with_weak_keys` explains a fault of some `simp` lemmas. If the left side of a lemma has a variable as its head, the lemma is tried on each term, and `simp` becomes slow.

#### Common errors

1. `simp` does not compute `Nat.divisors 12`. The simproc `Nat.divisors_ofNat` is not in the default set. Write `simp [Nat.divisors_ofNat]` or use `decide`.
2. `push Not` gives `p → ¬ q` where a proof needs `¬ p ∨ ¬ q`. Use `push +distrib Not`. The option is a field of `Mathlib.Tactic.Push.Config`.
3. `@[simps]` on a definition that does not unfold to a constructor adds no useful lemma, and the linter of the attribute warns. Write the value as a structure instance `{ toFun := ..., ... }`, or state the lemmas by hand.

### Exercises

1. (A) Prove `Nat.primeFactorsList 84 = [2, 2, 3, 7]` with `simp`, and give the chain of `Mathlib.Meta.Simproc.FactorsHelper.cons` steps.
2. (A) Apply `push Not` to `¬ ∀ x : ℝ, ∃ y, x < y ∧ y < x + 1`, then apply `push +distrib Not` to the same goal, and compare.
3. (B) Prove `∃ a : ℕ, a = 3 ∧ a + 1 = 4` with `simp`, and name the simproc that removes the quantifier.
4. (B) Define `f : ℕ × ℕ → ℕ × ℕ` that swaps the two parts with `@[simps]`, and use the new lemmas to prove `f (f p) = p`.
5. (B) Explain why `rw [Nat.add_comm]` fails on `∀ n, n + 1 = 1 + n` and `simp_rw [Nat.add_comm]` works.
6. (C) Find a lemma with `@[push]` for `Real.log`, and prove that the `pull` form of `Real.log a + Real.log b` needs the conditions $a \ne 0$ and $b \ne 0$.

### Reference

<?reference?>

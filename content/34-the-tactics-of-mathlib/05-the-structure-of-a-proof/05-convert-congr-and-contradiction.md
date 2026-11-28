---
title: convert, congr! and the forms of contradiction
kind: api
modules:
  - Mathlib.Tactic.Convert
  - Mathlib.Tactic.CongrExclamation
  - Mathlib.Tactic.CongrM
  - Mathlib.Tactic.Contrapose
  - Mathlib.Tactic.ByContra
  - Mathlib.Tactic.ByCases
  - Mathlib.Tactic.ApplyFun
explains:
  E2: ["Lean.MVarId.congrN!", "Congr!.Config", "Congr!.plausiblyEqualTypes", Lean.MVarId.convert, Convert.CheapConfig, Mathlib.Tactic.Contrapose.contrapose₁, Mathlib.Tactic.Contrapose.contrapose_iff₄, Mathlib.Tactic.applyFunHyp, Mathlib.Tactic.maybeProveInjective, Mathlib.Tactic.ApplyFun.le_of_le]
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

## convert, congr! and the forms of contradiction

### Overview

A written proof often says "this is almost the statement of the lemma" or "suppose not". The first phrase means that the goal and a known fact have the same shape and differ only in some parts, which are equal for a simple reason. The second phrase changes the goal to its contrapositive or to a contradiction. This section is about the tactics for these two steps: `convert`, `congr!` and `congrm` for the first, and `contrapose`, `by_contra!` and `by_cases!` for the second. It also covers `apply_fun`, which applies a function to both sides of an equation or an inequality.

All of these tactics rest on two small principles of logic. The first is congruence: from $f = g$ and $a = b$ it follows that $f(a) = g(b)$. The second is the law of contraposition: $P \to Q$ is equivalent to $\lnot Q \to \lnot P$. The modules of the section turn these two principles into procedures that act on a goal.

### The library around it

#### congr! and the principle of congruence

The module `Mathlib.Tactic.CongrExclamation` defines `congr!`. On a goal $f(a_1, \dots, a_n) = g(b_1, \dots, b_n)$ it makes the goals $f = g$ and $a_i = b_i$, and it repeats this on each new goal. The recursion is `Lean.MVarId.congrN!`. At each step it first tries to close the goal: by `rfl`, by `assumption`, by the elimination rule of a subsingleton when the type has at most one element, and by the irrelevance of proofs. Only if this fails does it split the goal again. So a goal that is true for a trivial reason disappears, and the goals that remain are the real differences between the two sides.

The splitting step tries a list of methods in a fixed order, `Lean.MVarId.congrPasses!`. They are: a lemma tagged `@[congr]` for the head of the goal (`Lean.MVarId.userCongr?`), a congruence lemma for heterogeneous equality made for the head function (`Lean.MVarId.smartHCongr?`), the congruence lemmas of `simp` (`Lean.MVarId.congrSimp?`), the elimination of a subsingleton, the case of two instances of boolean equality, extensionality for functions when one side is a lambda (`Lean.MVarId.obviousFunext?`), and the congruence of implications and of $\Pi$ types (`Lean.MVarId.congrImplies?'` and `Lean.MVarId.congrPi?`). Before each step `congr!` introduces the bound variables, and the clause `congr! with x ⟨y, z⟩` names them with `rintro` patterns.

A relation other than equality is first changed to an equality if it is reflexive: a goal $R\,x\,y$ for $R$ tagged `@[refl]` becomes $x = y$, because $x = y$ implies $R\,x\,y$. A goal $p \leftrightarrow q$ becomes $p = q$ during the work and returns to $p \leftrightarrow q$ at the end.

**Fact.** Each step of `congr!` is sound: if all the new goals hold, then the old goal holds.

*Reason.* Each method applies a lemma whose conclusion is the old goal and whose hypotheses are the new goals. For the main step this lemma is the congruence rule $f = g \to a = b \to f(a) = g(b)$, which follows from the substitution of equals. $\square$

The converse is false, and this is the main danger of the tactic. A new goal can be false while the old goal is true. On the goal $f(g(x + y)) = f(g(y + x))$, the full recursion gives $x = y$ and $y = x$, which are false in general, while the old goal follows from the commutativity of addition. The depth bound `congr! 2` stops after two levels and gives the goal $x + y = y + x$. The default bound is about eight times the depth of the goal. The function `Congr!.plausiblyEqualTypes` adds a second guard: `congr!` does not make a goal $\alpha = \beta$ between two types unless the two types have the same head, so it does not make goals such as $\mathbb{R} = \mathbb{Z}$.

The record `Congr!.Config` holds the options. The most used fields are `Congr!.Config.transparency` (the unfolding allowed when lemmas are applied, reducible by default), `Congr!.Config.closePre` and `Congr!.Config.closePost` (whether to try to close goals before and after each step), `Congr!.Config.etaExpand`, and `Congr!.Config.sameFun` (split only when the two head functions are equal). The value `Congr!.Config.unfoldSameFun` is a ready configuration with a careful strategy, used as `congr! (config := .unfoldSameFun)`.

#### convert

The module `Mathlib.Tactic.Convert` defines `convert e`. If `e` has the type $t$ and the goal is $t'$, it closes the goal with `Eq.mp h e` for a new goal $h : t = t'$, and it calls `congr!` on $h$. The function is `Lean.MVarId.convert`. The result is the list of the differences between $t$ and $t'$.

| Form | Effect |
| --- | --- |
| `convert e` | goal $t'$ closed by `e : t`, with the differences as new goals |
| `convert ← e` | the new goals have the sides in the other order |
| `convert e using n` | the recursion of `congr!` stops at depth $n$ |
| `convert! e` | the side goals are closed at the default transparency |
| `convert_to t` | the goal becomes $t$, with the goals of $t' = t$ |
| `ac_change t` | as `convert_to t`, then the new goals are tried by associativity and commutativity |

The two configurations `Convert.CheapConfig` and `Convert.ExpensiveConfig` differ only in the defaults: `convert` unfolds only reducible definitions when it closes side goals, and `convert!` unfolds all. The function `Convert.elabConfig` chooses between them. The function `Lean.MVarId.convertLocalDecl` is the form for a hypothesis, used by `convert ... at h`.

A typical use is a lemma that is stated for $n + 1$ when the goal has $1 + n$:

```lean
example (f : ℕ → ℕ) (h : ∀ n, f (n + 1) = 0) (n : ℕ) : f (1 + n) = 0 := by
  convert h n using 2
  omega
```

Here `using 2` stops at the arguments of `f`, so the only new goal is $1 + n = n + 1$.

#### congrm

The module `Mathlib.Tactic.CongrM` defines `congrm e` with a pattern `e`. The pattern has holes `?_` or `?name` and is matched against both sides of the goal at once. Each hole gives the goal that the two subterms at its position are equal. So `congrm` is `congr!` with the shape of the recursion given by the user, and it does not go too deep. The goal can be an equation, an equivalence, a heterogeneous equality, or a reflexive relation.

#### contrapose, by_contra! and by_cases!

The module `Mathlib.Tactic.Contrapose` defines `contrapose`. On the goal $P \to Q$ it makes the goal $\lnot Q \to \lnot P$, and on $P \leftrightarrow Q$ it makes $\lnot P \leftrightarrow \lnot Q$. The form `contrapose h` acts on a hypothesis: it is `revert h; contrapose; intro h`. The form `contrapose!` then pushes the negations inside with `push Not`, so that $\lnot (a < b)$ becomes $b \leq a$.

The tactic applies one of eight small lemmas, and the table shows six of them. The choice depends on whether $P$ and $Q$ are already negations, so that `contrapose` does not make a double negation:

| Lemma | Statement | Classical |
| --- | --- | --- |
| `Mathlib.Tactic.Contrapose.contrapose₁` | $(\lnot Q \to \lnot P) \to P \to Q$ | yes |
| `Mathlib.Tactic.Contrapose.contrapose₂` | $(\lnot Q \to P) \to \lnot P \to Q$ | yes |
| `Mathlib.Tactic.Contrapose.contrapose₃` | $(Q \to \lnot P) \to P \to \lnot Q$ | no |
| `Mathlib.Tactic.Contrapose.contrapose₄` | $(Q \to P) \to \lnot P \to \lnot Q$ | no |
| `Mathlib.Tactic.Contrapose.contrapose_iff₁` | $(\lnot P \leftrightarrow \lnot Q) \to (P \leftrightarrow Q)$ | yes |
| `Mathlib.Tactic.Contrapose.contrapose_iff₄` | $(P \leftrightarrow Q) \to (\lnot P \leftrightarrow \lnot Q)$ | no |

The column "Classical" shows which lemmas need the law of the excluded middle. For example, `Mathlib.Tactic.Contrapose.contrapose₄` is the rule modus tollens, which holds in intuitionistic logic: from $Q \to P$ and $\lnot P$, a proof of $Q$ gives a proof of $P$ and so a contradiction. The lemma `Mathlib.Tactic.Contrapose.contrapose₁` needs a proof by contradiction, because from $\lnot Q \to \lnot P$ and $P$ it gets only $\lnot \lnot Q$. The option `Mathlib.Tactic.Contrapose.contrapose.negate_iff` turns off the case of $\leftrightarrow$.

The module `Mathlib.Tactic.ByContra` defines `by_contra! h`. On a goal $p$ it adds `h : ¬p`, pushes the negation inside, and makes the goal a contradiction. The form `by_contra! h : q` checks that $q$ and the normal form of $\lnot p$ agree, and keeps $q$ as written. The name can be an `rcases` pattern, so `by_contra! rfl` on the goal $s \neq \emptyset$ substitutes $s = \emptyset$ at once. The module `Mathlib.Tactic.ByCases` defines `by_cases! h : p`, which is `by_cases h : p` with `push Not at h` in the second goal: `by_cases! h : a < b` gives the cases `h : a < b` and `h : b ≤ a`.

#### apply_fun

The module `Mathlib.Tactic.ApplyFun` defines `apply_fun f at h` and `apply_fun f` for the goal. For a hypothesis it uses the rule of the function, `Mathlib.Tactic.applyFunHyp`:

| Hypothesis | New hypothesis | Side goal |
| --- | --- | --- |
| $a = b$ | $f(a) = f(b)$ | none |
| $a \leq b$ | $f(a) \leq f(b)$ | `Monotone f` |
| $a < b$ | $f(a) < f(b)$ | `StrictMono f` |
| $a \neq b$ | $f(a) \neq f(b)$ | `Function.Injective f` |

For the goal the direction is reversed, with `Mathlib.Tactic.applyFunTarget`: to prove $a = b$ it is enough to prove $f(a) = f(b)$ if $f$ is injective, and to prove $a \leq b$ it is enough to prove $f(a) \leq f(b)$ if $f$ is an order isomorphism, by `Mathlib.Tactic.ApplyFun.le_of_le`. The function `Mathlib.Tactic.maybeProveInjective` tries to close the goal of injectivity from the hypotheses, or from the fact that $f$ is an equivalence. A side goal of monotonicity is tried with `mono`. A clause `using P` gives the side fact directly.

#### Common errors

1. `convert` without `using` goes as deep as it can, and it can leave false goals such as $x = y$ when the true difference is $x + y = y + x$. Add `using 1` or `using 2`, and raise the number until the goals are true.
2. `contrapose` acts on the goal only. To use a hypothesis `h : P` in the contrapositive, write `contrapose h` or `contrapose! h`, which first reverts `h`.
3. `apply_fun f at h` with `h : a ≤ b` gives the side goal `Monotone f`. If `f` is not monotone the side goal is false, and the proof cannot go on. Check the side goal before the proof continues.

### Exercises

1. (A) Give the new goals of `congr!` and of `congr! 1` on the goal $(x + 0) \cdot y = x \cdot (y + 0)$ for $x, y \in \mathbb{N}$. Which of them hold?
2. (A) Write a proof of $\lnot(a < b) \to b \leq a$ with `contrapose!` in mind: write the goal after the call, and say which lemma of the table it uses.
3. (B) Prove the lemma `Mathlib.Tactic.Contrapose.contrapose₃` in intuitionistic logic, and show that `Mathlib.Tactic.Contrapose.contrapose₁` implies the law of double negation $\lnot\lnot Q \to Q$.
4. (B) Let $f = \sin$. Explain why `apply_fun f at h` for `h : a ≤ b` gives a side goal that cannot be proved, and find an interval on which the step is valid.
5. (B) The goal is `Finset.card s = Finset.card t` and the hypothesis is `h : s = t`. Explain why `congr!` closes it, and what goal `congrm Finset.card ?_` leaves.
6. (C) Show that the congruence rule $f = g \to a = b \to f(a) = g(b)$ fails for a dependent function $f : \Pi x : \alpha, \beta(x)$ when the equation $f(a) = g(b)$ is read in one type, and explain why `congr!` uses heterogeneous equality for this case.

### Reference

<?reference?>

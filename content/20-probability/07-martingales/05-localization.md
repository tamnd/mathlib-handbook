---
title: Localization
kind: theory
modules:
  - Mathlib.Probability.Process.LocalProperty
explains:
  E3: [ProbabilityTheory.Locally]
  E2: [ProbabilityTheory.IsStable, ProbabilityTheory.IsPreLocalizingSequence, ProbabilityTheory.IsLocalizingSequence, ProbabilityTheory.IsPreLocalizingSequence.isLocalizingSequence_biInf, ProbabilityTheory.IsStable.locally_of_isPreLocalizingSequence, ProbabilityTheory.IsStable.locally_induction]
  E1: auto
lower:
  ProbabilityTheory.IsStable: "a hypothesis class on properties of processes, the condition under which Locally behaves well"
  ProbabilityTheory.IsPreLocalizingSequence: "the weak form of the sequences of stopping times in the definition of Locally, without monotonicity"
  ProbabilityTheory.IsLocalizingSequence: "the sequences of stopping times in the definition of Locally"
  ProbabilityTheory.IsPreLocalizingSequence.isLocalizingSequence_biInf: "a construction step that makes an IsPreLocalizingSequence monotone, used by the criterion for Locally"
  ProbabilityTheory.IsStable.locally_of_isPreLocalizingSequence: "a criterion for Locally that drops the monotonicity of the stopping times"
  ProbabilityTheory.IsStable.locally_induction: "the transitivity of Locally for a stable property, a consequence of IsStable.locally_locally_iff"
families: []
requires: [V03, V13, V15, V18, V20.C01, V20.C02, V20.C03, V20.C04, V20.C05, V20.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Localization

### Overview

Many theorems on processes need a bound or an integrability condition that holds only up to a stopping time. A Brownian motion started at an arbitrary point is not bounded, but it is bounded up to the time it first leaves $[-n, n]$. A stochastic integral is a martingale only when its integrand is integrable enough, but it is a martingale up to suitable stopping times. *Localization* makes this precise: a process has a property *locally* if a sequence of stopping times that tends to infinity cuts it into pieces that have the property.

This section defines localizing sequences and the local version of a property, studies the properties that are *stable* under stopping, and proves the three facts that make localization usable: a property implies its local version, the monotonicity of the stopping times can be dropped, and the local version of the local version is the local version. The setting is the continuous time of Section 4. The time set is linearly ordered with a least element $\bot$ and the order topology, and the stopping times take values in the time set with an added top element $\top = \infty$.

### Definitions

Let $(\mathcal{F}_t)$ be a filtration on $(\Omega, \mathcal{F}, P)$ with time set $I$, and let $X = (X_t)_{t \in I}$ be a process with values in a space $E$ with a zero. For a stopping time $\tau$ write $X^\tau_t = X_{\min(t, \tau)}$, the stopped process of Section 2.

**Definition (Localizing sequence).** A sequence $(\tau_n)_{n \ge 0}$ of stopping times is *pre-localizing* if $\tau_n \to \infty$ almost surely. It is *localizing* if, in addition, $n \mapsto \tau_n(\omega)$ is increasing for almost every $\omega$.

These are the structures `IsPreLocalizingSequence 𝓕 τ P`, with the fields `isStoppingTime` and `tendsto_top`, and `IsLocalizingSequence 𝓕 τ P`, which adds the field `mono`.

**Definition (Local property).** Let $p$ be a property of processes. The process $X$ has $p$ *locally* if there is a localizing sequence $(\tau_n)$ such that for each $n$ the process
$$t \mapsto \mathbf{1}_{\{\tau_n > \bot\}}\, X_{\min(t, \tau_n)}$$
has the property $p$.

::: mathlib
`ProbabilityTheory.Locally` · `Mathlib.Probability.Process.LocalProperty`

`Locally p 𝓕 X P` is `∃ τ, IsLocalizingSequence 𝓕 τ P ∧ ∀ n, p (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n))`. The time set needs `LinearOrder`, `OrderBot` and `OrderTopology`, and the codomain needs `Zero`. `Locally.localSeq` chooses a localizing sequence.

<?decl ProbabilityTheory.Locally?>
:::

The indicator of $\{\tau_n > \bot\}$ removes the paths that are stopped at the start. Without it, $X_0$ itself would have to satisfy the condition of $p$ at each stage. With it, a process with a non-integrable start can still be a local martingale, as the examples show.

**Definition (Stable property).** A property $p$ of processes is *stable* if for each process $X$ with $p$ and each stopping time $\tau$, the process $\mathbf{1}_{\{\tau > \bot\}} X^\tau$ has $p$.

This is `IsStable 𝓕 p`. Boundedness by a constant is stable, and so is the property of being a martingale in discrete time, by the optional stopping theorem of Section 2 and the $\mathcal{F}_0$-measurability of $\{\tau > \bot\}$. A property such as "$X_t \ge 1$ for each $t$" is not stable, because a stopping time with $\tau = \bot$ gives the process $0$.

### Theorems and proofs

**Proposition (First rules).** Let $p$ and $q$ be properties of processes.

1. If $X$ has $p$, then $X$ has $p$ locally.
2. If $p$ implies $q$ and $X$ has $p$ locally, then $X$ has $q$ locally.
3. If $(\tau_n)$ and $(\sigma_n)$ are localizing, so is $(\min(\tau_n, \sigma_n))$.

*Proof.* For 1, take $\tau_n = \infty$ for each $n$. This is a localizing sequence, $\{\tau_n > \bot\} = \Omega$ and $X^{\infty} = X$. For 2, keep the same sequence. For 3, the minimum of two stopping times is a stopping time, the minimum of two increasing sequences is increasing, and the minimum of two sequences that tend to $\infty$ tends to $\infty$. $\square$

In Mathlib these are `Locally.of_prop`, with `isLocalizingSequence_const_top`, then `Locally.mono` and `IsLocalizingSequence.min`.

**Proposition (Stability passes to the local version).** If $p$ is stable, then "$X$ has $p$ locally" is stable. If $p$ and $q$ are stable, $X$ has "$p$ and $q$" locally if and only if $X$ has $p$ locally and $q$ locally.

*Proof.* Let $(\tau_n)$ localize $X$ for $p$, and let $\sigma$ be a stopping time. Put $Y = \mathbf{1}_{\{\sigma > \bot\}} X^\sigma$. Stopping twice is stopping at the minimum (`stoppedProcess_stoppedProcess`), and indicators of $\mathcal{F}_0$-sets commute with stopping (`stoppedProcess_indicator_comm`). So
$$\mathbf{1}_{\{\tau_n > \bot\}} Y^{\tau_n} = \mathbf{1}_{\{\sigma > \bot\}} \big(\mathbf{1}_{\{\tau_n > \bot\}} X^{\tau_n}\big)^{\sigma},$$
which has $p$ by stability. So the same sequence localizes $Y$ for $p$. For the second claim, the direction from left to right is part 2 of the first rules. For the other direction, let $(\tau_n)$ localize for $p$ and $(\sigma_n)$ for $q$. Their minimum $\rho_n$ is localizing, and $\mathbf{1}_{\{\rho_n > \bot\}} X^{\rho_n}$ is obtained from the $\tau_n$ stage by a stopping at $\sigma_n$, and from the $\sigma_n$ stage by a stopping at $\tau_n$. Stability of $p$ and $q$ gives both properties. $\square$

These are `IsStable.locally`, `IsStable.and` and `IsStable.locally_and_iff`, with the one-way form `Locally.of_and`.

From now on, let $I$ be a conditionally complete linear order with least element, dense, without a largest element, and first countable, for example $[0, \infty)$, and let the filtration be right-continuous.

**Proposition (From pre-localizing to localizing).** If $(\tau_n)$ is pre-localizing, then $\sigma_n = \inf_{j \ge n} \tau_j$ is localizing.

*Proof.* Each $\sigma_n$ is a countable infimum of stopping times, so it is a stopping time for a right-continuous filtration, by the example on infima of Section 4. The infimum over $\{j \ge n + 1\}$ is at least the infimum over $\{j \ge n\}$, so $(\sigma_n)$ increases. Where $\tau_j \to \infty$, the increasing limit of $\sigma_n$ is $\liminf_j \tau_j = \infty$. $\square$

This is `IsPreLocalizingSequence.isLocalizingSequence_biInf`.

**Theorem (Criterion with a pre-localizing sequence).** Let $p$ be stable and $(\tau_n)$ pre-localizing with $\mathbf{1}_{\{\tau_n > \bot\}} X^{\tau_n}$ in $p$ for each $n$. Then $X$ has $p$ locally.

*Proof.* Let $\sigma_n = \inf_{j \ge n} \tau_j$, localizing by the proposition. Since $\sigma_n \le \tau_n$, $\min(\sigma_n, \tau_n) = \sigma_n$ and $\{\sigma_n > \bot\} \subseteq \{\tau_n > \bot\}$. So $\mathbf{1}_{\{\sigma_n > \bot\}} X^{\sigma_n}$ is $\mathbf{1}_{\{\tau_n > \bot\}} X^{\tau_n}$ stopped at $\sigma_n$ and multiplied by $\mathbf{1}_{\{\sigma_n > \bot\}}$, which is in $p$ by stability. $\square$

This is `IsStable.locally_of_isPreLocalizingSequence`. It is the form in which localization is used: the stopping times that come from a construction are rarely monotone.

**Theorem (The local version of the local version).** Let $I$ be also second countable, $P$ finite and $p$ stable. Then $X$ has "$p$ locally" locally if and only if $X$ has $p$ locally. As a consequence, if $q$ is stable, each process with $p$ has $q$ locally, and $X$ has $p$ locally, then $X$ has $q$ locally.

*Proof idea.* One direction is the first rule 1. For the other, let $(\tau_n)$ localize $X$ for "$p$ locally", and for each $n$ let $(\sigma_{n,k})_k$ localize the $n$-th stopped process for $p$. Take times $T_n \to \infty$ in $I$. Since $\sigma_{n,k} \to \infty$ almost surely and $P$ is finite, there is $k_n$ with $P(\sigma_{n,k_n} < \min(\tau_n, T_n)) \le 2^{-n}$. By the Borel-Cantelli lemma of Chapter 2, almost surely $\sigma_{n,k_n} \ge \min(\tau_n, T_n)$ for all large $n$. So $\rho_n = \min(\tau_n, \sigma_{n,k_n})$ tends to $\infty$, and $(\rho_n)$ is pre-localizing. The process $\mathbf{1}_{\{\rho_n > \bot\}} X^{\rho_n}$ is the $p$-process of stage $(n, k_n)$, stopped once more, so it is in $p$ by stability. The criterion with a pre-localizing sequence ends the proof. For the consequence, part 2 of the first rules gives "$q$ locally" locally, and the equivalence gives $q$ locally. $\square$

The equivalence is `IsStable.locally_locally_iff`, with the extraction step `IsLocalizingSequence.isPrelocalizingSequence_inf_extraction`. The consequence is `IsStable.locally_induction`, and `IsStable.locally_induction₂` is the form with an extra stable hypothesis.

### Examples

**Example (Locally bounded processes).** Let $I = [0, \infty)$ and $X$ be real, adapted, with continuous paths. Let $\tau_n$ be the first time with $|X_t| \ge n$, and $\infty$ if there is none. For the closed set $\{|x| \ge n\}$ and continuous paths, $\{\tau_n \le t\}$ is the event that the distance from $X_s$ to the set has infimum $0$ over the rational $s \le t$ and $s = t$, so $\tau_n$ is a stopping time. The sequence increases, and $\tau_n \to \infty$ because a continuous path is bounded on each $[0, T]$. If $\tau_n > 0$, then $|X_t| \le n$ for $t \le \tau_n$ by continuity, and if $\tau_n = 0$ the indicator gives $0$. So $|\mathbf{1}_{\{\tau_n > 0\}} X^{\tau_n}| \le n$, and $X$ is locally bounded. No condition on $X_0$ is needed: the paths with $|X_0| \ge n$ are removed at stage $n$.

**Example (A local martingale that is not a martingale).** Let $I = \mathbb{N}$, let $\xi_1, \xi_2, \ldots$ be independent with $P(\xi_k = 1) = P(\xi_k = -1) = 1/2$, and let $Y$ be independent of them, with $E|Y| = \infty$. Let $\mathcal{F}_n$ be generated by $Y, \xi_1, \ldots, \xi_n$ and put $X_n = Y (\xi_1 + \cdots + \xi_n)$. Then $X_1$ is not integrable, so $X$ is not a martingale. Let $\tau_n = 0$ on $\{|Y| > n\}$ and $\tau_n = \infty$ on $\{|Y| \le n\}$. This is a stopping time, since $\{|Y| > n\} \in \mathcal{F}_0$, the sequence increases, and $\tau_n \to \infty$ because $Y$ is finite. Then $\mathbf{1}_{\{\tau_n > 0\}} X^{\tau_n} = \mathbf{1}_{\{|Y| \le n\}} Y (\xi_1 + \cdots + \xi_n)$, a martingale, since $\mathbf{1}_{\{|Y| \le n\}} Y$ is a bounded $\mathcal{F}_0$-measurable factor. So $X$ is locally a martingale.

**Example (A pre-localizing sequence that is not monotone).** Let $\tau_n = n$ for even $n$ and $\tau_n = n / 2$ for odd $n$, constant times on $[0, \infty)$. They are stopping times and tend to $\infty$, but $\tau_3 = 3/2 < 2 = \tau_2$, so the sequence is not localizing. The construction of the proposition gives $\sigma_n = \inf_{j \ge n} \tau_j$, which is $n/2$ for odd $n$ and $(n+1)/2$ for even $n$: increasing and tending to $\infty$.

**Example (A property and its local version).** Let $p$ be "$X$ is integrable at each time", that is, $E|X_t| < \infty$ for each $t$. A constant process $X_t = Y$ with an $\mathcal{F}_0$-measurable $Y$ is locally integrable, with the localizing sequence of the local martingale example, with $Y$ in place of the factor: $\mathbf{1}_{\{|Y| \le n\}} Y$ is bounded. This holds for each $\mathcal{F}_0$-measurable $Y$, also when $E|Y| = \infty$.

### The library around it

`Mathlib.Probability.Process.LocalProperty` contains all the names of this section. It works with a general property `p : (ι → Ω → E) → Prop`, so the local martingales, the locally bounded processes and the locally integrable processes are all instances of the single definition `Locally`. The stopping operations come from `Mathlib.Probability.Process.Stopping` of Section 2, in particular `stoppedProcess`, `stoppedProcess_stoppedProcess` and `IsStoppingTime.min`. The usual conditions and the infimum of stopping times come from Section 4.

The names of this section at the second depth:

- `IsStable`: a property is kept by stopping with the indicator of `{ω | ⊥ < τ ω}`.
- `IsPreLocalizingSequence`: stopping times with `τ n ω → ⊤` for almost every `ω`.
- `IsLocalizingSequence`: a pre-localizing sequence that is a.e. monotone.
- `IsPreLocalizingSequence.isLocalizingSequence_biInf`: the sequence `fun i ω ↦ ⨅ j ≥ i, τ j ω` is localizing, for a right-continuous filtration.
- `IsStable.locally_of_isPreLocalizingSequence`: a pre-localizing sequence suffices to prove `Locally p` for a stable `p`.
- `IsStable.locally_induction`: if `p` implies `Locally q` and `q` is stable, then `Locally p` implies `Locally q`.

Common errors of a learner:

- `Locally` stops the process with the indicator of `{ω | ⊥ < τ n ω}`, so a stable property must be checked for this form, not for the plain `stoppedProcess`.
- The stopping times take values in `WithTop ι`, so `τ n ω = ⊤` means that the path is not stopped.
- `IsStable.locally_locally_iff` needs a finite measure and a second countable time set, which the earlier rules do not need.

### Exercises

1. (A) Prove that a bounded process is locally bounded with the constant sequence $\tau_n = \infty$.
2. (A) Prove that the property "$|X_t(\omega)| \le c$ for each $t$ and $\omega$" is stable for each constant $c \ge 0$.
3. (A) Prove that the sum of two locally bounded real processes is locally bounded.
4. (B) Prove that the minimum of a localizing sequence and a pre-localizing sequence is pre-localizing.
5. (B) In discrete time, let $X$ be a martingale and $H$ a predictable process that is not bounded. Prove that the transform $\sum_{k=1}^{n} H_k (X_k - X_{k-1})$ is locally a martingale, with the stopping times $\tau_n = \inf\{k : |H_{k+1}| > n\}$.
6. (B) In the example of a local martingale that is not a martingale, find the law of $\tau_n$ and compute $P(\tau_n = 0)$ for $Y$ with density $1/(2y^2)$ on $|y| \ge 1$.
7. (B) Let $X$ be real and adapted, with continuous paths on $[0, \infty)$ and $X_0 = 0$. Prove that $X$ is locally integrable at each time.
8. (C) Let $p$ be stable. Prove that $X$ has $p$ locally if and only if there is a pre-localizing sequence with the property of the criterion, and explain why the right-continuity of the filtration is needed for the direction from right to left.

### Notes and history

Localization by stopping times is the standard method of stochastic calculus. It defines local martingales and semimartingales, and it extends the stochastic integral from bounded integrands to locally bounded ones. The definition through a general property, with stability as the condition for good behaviour, follows the general theory of processes, and Mathlib follows it so that a single set of lemmas serves each local notion.

### Reference

<?reference?>

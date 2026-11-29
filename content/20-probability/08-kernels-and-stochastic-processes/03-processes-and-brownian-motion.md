---
title: Processes and Brownian motion
kind: theory
modules:
  - Mathlib.Probability.Kernel.IonescuTulcea.Traj
  - Mathlib.Probability.Process.FiniteDimensionalLaws
  - Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
  - Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
  - Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
  - Mathlib.Probability.BrownianMotion.Basic
  - Mathlib.Probability.Kernel.IonescuTulcea.Maps
  - Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
  - Mathlib.Probability.Process.Indistinguishable
  - Mathlib.Probability.Process.Kolmogorov
explains:
  E3: [ProbabilityTheory.Kernel.traj, ProbabilityTheory.Kernel.trajMeasure, ProbabilityTheory.HasIndepIncrements, ProbabilityTheory.IsGaussianProcess, ProbabilityTheory.IsPreBrownianReal, ProbabilityTheory.IsBrownianReal, ProbabilityTheory.IsPreBrownianReal.indepFun_shift]
  E2: [ProbabilityTheory.Kernel.partialTraj, ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.condDistrib_trajMeasure, ProbabilityTheory.Kernel.partialTraj_comp_partialTraj, ProbabilityTheory.Kernel.lmarginalPartialTraj_self, ProbabilityTheory.Kernel.traj_comp_partialTraj, ProbabilityTheory.Kernel.map_traj_succ_self, ProbabilityTheory.Kernel.condExp_traj, ProbabilityTheory.isProjectiveLimit_map, ProbabilityTheory.BrownianReal.projectiveFamily, ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily, ProbabilityTheory.IsPreBrownianReal.isGaussianProcess, ProbabilityTheory.IsPreBrownianReal.hasIndepIncrements, ProbabilityTheory.IsPreBrownianReal.hasLaw_sub, ProbabilityTheory.IsPreBrownianReal.covariance_eval, ProbabilityTheory.IsPreBrownianReal.smul, ProbabilityTheory.HasIndepIncrements.isPreBrownianReal_of_hasLaw, ProbabilityTheory.IsGaussianProcess.isPreBrownianReal_of_covariance, ProbabilityTheory.IsBrownianReal.cont, ProbabilityTheory.IsBrownianReal.shift, ProbabilityTheory.IsBrownianReal.tendsto_nhds_zero]
  E1: auto
lower:
  ProbabilityTheory.BrownianReal.projectiveFamily: "the family of finite-dimensional laws in the definition of IsPreBrownianReal, an input of the construction and not a separate object of study"
  ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily: "the consistency condition on BrownianReal.projectiveFamily that the Kolmogorov extension needs, a technical step"
  ProbabilityTheory.HasIndepIncrements.isPreBrownianReal_of_hasLaw: "a second criterion for IsPreBrownianReal, a short consequence of isPreBrownianReal_of_covariance"
  ProbabilityTheory.IsGaussianProcess.isPreBrownianReal_of_covariance: "the covariance criterion for IsPreBrownianReal, a tool for the proofs of IsPreBrownianReal.shift and IsPreBrownianReal.indepFun_shift"
  ProbabilityTheory.Kernel.partialTraj_comp_partialTraj: "The composition law of the partial trajectories, a step of the Ionescu-Tulcea construction."
  ProbabilityTheory.Kernel.lmarginalPartialTraj_self: "The integral form of the composition law, a technical step of the construction."
  ProbabilityTheory.Kernel.traj_comp_partialTraj: "The consistency of the Ionescu-Tulcea kernels, a short consequence of the construction."
  ProbabilityTheory.Kernel.map_traj_succ_self: "The law of the next coordinate, a direct consequence of the construction."
  ProbabilityTheory.Kernel.condDistrib_trajMeasure: "The conditional law of the next coordinate, the probabilistic form of the definition of a trajectory measure."
  ProbabilityTheory.Kernel.condExp_traj: "The Markov property of the trajectory in the form of a conditional expectation, a short consequence of the consistency."
families: []
requires: [V03, V13, V15, V20.C01, V20.C02, V20.C03, V20.C04, V20.C05, V20.C06, V20.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Processes and Brownian motion

### Overview

A stochastic process is a family $(X_t)_{t \in T}$ of random variables on one probability space. Its law is a measure on the path space $\prod_t E_t$, and it is fixed by the finite-dimensional laws, the laws of the vectors $(X_{t_1}, \ldots, X_{t_n})$. This section constructs processes in discrete time from kernels with the Ionescu-Tulcea theorem, and gives the definitions of Gaussian processes, processes with independent increments and Brownian motion as Mathlib has them. It proves the weak Markov property of Brownian motion: after a time $t_0$, the increments form a new pre-Brownian motion that is independent of the past.

### Definitions

**Definition (Trajectory measure).** Let $(E_n)_{n \in \mathbb{N}}$ be measurable spaces, let $\mu_0$ be a probability measure on $E_0$, and for each $n$ let $\kappa_n$ be a Markov kernel from $E_0 \times \cdots \times E_n$ to $E_{n+1}$. A *trajectory measure* is a probability measure $P$ on $\prod_n E_n$ under which the coordinate $X_0$ has the law $\mu_0$, and the conditional law of $X_{n+1}$ given $(X_0, \ldots, X_n)$ is $\kappa_n$.

::: mathlib
`ProbabilityTheory.Kernel.traj` · `Mathlib.Probability.Kernel.IonescuTulcea.Traj`

`traj κ a` is the Ionescu-Tulcea kernel: from a path up to time `a`, it gives the law of the whole path. `partialTraj κ a b` is the kernel from the path up to time `a` to the path up to time `b`, a finite composition-product of the `κ n`. `traj_map_frestrictLe` says that the restriction of `traj κ a` to the times up to `b` is `partialTraj κ a b`.

<?decl ProbabilityTheory.Kernel.traj?>
:::

::: mathlib
`ProbabilityTheory.Kernel.trajMeasure` · `Mathlib.Probability.Kernel.IonescuTulcea.Traj`

`trajMeasure μ₀ κ` is the trajectory measure with the initial law `μ₀`. `condDistrib_trajMeasure` says that the conditional distribution of the coordinate `a + 1` given the path up to time `a` is `κ a`, a.e.

<?decl ProbabilityTheory.Kernel.trajMeasure?>
:::

**Definition (Independent increments).** A process $(X_t)_{t \in T}$ on an ordered set $T$ has *independent increments* if $X_{t_2} - X_{t_1}, \ldots, X_{t_n} - X_{t_{n-1}}$ are independent for all $t_1 \le \cdots \le t_n$.

::: mathlib
`ProbabilityTheory.HasIndepIncrements` · `Mathlib.Probability.Process.HasIndepIncrements.Basic`

`HasIndepIncrements X P` states the definition with `iIndepFun` of Chapter 2, for a family indexed by `Fin n`.

<?decl ProbabilityTheory.HasIndepIncrements?>
:::

**Definition (Gaussian process).** A real process is *Gaussian* if each finite-dimensional law is Gaussian, in the sense of Chapter 4.

::: mathlib
`ProbabilityTheory.IsGaussianProcess` · `Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def`

`IsGaussianProcess X P` asks that each restriction of the process to a finite set of times has a Gaussian law, with `HasGaussianLaw` of Chapter 4. The values can be in a topological vector space.

<?decl ProbabilityTheory.IsGaussianProcess?>
:::

**Definition (Brownian motion).** A real process $(B_t)_{t \ge 0}$ is a *pre-Brownian motion* if it is a centred Gaussian process with $\operatorname{Cov}(B_s, B_t) = \min(s, t)$. It is a *Brownian motion* if also its paths $t \mapsto B_t(\omega)$ are continuous for a.e. $\omega$.

::: mathlib
`ProbabilityTheory.IsPreBrownianReal` · `Mathlib.Probability.BrownianMotion.Basic`

`IsPreBrownianReal B P`, for `B : ℝ≥0 → Ω → ℝ`, says that the finite-dimensional laws of `B` are the measures `BrownianReal.projectiveFamily I`. Each of them is the centred Gaussian law on `I → ℝ` with the covariance matrix $\min(s, t)$, and they form a projective family (`BrownianReal.isProjectiveMeasureFamily_projectiveFamily`). The consequences are `IsPreBrownianReal.isGaussianProcess`, `IsPreBrownianReal.hasIndepIncrements`, `IsPreBrownianReal.hasLaw_sub` ($B_s - B_t \sim \mathcal{N}(0, |s - t|)$) and `IsPreBrownianReal.covariance_eval`. The converse `HasIndepIncrements.isPreBrownianReal_of_hasLaw` starts from independent increments and the laws $B_t \sim \mathcal{N}(0, t)$.

<?decl ProbabilityTheory.IsPreBrownianReal?>
:::

::: mathlib
`ProbabilityTheory.IsBrownianReal` · `Mathlib.Probability.BrownianMotion.Basic`

`IsBrownianReal B P` adds the a.s. continuity of the paths, which `IsBrownianReal.cont` extracts. `IsBrownianReal.shift` says that $t \mapsto B_{t_0 + t} - B_{t_0}$ is a Brownian motion. `IsBrownianReal.tendsto_nhds_zero` says that a.s. $B_t \to 0$ as $t \to 0$.

<?decl ProbabilityTheory.IsBrownianReal?>
:::

**Definition (Brownian finite-dimensional laws).** For a finite set $I \subset [0, \infty)$, let $\mu_I$ be the centred Gaussian measure on $\mathbb{R}^I$ with the covariance matrix $(\min(s, t))_{s, t \in I}$. This matrix is positive semidefinite, because $\min(s, t) = \int_0^\infty \mathbf{1}_{[0, s]}(x) \mathbf{1}_{[0, t]}(x) \, dx$ gives $\sum_{s, t} a_s a_t \min(s, t) = \int_0^\infty (\sum_s a_s \mathbf{1}_{[0, s]}(x))^2 \, dx \ge 0$. So $\mu_I$ exists. A pre-Brownian motion is a process whose vector $(B_t)_{t \in I}$ has the law $\mu_I$ for each $I$, and the Kolmogorov extension theorem builds a measure on $\mathbb{R}^{[0, \infty)}$ from the family $(\mu_I)_I$.

### Theorems and proofs

**Theorem (Ionescu-Tulcea).** Under the hypotheses of the first definition, there is a unique trajectory measure.

*Proof sketch.* The finite composition-products $\mu_0 \otimes \kappa_0 \otimes \cdots \otimes \kappa_{n-1}$ of Section 1 are probability measures $P_n$ on $E_0 \times \cdots \times E_n$, and they are consistent: $P_{n+1}$ restricts to $P_n$. They define an additive set function $P$ on the algebra of cylinder sets. By the Carathéodory extension theorem of Volume 18, it is enough to prove that $P(C_k) \to 0$ for each decreasing sequence of cylinders with $\bigcap_k C_k = \varnothing$. If $P(C_k) \ge \varepsilon > 0$ for all $k$, the integrals $x_0 \mapsto \operatorname{traj}(x_0)(C_k)$ give a point $x_0$ with $\inf_k \kappa$-probability $\ge \varepsilon$, and an induction gives a path $(x_0, x_1, \ldots)$ in each $C_k$, which is a contradiction. No topology on the $E_n$ is necessary. $\square$

Write $\xi_a^b$ for the kernel from the paths up to time $a$ to the paths up to time $b$ that applies $\kappa_a, \ldots, \kappa_{b-1}$ in turn and keeps the past, and $T_a$ for the Ionescu-Tulcea kernel from the paths up to time $a$ to the whole paths. By construction, the restriction of $T_a(x)$ to the times up to $b$ is $\xi_a^b(x)$.

**Proposition.** Let $a \le b \le c$. Then $\xi_b^c \circ \xi_a^b = \xi_a^c$. In integral form, let $I_a^b f(x)$ be the integral of a measurable $f \ge 0$ on paths over the coordinates in $(a, b]$ against $\xi_a^b(x_0, \ldots, x_a)$, with the other coordinates of $x$ fixed. Then $I_a^b(I_b^c f) = I_a^c f$.

*Proof.* By induction on $c$: for $c = b$, $\xi_b^b$ is the identity, and $\xi_a^{c+1}$ is one more step after $\xi_a^c$, so associativity of the composition (Section 1) gives the step. The integral form follows with the integral formula for compositions of Section 1. $\square$

**Proposition.** Let the $\kappa_n$ be Markov kernels and let $a \le b$. Then $T_b \circ \xi_a^b = T_a$, and the law of the coordinate $a + 1$ under $T_a(x)$ is $\kappa_a(x)$. For the trajectory measure $P$ and a standard Borel $E_{a+1}$, the conditional distribution of $X_{a+1}$ given $(X_0, \ldots, X_a)$ is $\kappa_a$, a.e.

*Proof.* For $c \ge b$, the restriction of $T_b \circ \xi_a^b$ to the times up to $c$ is $\xi_b^c \circ \xi_a^b = \xi_a^c$, by the proposition above, and this is also the restriction of $T_a$. The cylinder sets form a $\pi$-system that generates the product $\sigma$-algebra, so $T_b \circ \xi_a^b = T_a$. The restriction of $T_a(x)$ to the times up to $a + 1$ is $\xi_a^{a+1}(x)$, which keeps $x$ and adds a coordinate with the law $\kappa_a(x)$. So under $P$ the law of $((X_0, \ldots, X_a), X_{a+1})$ is $\mathcal{L}(X_0, \ldots, X_a) \otimes \kappa_a$, and the uniqueness of the conditional distribution (Section 2) gives the last claim. $\square$

**Proposition (Markov property).** Let the $\kappa_n$ be Markov kernels, let $a \le b$, let $x$ be a path up to time $a$, and let $f$ be integrable for $T_a(x)$. Let $\mathcal{F}_b$ be the $\sigma$-algebra of the coordinates up to time $b$. Then $E[f \mid \mathcal{F}_b](y) = \int f\, dT_b(y_0, \ldots, y_b)$ for $T_a(x)$-a.e. $y$.

*Proof.* The right side $g(y)$ depends on $y_0, \ldots, y_b$ only, so it is $\mathcal{F}_b$-measurable. Let $A = \{y : (y_0, \ldots, y_b) \in A'\} \in \mathcal{F}_b$. The paths of $T_b(z)$ start with $z$, so $T_b \circ \xi_a^b = T_a$ gives $\int_A f\, dT_a(x) = \int \mathbf{1}_{A'}(z) \int f\, dT_b(z)\, \xi_a^b(x)(dz) = \int_A g\, dT_a(x)$. $\square$

**Theorem (Finite-dimensional laws fix the law).** Two processes with the same finite-dimensional laws have the same law on $\prod_t E_t$.

*Proof.* The cylinder sets form a $\pi$-system that generates the product $\sigma$-algebra, and the two laws agree on it. $\square$

In Mathlib, `isProjectiveLimit_map` says that the law of a process is the projective limit of its finite-dimensional laws.

**Theorem (Scaling).** If $B$ is a pre-Brownian motion and $c > 0$, then $t \mapsto c^{-1/2} B_{ct}$ is a pre-Brownian motion.

*Proof.* The process is centred Gaussian, as a linear image of $B$, and $\operatorname{Cov}(c^{-1/2}B_{cs}, c^{-1/2}B_{ct}) = c^{-1}\min(cs, ct) = \min(s, t)$. $\square$

In Mathlib this is `IsPreBrownianReal.smul`.

**Proposition (Consistency of the Brownian laws).** For finite sets $J \subseteq I \subset [0, \infty)$, the image of $\mu_I$ under the restriction map $\mathbb{R}^I \to \mathbb{R}^J$ is $\mu_J$.

*Proof.* The restriction map is linear, so the image of $\mu_I$ is a centred Gaussian measure. Its covariance matrix is the block of $(\min(s, t))_{s, t \in I}$ on $J \times J$, and this is the covariance matrix of $\mu_J$. A Gaussian measure is fixed by its mean and its covariance (`IsGaussian.ext`, Chapter 4, Section 3), so the image is $\mu_J$. $\square$

**Proposition (Covariance criterion).** Let $(X_t)_{t \ge 0}$ be a real Gaussian process with $E[X_t] = 0$ for each $t$ and $\operatorname{Cov}(X_s, X_t) = s$ for $s \le t$. Then $X$ is a pre-Brownian motion.

*Proof.* Let $I$ be a finite set of times. The vector $(X_t)_{t \in I}$ is Gaussian and centred, and its covariance matrix is $(\min(s, t))_{s, t \in I}$. So its law and $\mu_I$ are Gaussian measures with the same mean and the same covariance, and they are equal by `IsGaussian.ext`. $\square$

**Proposition (Increment criterion).** Let $(X_t)_{t \ge 0}$ be a real process with independent increments, such that $X_t$ has the law $\mathcal{N}(0, t)$ for each $t$. Then $X$ is a pre-Brownian motion.

*Proof.* The law $\mathcal{N}(0, 0)$ is the Dirac mass at $0$, so $X_0 = 0$ a.s. Each vector $(X_{t_1}, \ldots, X_{t_n})$ with $t_1 \le \cdots \le t_n$ is a linear image of the independent Gaussian variables $X_{t_1}, X_{t_2} - X_{t_1}, \ldots, X_{t_n} - X_{t_{n-1}}$, so $X$ is a Gaussian process. For $s \le t$, the increment $X_t - X_s$ is independent of $X_s = X_s - X_0$, so $\operatorname{Cov}(X_s, X_t) = \operatorname{Cov}(X_s, X_t - X_s) + \operatorname{Var}(X_s) = 0 + s$. The covariance criterion gives the result. $\square$

**Theorem (Weak Markov property).** Let $B$ be a pre-Brownian motion and let $t_0 \ge 0$. Let $W_t = B_{t_0 + t} - B_{t_0}$ for $t \ge 0$. Then $W$ is a pre-Brownian motion, and the process $W = (W_t)_{t \ge 0}$ is independent of the process $(B_s)_{s \le t_0}$.

::: mathlib
`ProbabilityTheory.IsPreBrownianReal.indepFun_shift` · `Mathlib.Probability.BrownianMotion.Basic`

Mathlib states the independence with `IndepFun` for two random variables with values in path spaces: `fun ω t ↦ B (t₀ + t) ω - B t₀ ω` and `fun ω (t : Set.Iic t₀) ↦ B t ω`. The other half of the theorem, that $W$ is a pre-Brownian motion, is `IsPreBrownianReal.shift`.

<?decl ProbabilityTheory.IsPreBrownianReal.indepFun_shift?>
:::

*Proof.* The proof has four steps. The idea is that for Gaussian families, zero covariance gives independence.

Step 1: $W$ is a pre-Brownian motion. Each vector $(W_{t_1}, \ldots, W_{t_n})$ is a linear image of the Gaussian vector $(B_{t_0}, B_{t_0 + t_1}, \ldots, B_{t_0 + t_n})$, so $W$ is a Gaussian process. Also $E[W_t] = 0$. For $s \le t$, the bilinearity of the covariance gives $\operatorname{Cov}(W_s, W_t) = \min(t_0 + s, t_0 + t) - \min(t_0 + s, t_0) - \min(t_0, t_0 + t) + \min(t_0, t_0) = (t_0 + s) - t_0 - t_0 + t_0 = s$. The covariance criterion gives that $W$ is a pre-Brownian motion.

Step 2: the joint process is Gaussian. Let $Z$ be the process indexed by the disjoint union of $[0, \infty)$ and $[0, t_0]$, equal to $W_t$ on the first part and to $B_s$ on the second part. Each finite vector of values of $Z$ is a linear image of a finite vector of values of $B$. So $Z$ is a Gaussian process.

Step 3: the covariances between the two parts are $0$. For $t \ge 0$ and $s \le t_0$, $\operatorname{Cov}(W_t, B_s) = \min(t_0 + t, s) - \min(t_0, s) = s - s = 0$.

Step 4: independence. Independence of the two processes is independence of the $\sigma$-algebras that they generate. Each $\sigma$-algebra is generated by the $\pi$-system of the finite-dimensional cylinder sets, so by the $\pi$-system criterion of Chapter 2, Section 1, it is enough to show that $(W_{t_1}, \ldots, W_{t_m})$ and $(B_{s_1}, \ldots, B_{s_n})$ are independent for all finite sets of times. The joint vector is Gaussian by Step 2, and by Step 3 its covariance matrix is block diagonal. By the theorem of Chapter 4, Section 3 on uncorrelated Gaussian vectors (`HasGaussianLaw.indepFun_of_covariance_eq_zero` and its vector form), the two vectors are independent. $\square$

### Examples

**Example (A Markov chain).** For a Markov kernel $\kappa$ on $E$, let $\kappa_n(x_0, \ldots, x_n) = \kappa(x_n)$. Then `trajMeasure μ₀ κ` is the law of the Markov chain with transition kernel $\kappa$ and initial law $\mu_0$. With the two-state kernel of Section 1, it is the law of the machine of that example over all days.

**Example (Brownian motion as a limit of walks).** Let $S_n$ be the simple random walk and let $W^{(n)}_t = S_{\lfloor nt \rfloor} / \sqrt{n}$. For fixed $s < t$, the central limit theorem of Chapter 5 gives $W^{(n)}_t - W^{(n)}_s \to \mathcal{N}(0, t - s)$ in distribution, and the increments over disjoint intervals are independent. So the finite-dimensional laws of $W^{(n)}$ converge to those of a pre-Brownian motion.

**Example (The weak Markov property at $t_0 = 1$).** Let $B$ be a pre-Brownian motion. By the weak Markov property, $B_3 - B_1$ is independent of the vector $(B_{1/2}, B_1)$, and it has the law $\mathcal{N}(0, 2)$. So $E[B_1 B_3] = E[B_1 (B_3 - B_1)] + E[B_1^2] = E[B_1] E[B_3 - B_1] + 1 = 1$, which agrees with $\min(1, 3) = 1$. Also $P(B_3 - B_1 > 0, B_{1/2} > 0) = P(B_3 - B_1 > 0) P(B_{1/2} > 0) = 1/4$, by the symmetry of the centred Gaussian laws.

**Counterexample (The increment is needed).** The value $B_{t_0 + t}$ itself is not independent of the past. For $t_0 = 1$ and $t = 1$, $\operatorname{Cov}(B_2, B_1) = \min(2, 1) = 1 \ne 0$. Only the increment $B_{t_0 + t} - B_{t_0}$ forgets the past.

**Counterexample (Finite-dimensional laws do not fix the paths).** Let $B$ be a Brownian motion and let $U$ be uniform on $[0, 1]$ and independent of $B$. Let $\tilde{B}_t = B_t + \mathbf{1}_{\{t = U\}}$. For each fixed $t$, $\tilde{B}_t = B_t$ a.s., so $\tilde{B}$ has the finite-dimensional laws of $B$, and it is a pre-Brownian motion. But no path of $\tilde{B}$ is continuous. Continuity is a property of a version of the process, and not of its law on the product $\sigma$-algebra.

### The library around it

- `ProbabilityTheory.BrownianReal.projectiveFamily`: for `I : Finset ℝ≥0`, Mathlib defines `projectiveFamily I` as the image of `multivariateGaussian 0 (covMatrix I)` under the identification of `EuclideanSpace ℝ I` with `I → ℝ`, where `BrownianReal.covMatrix I` is the matrix $\min(s, t)$.
- `ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily`: Mathlib states that `projectiveFamily` is an `IsProjectiveMeasureFamily`, so the image of `projectiveFamily I` under `Finset.restrict₂` is `projectiveFamily J` for `J ⊆ I`.
- `ProbabilityTheory.IsGaussianProcess.isPreBrownianReal_of_covariance`: Mathlib states that a Gaussian process `X` with `P[X t] = 0` for all `t` and `cov[X s, X t; P] = s` for `s ≤ t` satisfies `IsPreBrownianReal X P`.
- `ProbabilityTheory.HasIndepIncrements.isPreBrownianReal_of_hasLaw`: Mathlib states that a process with `HasIndepIncrements X P` and `HasLaw (X t) (gaussianReal 0 t) P` for all `t` satisfies `IsPreBrownianReal X P`.

The Ionescu-Tulcea construction is in `Mathlib/Probability/Kernel/IonescuTulcea/`. The Kolmogorov continuity condition is in `Mathlib/Probability/Process/Kolmogorov.lean`, as the predicate `IsKolmogorovProcess` on the moments $E[d(X_s, X_t)^p] \le M\, d(s, t)^q$. The index of this edition has no declaration for the Kolmogorov extension theorem on an uncountable product of Polish spaces, nor for the existence of a Brownian motion.

The first step of the construction is in `Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj`. For kernels $\kappa_n$ from the paths up to time $n$ to the state at time $n + 1$, the kernel `ProbabilityTheory.Kernel.partialTraj` $\kappa$ $a$ $b$ goes from the paths up to time $a$ to the paths up to time $b$. It applies $\kappa_a, \dots, \kappa_{b - 1}$ in turn and keeps the past, and for $b \le a$ it only restricts the path. `ProbabilityTheory.Kernel.partialTraj_succ_eq_comp` gives one step. The function `ProbabilityTheory.Kernel.lmarginalPartialTraj` is the integral $I_a^b$ above. The propositions after the theorem of Ionescu-Tulcea are the following declarations.

- `ProbabilityTheory.Kernel.partialTraj_comp_partialTraj`: `partialTraj κ b c ∘ₖ partialTraj κ a b = partialTraj κ a c` for `a ≤ b ≤ c`.
- `ProbabilityTheory.Kernel.lmarginalPartialTraj_self`: the integral form $I_a^b(I_b^c f) = I_a^c f$.
- `ProbabilityTheory.Kernel.traj_comp_partialTraj`: `traj κ b ∘ₖ partialTraj κ a b = traj κ a`.
- `ProbabilityTheory.Kernel.map_traj_succ_self`: the image of `traj κ a` under the coordinate `a + 1` is `κ a`.
- `ProbabilityTheory.Kernel.condDistrib_trajMeasure`: the conditional distribution of the coordinate `a + 1` under `trajMeasure μ₀ κ` is `κ a`.
- `ProbabilityTheory.Kernel.condExp_traj`: the Markov property, with the filtration `Filtration.piLE`. The module `Mathlib.Probability.Kernel.IonescuTulcea.Maps` provides the measurable bijections that glue path pieces, such as `MeasurableEquiv.IicProdIoc`, which identifies a path up to $a$ and a path on $(a, b]$ with a path up to $b$, and `MeasurableEquiv.IicProdIoi`.

The module `Mathlib.Probability.Process.Indistinguishable` defines `ProbabilityTheory.Indistinguishable` $P$ $X$ $Y$, with the notation `X ≡ᵐ[P] Y`. It says that almost surely $X_t = Y_t$ for all $t$ at once. This is stronger than a modification, where for each $t$ the equality holds almost surely, with a null set that depends on $t$. The two notions agree for a countable index set, and for continuous processes on $\mathbb{R}$. The predicate is an equivalence relation, by `ProbabilityTheory.Indistinguishable.refl` and `ProbabilityTheory.Indistinguishable.trans`, and it is compatible with sums, products, scalars and composition, for example `ProbabilityTheory.Indistinguishable.add` and `ProbabilityTheory.Indistinguishable.fun_comp`. The lemma `ProbabilityTheory.Indistinguishable.ae_eq_eval` gives the modification at each $t$.

The module `Mathlib.Probability.Process.Kolmogorov` defines the condition of the Kolmogorov continuity theorem. The structure `ProbabilityTheory.IsKolmogorovProcess` $X$ $P$ $p$ $q$ $M$ asks that each pair $(X_s, X_t)$ is measurable, that $p, q > 0$, and that $E[d(X_s, X_t)^p] \le M \, d(s, t)^q$. The predicate `ProbabilityTheory.IsAEKolmogorovProcess` says that $X$ is a modification of such a process, and `ProbabilityTheory.IsAEKolmogorovProcess.mk` chooses this process. The theorem `ProbabilityTheory.IsKolmogorovProcess.edist_eq_zero` says that the distance between $X_s$ and $X_t$ is $0$ almost surely when $d(s, t) = 0$. The pre-Brownian motion satisfies the condition, since $E[|B_t - B_s|^{2n}] = c_n |t - s|^n$.

### Exercises

1. (A) Prove that a pre-Brownian motion has $B_0 = 0$ a.s. and $E[(B_t - B_s)^2] = |t - s|$.
2. (A) Prove that $-B$ and $B_{t_0 + t} - B_{t_0}$ are pre-Brownian motions.
3. (B) Prove that a Brownian motion $B$ is a martingale for its natural filtration, and that $B_t^2 - t$ is a martingale too.
4. (B) Prove that a centred Gaussian process with independent increments and $\operatorname{Var}(B_t) = t$ has the covariance $\min(s, t)$.
5. (B) Prove that $t B_{1/t}$, with the value $0$ at $t = 0$, is a pre-Brownian motion.
6. (C) Prove that the paths of a Brownian motion are a.s. not of bounded variation on $[0, 1]$. Use $\sum_k (B_{k/n} - B_{(k-1)/n})^2 \to 1$ in $L^2$.
7. (B) Let $B$ be a pre-Brownian motion and let $0 < s < t$. Use the weak Markov property at $t_0 = s$ to prove that $E[B_s^2 B_t^2] = 2s^2 + st$.

### Notes and history

Ionescu Tulcea proved his theorem in 1949. Kolmogorov proved the extension theorem in his *Grundbegriffe* of 1933. Wiener constructed Brownian motion as a measure on continuous paths in 1923. Bachelier used it in 1900 in his thesis on the prices of shares, and Einstein in 1905 for the motion of particles in a fluid.

### Reference

<?reference?>

---
title: Data processing inequalities for risks
kind: theory
modules:
  - Mathlib.Probability.Decision.Risk.Basic
  - Mathlib.Probability.Decision.Risk.RiskIncrease
explains:
  E3: [ProbabilityTheory.bayesRisk_le_bayesRisk_comp]
  E2: [ProbabilityTheory.bayesRisk_le_iInf, ProbabilityTheory.bayesRisk_of_subsingleton, ProbabilityTheory.iSup_bayesRisk_le_minimaxRisk, ProbabilityTheory.minimaxRisk_le_minimaxRisk_comp, ProbabilityTheory.minimaxRisk_le_minimaxRisk_map, ProbabilityTheory.minimaxRisk_compProd_le_minimaxRisk, ProbabilityTheory.riskIncrease_map_le]
  E1: auto
lower:
  ProbabilityTheory.bayesRisk_le_iInf: "the upper bound of the Bayes risk by the constant estimates, a first step towards bayesRisk_const and bayesRisk_of_subsingleton"
  ProbabilityTheory.bayesRisk_of_subsingleton: "the computation of the Bayes risk when the data space has at most one point, the base case of the data processing inequality bayesRisk_le_bayesRisk_comp"
  ProbabilityTheory.iSup_bayesRisk_le_minimaxRisk: "the supremum over the priors of bayesRisk_le_minimaxRisk, the easy half of the minimax theorem"
  ProbabilityTheory.minimaxRisk_le_minimaxRisk_comp: "the form of the data processing inequality bayesRisk_le_bayesRisk_comp for the minimax risk, with the same proof"
  ProbabilityTheory.minimaxRisk_le_minimaxRisk_map: "the special case of minimaxRisk_le_minimaxRisk_comp for a deterministic kernel"
  ProbabilityTheory.minimaxRisk_compProd_le_minimaxRisk: "a consequence of minimaxRisk_le_minimaxRisk_comp for the projection on the first coordinate"
  ProbabilityTheory.riskIncrease_map_le: "the special case of riskIncrease_comp_le for a deterministic kernel"
families: []
requires: [V18, V20.C01, V20.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Data processing inequalities for risks

### Overview

Section 1 defines the average risk, the Bayes risk and the minimax risk of an estimation problem. This section compares two problems with the same parameter space and the same loss, but with different data. The main result is the data processing inequality: if the data of the second problem is a random transformation of the data of the first problem, then the second problem has a Bayes risk at least as large. Information that is lost cannot be recovered by an estimator.

The same argument gives the inequality for the minimax risk and for the risk increase. Two special cases follow at once: a measurable map of the data, and the projection that forgets a part of the data. At the other end, data that carries no information gives the largest Bayes risk, the best risk of a constant estimate. The section proves this bound and computes the Bayes risk when the data space has only one point. It also proves the easy half of the minimax theorem: each Bayes risk is at most the minimax risk.

All risks take values in $[0, \infty]$. So no integrability hypothesis appears, and the proofs only compare infima.

### Definitions

The setting is the one of Section 1. The parameter space is $\Theta$, the data space is $\mathcal{X}$, the space of estimates is $\mathcal{Y}$, and the loss is $\ell : \Theta \to \mathcal{Y} \to [0, \infty]$. The data is given by a kernel $P$ from $\Theta$ to $\mathcal{X}$. An estimator is a Markov kernel $\kappa$ from $\mathcal{X}$ to $\mathcal{Y}$. The risk of $\kappa$ at $\theta$ is $R_P(\theta, \kappa) = \int \ell(\theta, y) \, d(\kappa \circ P)(\theta)(y)$. For a measure $\pi$ on $\Theta$, the Bayes risk is
$$\mathrm{bayesRisk}(\ell, P, \pi) = \inf_\kappa \int R_P(\theta, \kappa) \, d\pi(\theta),$$
and the minimax risk is $\mathrm{minimaxRisk}(\ell, P) = \inf_\kappa \sup_\theta R_P(\theta, \kappa)$. Both infima are over all Markov kernels $\kappa$ from $\mathcal{X}$ to $\mathcal{Y}$.

The risk depends on $P$ and $\kappa$ only through the composition $\kappa \circ P$. This simple remark is the key of all proofs in this section.

**Definition (Garbling).** Let $P$ be a kernel from $\Theta$ to $\mathcal{X}$ and let $\eta$ be a Markov kernel from $\mathcal{X}$ to $\mathcal{X}'$. The kernel $\eta \circ P$ from $\Theta$ to $\mathcal{X}'$ is a *garbling* of $P$. It models the following experiment: draw the data $x$ from $P(\theta)$, then forget $x$ and keep only a random $x'$ drawn from $\eta(x)$.

A measurable map $f : \mathcal{X} \to \mathcal{X}'$ gives the deterministic Markov kernel $\delta_f$, with $\delta_f(x) = \delta_{f(x)}$, and $\delta_f \circ P$ is the image kernel $P \circ f^{-1}$, written `P.map f` in Mathlib. So a statistic $f$ of the data is a garbling. Another example is the projection: for a kernel $\eta$ from $\Theta \times \mathcal{X}$ to $\mathcal{X}'$, the kernel $P \otimes \eta$ gives the data $(x, x')$, and the projection on the first coordinate turns it back into $P$.

**Definition (Uninformative data).** The kernel $P$ carries no information when $P(\theta)$ does not depend on $\theta$, that is, $P$ is the constant kernel of a probability measure $\mu$ on $\mathcal{X}$. Mathlib writes it `Kernel.const Θ μ`. The extreme case is the kernel `Kernel.discard Θ` to a space with one point.

### Theorems and proofs

**Theorem (Data processing inequality for the Bayes risk).** Let $P$ be a kernel from $\Theta$ to $\mathcal{X}$, let $\pi$ be a measure on $\Theta$, and let $\eta$ be a Markov kernel from $\mathcal{X}$ to $\mathcal{X}'$. Then
$$\mathrm{bayesRisk}(\ell, P, \pi) \le \mathrm{bayesRisk}(\ell, \eta \circ P, \pi).$$

::: mathlib
`ProbabilityTheory.bayesRisk_le_bayesRisk_comp` · `Mathlib.Probability.Decision.Risk.Basic`

Mathlib states `bayesRisk ℓ P π ≤ bayesRisk ℓ (η ∘ₖ P) π` with the only hypothesis `[IsMarkovKernel η]`. The loss need not be measurable, the kernel $P$ can be any kernel, and the measure $\pi$ can be infinite, because the proof only compares two infima in $[0, \infty]$.

<?decl ProbabilityTheory.bayesRisk_le_bayesRisk_comp?>
:::

*Proof.* Let $\kappa$ be a Markov kernel from $\mathcal{X}'$ to $\mathcal{Y}$, an estimator for the data $\eta \circ P$. Put $\kappa' = \kappa \circ \eta$. This is a kernel from $\mathcal{X}$ to $\mathcal{Y}$, and it is a Markov kernel by the theorem on the composition of Markov kernels of Chapter 8, Section 1. By the associativity of the composition (Chapter 8, Section 1),
$$\kappa' \circ P = (\kappa \circ \eta) \circ P = \kappa \circ (\eta \circ P).$$
So for each $\theta$ the two estimates have the same law, and $R_P(\theta, \kappa') = R_{\eta \circ P}(\theta, \kappa)$. Integrate over $\theta$ with respect to $\pi$. The average risk of $\kappa'$ for the data $P$ is equal to the average risk of $\kappa$ for the data $\eta \circ P$. The Bayes risk for $P$ is an infimum over all Markov kernels, and $\kappa'$ is one of them, so
$$\mathrm{bayesRisk}(\ell, P, \pi) \le \int R_P(\theta, \kappa') \, d\pi(\theta) = \int R_{\eta \circ P}(\theta, \kappa) \, d\pi(\theta).$$
This holds for each Markov kernel $\kappa$ from $\mathcal{X}'$ to $\mathcal{Y}$. Take the infimum over $\kappa$. The right side becomes $\mathrm{bayesRisk}(\ell, \eta \circ P, \pi)$. $\square$

The hypothesis that $\eta$ is a Markov kernel is necessary. The proof uses it to make $\kappa \circ \eta$ an estimator. The counterexample of the part Examples shows that the inequality fails for the zero kernel.

**Proposition (Minimax form).** For a Markov kernel $\eta$ from $\mathcal{X}$ to $\mathcal{X}'$, $\mathrm{minimaxRisk}(\ell, P) \le \mathrm{minimaxRisk}(\ell, \eta \circ P)$.

*Proof.* As in the theorem, each estimator $\kappa$ for $\eta \circ P$ gives the estimator $\kappa \circ \eta$ for $P$ with the same risk at each $\theta$. So the two estimators have the same worst risk $\sup_\theta$. Take the infimum over $\kappa$. $\square$

**Corollary (Deterministic maps).** For a measurable map $f : \mathcal{X} \to \mathcal{X}'$, $\mathrm{minimaxRisk}(\ell, P) \le \mathrm{minimaxRisk}(\ell, P \circ f^{-1})$.

*Proof.* The image kernel is $\delta_f \circ P$, and $\delta_f$ is a Markov kernel. Apply the minimax form. $\square$

**Corollary (More data).** Let $P$ be an s-finite kernel from $\Theta$ to $\mathcal{X}$ and let $\eta$ be a Markov kernel from $\Theta \times \mathcal{X}$ to $\mathcal{X}'$. Then $\mathrm{minimaxRisk}(\ell, P \otimes \eta) \le \mathrm{minimaxRisk}(\ell, P)$.

*Proof.* Let $p_1 : \mathcal{X} \times \mathcal{X}' \to \mathcal{X}$ be the first projection. Because $\eta$ is a Markov kernel, the first marginal of $(P \otimes \eta)(\theta)$ is $P(\theta)$, so $P = \delta_{p_1} \circ (P \otimes \eta)$. The minimax form for the garbling $\delta_{p_1}$ of $P \otimes \eta$ gives the result. $\square$

**Proposition (Risk increase).** For a measurable map $f : \mathcal{X} \to \mathcal{X}'$, $\mathrm{riskIncrease}(\ell, P \circ f^{-1}, \pi) \le \mathrm{riskIncrease}(\ell, P, \pi)$.

*Proof.* The image kernel is $\delta_f \circ P$ for the Markov kernel $\delta_f$. Section 1 states the inequality `riskIncrease_comp_le` for each Markov kernel $\eta$, and its proof is there. Apply it with $\eta = \delta_f$. $\square$

**Proposition (Constant estimates).** Let $\ell$ be measurable on $\Theta \times \mathcal{Y}$ and let $P$ be a Markov kernel. Then
$$\mathrm{bayesRisk}(\ell, P, \pi) \le \inf_{y \in \mathcal{Y}} \int \ell(\theta, y) \, d\pi(\theta).$$

*Proof.* Fix $y \in \mathcal{Y}$. The constant kernel $\kappa(x) = \delta_y$ is a Markov kernel. Because $P(\theta)$ is a probability measure, $(\kappa \circ P)(\theta) = \delta_y$, so $R_P(\theta, \kappa) = \ell(\theta, y)$. So the average risk of $\kappa$ is $\int \ell(\theta, y) \, d\pi(\theta)$, and the Bayes risk is at most this value. Take the infimum over $y$. $\square$

**Proposition (Data space with one point).** Let $\mathcal{X}$ have at most one point, let $\mathcal{Y}$ be nonempty, let $P$ be a Markov kernel, let $\pi$ be s-finite, and let $\ell$ be measurable. Then
$$\mathrm{bayesRisk}(\ell, P, \pi) = \inf_{y \in \mathcal{Y}} \int \ell(\theta, y) \, d\pi(\theta).$$

*Proof.* The inequality $\le$ is the previous proposition. For $\ge$, a Markov kernel $\kappa$ from $\mathcal{X}$ to $\mathcal{Y}$ is a probability measure $\nu$ on $\mathcal{Y}$ (if $\mathcal{X}$ is empty, then $\Theta$ is empty too, because $P$ is Markov, and both sides are $0$). Then $(\kappa \circ P)(\theta) = \nu$ for each $\theta$. By the theorem of Tonelli for the s-finite measure $\pi$ and the probability $\nu$,
$$\int \int \ell(\theta, y) \, d\nu(y) \, d\pi(\theta) = \int \Big( \int \ell(\theta, y) \, d\pi(\theta) \Big) d\nu(y) \ge \inf_y \int \ell(\theta, y) \, d\pi(\theta).$$
The last step uses $\nu(\mathcal{Y}) = 1$. Take the infimum over $\nu$. $\square$

**Proposition (Bayes risks and the minimax risk).** The supremum of $\mathrm{bayesRisk}(\ell, P, \pi)$ over all probability measures $\pi$ on $\Theta$ is at most $\mathrm{minimaxRisk}(\ell, P)$.

*Proof.* For a probability measure $\pi$ and an estimator $\kappa$, the average risk $\int R_P(\theta, \kappa) \, d\pi$ is at most $\sup_\theta R_P(\theta, \kappa)$. So the Bayes risk is at most the worst risk of each $\kappa$, and so at most the minimax risk. This is `bayesRisk_le_minimaxRisk` of Section 1. Take the supremum over $\pi$. $\square$

### Examples

**Example (A noisy channel).** Let $\Theta = \mathcal{X} = \mathcal{Y} = \{0, 1\}$, let $\ell(\theta, y) = 1$ if $y \ne \theta$ and $0$ otherwise, and let $\pi$ give mass $1/2$ to each point. The kernel $P(\theta) = \delta_\theta$ shows the parameter. Its Bayes risk is $0$: the estimator $\kappa(x) = \delta_x$ never errs. Let $\eta$ be the channel that keeps $x$ with probability $1 - p$ and flips it with probability $p$, for some $p \in [0, 1/2]$. Then $(\eta \circ P)(\theta)$ gives $\theta$ with probability $1 - p$. An estimator $\kappa$ is fixed by $q_0 = \kappa(0)(\{1\})$ and $q_1 = \kappa(1)(\{1\})$. Its risk at $\theta = 0$ is $(1 - p) q_0 + p q_1$, and its risk at $\theta = 1$ is $(1 - p)(1 - q_1) + p (1 - q_0)$. The average risk is
$$\tfrac{1}{2}\big(1 - (1 - 2p)(q_1 - q_0)\big).$$
Since $1 - 2p \ge 0$, the minimum is at $q_1 = 1$ and $q_0 = 0$, and it is $p$. So $\mathrm{bayesRisk}(\ell, \eta \circ P, \pi) = p \ge 0 = \mathrm{bayesRisk}(\ell, P, \pi)$, as the theorem says. For $p = 1/2$, the data $\eta \circ P$ carries no information, and the Bayes risk $1/2$ is the value $\inf_y \int \ell(\theta, y) \, d\pi(\theta) = 1/2$ of the constant estimates.

**Example (Squared loss without data).** Let $\Theta = \mathcal{Y} = \mathbb{R}$, let $\pi$ be a probability measure with mean $m$ and variance $\sigma^2$, and let $\ell(\theta, y) = (\theta - y)^2$. Let $P$ be a constant Markov kernel, so the data does not depend on $\theta$. By the computation of the Bayes risk of a constant kernel (`bayesRisk_const`, Section 1), the Bayes risk is $\inf_y \int (\theta - y)^2 \, d\pi(\theta)$. The integral is $\sigma^2 + (m - y)^2$, so the Bayes risk is $\sigma^2$, attained at $y = m$. Any data $P'$ gives a Bayes risk at most $\sigma^2$ by the proposition on constant estimates.

**Counterexample (The garbling must be Markov).** Take the kernel $P' = \eta \circ P$ of the noisy channel with $p = 1/4$, so $\mathrm{bayesRisk}(\ell, P', \pi) = 1/4$. Let $\eta'$ be the zero kernel. Then $\eta' \circ P' = 0$, so $\kappa \circ (\eta' \circ P') = 0$ for each estimator $\kappa$, and each risk is $0$. So $\mathrm{bayesRisk}(\ell, \eta' \circ P', \pi) = 0 < 1/4$, and the inequality of the theorem fails. The zero kernel destroys the data, but it also destroys the loss, so it is not a model of a random transformation.

### The library around it

The module `Mathlib.Probability.Decision.Risk.Basic` states the results of this section. The proofs in Mathlib follow the proofs above: the comparison of an estimator with its composition with $\eta$, then an infimum.

- `ProbabilityTheory.minimaxRisk_le_minimaxRisk_comp`: Mathlib states `minimaxRisk ℓ P ≤ minimaxRisk ℓ (η ∘ₖ P)` for a Markov kernel `η`, with no hypothesis on `P`.
- `ProbabilityTheory.minimaxRisk_le_minimaxRisk_map`: Mathlib states `minimaxRisk ℓ P ≤ minimaxRisk ℓ (P.map f)` for a measurable map `f`.
- `ProbabilityTheory.minimaxRisk_compProd_le_minimaxRisk`: Mathlib states `minimaxRisk ℓ (P ⊗ₖ η) ≤ minimaxRisk ℓ P` for an s-finite kernel `P` and a Markov kernel `η` from `Θ × 𝓧`.
- `ProbabilityTheory.riskIncrease_map_le`: Mathlib states `riskIncrease ℓ (P.map f) π ≤ riskIncrease ℓ P π` for a measurable map `f`, in the module `Mathlib.Probability.Decision.Risk.RiskIncrease`.
- `ProbabilityTheory.bayesRisk_le_iInf`: Mathlib states `bayesRisk ℓ P π ≤ ⨅ y, ∫⁻ θ, ℓ θ y ∂π` for a Markov kernel `P` and a loss with `Measurable (Function.uncurry ℓ)`.
- `ProbabilityTheory.bayesRisk_of_subsingleton`: Mathlib states the equality `bayesRisk ℓ P π = ⨅ y, ∫⁻ θ, ℓ θ y ∂π` under `[Subsingleton 𝓧]`, a nonempty space of estimates, a Markov kernel `P`, an s-finite `π` and a measurable loss.
- `ProbabilityTheory.iSup_bayesRisk_le_minimaxRisk`: Mathlib states that the supremum over all `π` with `IsProbabilityMeasure π` of `bayesRisk ℓ P π` is at most `minimaxRisk ℓ P`.

The Bayes risk versions of the two corollaries are `ProbabilityTheory.bayesRisk_le_bayesRisk_map` and `ProbabilityTheory.bayesRisk_compProd_le_bayesRisk`. The lemma `ProbabilityTheory.bayesRisk_eq_iInf_measure_of_subsingleton` is the step of the proof for a data space with one point: it writes the Bayes risk as an infimum over the probability measures on $\mathcal{Y}$. The proofs for maps use `ProbabilityTheory.Kernel.deterministic_comp_eq_map`, which identifies $\delta_f \circ P$ with `P.map f`. The proof for the risk increase uses `ProbabilityTheory.Kernel.comp_discard`: the discard kernel composed with a Markov kernel is the discard kernel.

### Exercises

1. (A) In the example of the noisy channel, let $p \in (1/2, 1]$. Compute the Bayes risk of $\eta \circ P$, and explain why it is $1 - p$.
2. (A) Prove that the risk increase of the constant kernel `Kernel.const Θ μ` is $0$ for each probability measure $\mu$ on $\mathcal{X}$. Write this kernel as a garbling of `Kernel.discard Θ`.
3. (A) Deduce the Bayes risk form of the corollary on deterministic maps from the theorem.
4. (B) Let $f : \mathcal{X} \to \mathcal{X}'$ be a measurable bijection with a measurable inverse. Prove that $P$ and $P \circ f^{-1}$ have the same Bayes risk and the same minimax risk.
5. (B) A statistic $T : \mathcal{X} \to \mathcal{T}$ is *sufficient* for $P$ if there is a Markov kernel $\eta$ from $\mathcal{T}$ to $\mathcal{X}$ with $\eta \circ (P \circ T^{-1}) = P$. Prove that a sufficient statistic does not change the Bayes risk, for each loss and each prior.
6. (B) In the example of the noisy channel, compute the minimax risk of $\eta \circ P$ for $p \in [0, 1/2]$. Show that the uniform prior attains the supremum of the Bayes risks.
7. (B) Let $P(\theta) = \mathcal{N}(\theta, 1)$ on $\mathbb{R}$, and let $P_2$ give two independent observations of $\mathcal{N}(\theta, 1)$. Write $P_2$ as $P \otimes \eta$ for a Markov kernel $\eta$ from $\Theta \times \mathbb{R}$ to $\mathbb{R}$, and deduce that $P_2$ has a minimax risk at most the minimax risk of $P$.
8. (B) In the example of the noisy channel, let $\pi(\{0\}) = a$ and $\pi(\{1\}) = 1 - a$. Prove that the Bayes risk of $\eta \circ P$ is $\min(a(1 - p), (1 - a)p) + \min(ap, (1 - a)(1 - p))$. Deduce that the inequality of the theorem is strict for each $a \in (0, 1)$ and $p \in (0, 1)$.

### Notes and history

The order of experiments by garbling is the order of Blackwell's comparison of experiments. Blackwell's theorem gives a converse for finite spaces: if a kernel $Q$ has a Bayes risk at least as large as the Bayes risk of $P$ for all losses and all priors, then $Q$ is a garbling of $P$. The data processing inequality of this section is the easy direction. Le Cam's deficiency distance measures how far a kernel is from a garbling of another kernel. The risk increase links the theory with the statistical divergences: for suitable losses it is a divergence, and its data processing inequality is the inequality for the divergence.

### Reference

<?reference?>

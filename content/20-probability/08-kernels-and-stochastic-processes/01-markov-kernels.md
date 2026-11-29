---
title: Markov kernels
kind: theory
modules:
  - Mathlib.Probability.Kernel.Defs
  - Mathlib.Probability.Kernel.Basic
  - Mathlib.Probability.Kernel.Composition.Comp
  - Mathlib.Probability.Kernel.Composition.CompProd
  - Mathlib.Probability.Kernel.Composition.MeasureCompProd
  - Mathlib.Probability.Kernel.Composition.Prod
  - Mathlib.Probability.Kernel.Composition.MapComap
  - Mathlib.Probability.Kernel.Composition.CompMap
  - Mathlib.Probability.Kernel.Invariance
  - Mathlib.Probability.Kernel.Irreducible
explains:
  E3: [ProbabilityTheory.Kernel, ProbabilityTheory.IsMarkovKernel, ProbabilityTheory.Kernel.comp, ProbabilityTheory.Kernel.compProd, MeasureTheory.Measure.compProd, ProbabilityTheory.Kernel.Invariant, ProbabilityTheory.Kernel.pow_add_apply_eq_lintegral, ProbabilityTheory.Kernel.IsIrreducible]
  E2: [ProbabilityTheory.IsFiniteKernel, ProbabilityTheory.IsSFiniteKernel, ProbabilityTheory.Kernel.measurable_coe, ProbabilityTheory.Kernel.ext, ProbabilityTheory.Kernel.deterministic, ProbabilityTheory.Kernel.deterministic_apply, ProbabilityTheory.Kernel.const, ProbabilityTheory.Kernel.const_apply, ProbabilityTheory.Kernel.id, ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.lintegral_comp, ProbabilityTheory.Kernel.comp_assoc, ProbabilityTheory.Kernel.comp_id, ProbabilityTheory.Kernel.id_comp, ProbabilityTheory.Kernel.compProd_apply, ProbabilityTheory.Kernel.lintegral_compProd, MeasureTheory.Measure.compProd_apply, ProbabilityTheory.Kernel.prod, ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.map, ProbabilityTheory.Kernel.map_apply, ProbabilityTheory.Kernel.comap, ProbabilityTheory.Kernel.fst, ProbabilityTheory.Kernel.snd, ProbabilityTheory.Kernel.prodMkLeft, ProbabilityTheory.Kernel.deterministic_comp_eq_map, ProbabilityTheory.Kernel.comp_deterministic_eq_comap, ProbabilityTheory.Kernel.Invariant.def, ProbabilityTheory.Kernel.Invariant.comp, ProbabilityTheory.Kernel.lintegral_comap, ProbabilityTheory.Kernel.lintegral_map, ProbabilityTheory.Kernel.ext_fun, ProbabilityTheory.Kernel.isIrreducible_of_le_measure]
  E1: auto
lower:
  ProbabilityTheory.Kernel.lintegral_comp: "The integral form of the definition of the composition, a tool for the proofs of this section."
  ProbabilityTheory.Kernel.lintegral_compProd: "The integral form of the definition of the composition-product, a tool for computations."
  ProbabilityTheory.Kernel.lintegral_comap: "The integral form of the definition of comap, a routine rewriting rule."
  ProbabilityTheory.Kernel.lintegral_map: "The integral form of the definition of map, a change of variables rule."
  ProbabilityTheory.Kernel.ext_fun: "An extensionality rule with integrals, used inside proofs of equality of kernels."
  ProbabilityTheory.Kernel.isIrreducible_of_le_measure: "A first property of irreducibility with a one line proof."
families: []
requires: [V03, V13, V15, V20.C01, V20.C02, V20.C03, V20.C04, V20.C05, V20.C06, V20.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Markov kernels

### Overview

A Markov kernel from $X$ to $Y$ is a measurable family of probability measures on $Y$, one for each point of $X$. It is the measure theoretic form of a random transition: the law of the next state, given the present state. Kernels compose like matrices, a measure and a kernel give a joint law on a product space, and a measure that a kernel does not change is a stationary law. Mathlib uses kernels as a basic language of its probability library: independence, conditional distributions and the construction of processes are all stated with kernels. This section gives the definitions and the operations.

### Definitions

**Definition (Kernel).** Let $(X, \mathcal{A})$ and $(Y, \mathcal{B})$ be measurable spaces. A *kernel* from $X$ to $Y$ is a map $\kappa : X \to \mathcal{M}(Y)$ into the measures on $Y$ such that $x \mapsto \kappa(x)(B)$ is measurable for each $B \in \mathcal{B}$. It is a *Markov kernel* if each $\kappa(x)$ is a probability measure, and a *finite kernel* if $\sup_x \kappa(x)(Y) < \infty$. It is *s-finite* if it is a countable sum of finite kernels.

::: mathlib
`ProbabilityTheory.Kernel` · `Mathlib.Probability.Kernel.Defs`

`Kernel α β` is a structure with a function `α → Measure β` that is measurable for the Giry σ-algebra on `Measure β`. It coerces to a function, `κ a` is a measure, and `Kernel.measurable_coe` gives the measurability of `a ↦ κ a s`. `Kernel.ext` is extensionality. The classes `IsMarkovKernel`, `IsFiniteKernel` and `IsSFiniteKernel` are the three properties. Many results of the library need s-finite kernels, because the Fubini theorems of Volume 18, Measure and integration, need s-finite measures.

<?decl ProbabilityTheory.Kernel?>
:::

::: mathlib
`ProbabilityTheory.IsMarkovKernel` · `Mathlib.Probability.Kernel.Defs`

`IsMarkovKernel κ` asks `∀ a, IsProbabilityMeasure (κ a)`. Instances give the property for the basic kernels and the operations below, so the type class system proves it in most cases.

<?decl ProbabilityTheory.IsMarkovKernel?>
:::

The basic kernels are the following. The *deterministic kernel* of a measurable map $f : X \to Y$ is $x \mapsto \delta_{f(x)}$ (`Kernel.deterministic f hf`, with `Kernel.deterministic_apply`). The *identity kernel* is $x \mapsto \delta_x$ (`Kernel.id`). The *constant kernel* of a measure $\mu$ on $Y$ is $x \mapsto \mu$ (`Kernel.const`, with `Kernel.const_apply`).

**Definition (Composition).** For a kernel $\kappa$ from $X$ to $Y$ and a kernel $\eta$ from $Y$ to $Z$, the *composition* is the kernel from $X$ to $Z$
$$(\eta \circ \kappa)(x)(C) = \int_Y \eta(y)(C)\, \kappa(x)(dy).$$
For a measure $\mu$ on $X$, the measure $\kappa \circ \mu$ on $Y$ is $(\kappa \circ \mu)(B) = \int \kappa(x)(B)\, \mu(dx)$. It is the law of the second state of a process with the initial law $\mu$.

::: mathlib
`ProbabilityTheory.Kernel.comp` · `Mathlib.Probability.Kernel.Composition.Comp`

`η.comp κ`, with the notation `η ∘ₖ κ`, is the composition, and `Kernel.comp_apply` says that `(η ∘ₖ κ) a = (κ a).bind η`. `Kernel.lintegral_comp` is the iterated integral. `Kernel.comp_assoc`, `Kernel.comp_id` and `Kernel.id_comp` are the category laws. For a measure, the composition is `μ.bind κ`, with the notation `κ ∘ₘ μ`; the function `Measure.bind` is in the measure theory part of the library.

<?decl ProbabilityTheory.Kernel.comp?>
:::

**Definition (Composition-product).** For a kernel $\kappa$ from $X$ to $Y$ and a kernel $\eta$ from $X \times Y$ to $Z$, the *composition-product* is the kernel from $X$ to $Y \times Z$
$$(\kappa \otimes \eta)(x)(S) = \int_Y \int_Z \mathbf{1}_S(y, z)\, \eta(x, y)(dz)\, \kappa(x)(dy).$$
For a measure $\mu$ on $X$ and a kernel $\kappa$ from $X$ to $Y$, the measure $\mu \otimes \kappa$ on $X \times Y$ is $(\mu \otimes \kappa)(S) = \int_X \kappa(x)(S_x)\, \mu(dx)$, with $S_x = \{y : (x, y) \in S\}$. It is the joint law of $(X_0, X_1)$ when $X_0 \sim \mu$ and the law of $X_1$ given $X_0 = x$ is $\kappa(x)$.

::: mathlib
`ProbabilityTheory.Kernel.compProd` · `Mathlib.Probability.Kernel.Composition.CompProd`

`κ.compProd η`, with the notation `κ ⊗ₖ η`, is the composition-product. It is defined for s-finite kernels, and is `0` otherwise. `Kernel.compProd_apply` is the formula above, and `Kernel.lintegral_compProd` is the form for integrals. The measurability of the inner integral in `x` is the hard step of the construction, and it is a monotone class argument.

<?decl ProbabilityTheory.Kernel.compProd?>
:::

::: mathlib
`MeasureTheory.Measure.compProd` · `Mathlib.Probability.Kernel.Composition.MeasureCompProd`

`μ.compProd κ`, with the notation `μ ⊗ₘ κ`, is the measure on `α × β`, defined through `Kernel.compProd` with constant kernels. `Measure.compProd_apply` is the formula for a measurable set. For a constant kernel, `μ ⊗ₘ Kernel.const α ν` is the product measure `μ.prod ν`.

<?decl MeasureTheory.Measure.compProd?>
:::

The other operations are the following. `Kernel.prod κ η` is $x \mapsto \kappa(x) \otimes \eta(x)$, the product of two kernels with the same source (`Kernel.prod_apply`). `Kernel.map κ f` is $x \mapsto f_*\kappa(x)$ (`Kernel.map_apply`), and `Kernel.comap κ g hg` is $\kappa \circ g$. `Kernel.fst` and `Kernel.snd` are the marginals of a kernel to a product, and `Kernel.prodMkLeft` adds an unused variable to the source. The deterministic kernels connect the two kinds of operation: `Kernel.deterministic_comp_eq_map` and `Kernel.comp_deterministic_eq_comap`.

**Definition (Invariant measure).** A measure $\pi$ on $X$ is *invariant* for a kernel $\kappa$ from $X$ to $X$ if $\kappa \circ \pi = \pi$, that is, $\int \kappa(x)(B)\, \pi(dx) = \pi(B)$ for each measurable $B$.

::: mathlib
`ProbabilityTheory.Kernel.Invariant` · `Mathlib.Probability.Kernel.Invariance`

`κ.Invariant μ` is `μ.bind κ = μ` (`Kernel.Invariant.def`). `Kernel.Invariant.comp` says that a measure invariant for two kernels is invariant for their composition, so it is invariant for each power of one kernel.

<?decl ProbabilityTheory.Kernel.Invariant?>
:::

The *powers* of a kernel $\kappa$ from $X$ to $X$ are $\kappa^0 = \operatorname{id}$ and $\kappa^{n+1} = \kappa^n \circ \kappa$. The measure $\kappa^n(x)$ is the law of the state after $n$ steps from $x$.

**Definition (Irreducible kernel).** Let $\kappa$ be a kernel from $X$ to $X$ and let $\varphi$ be a measure on $X$. The kernel is *$\varphi$-irreducible* if for each measurable $A$ with $\varphi(A) > 0$ and each $x \in X$, there is $n \ge 0$ with $\kappa^n(x)(A) > 0$.

On a general state space a chain can hit each single point with probability $0$, so the right question is whether it can reach each *large* set. The measure $\varphi$ says which sets are large. Irreducibility is the first hypothesis of the ergodic theorems for Markov chains: without it, the chain can stay in one of two separate parts of the space, and the long run behaviour depends on the start. Two first properties are the following. If $\kappa$ is $\varphi_2$-irreducible and $\varphi_1 \le \varphi_2$, then $\kappa$ is $\varphi_1$-irreducible, because $\varphi_1(A) > 0$ implies $\varphi_2(A) > 0$. So $\kappa$ is irreducible for each multiple $c\varphi$ with $c > 0$ if it is irreducible for $\varphi$. The theorem below shows that for a Markov kernel the condition $n \ge 0$ can be changed to $n \ge 1$.

::: mathlib
`ProbabilityTheory.Kernel.IsIrreducible` · `Mathlib.Probability.Kernel.Irreducible`

`IsIrreducible φ κ` is a class with the field `irreducible`, for `κ : Kernel α α`. The power `κ ^ n` is the power in the monoid of kernels from `α` to `α`, with the composition as product. The exponent is `n : ℕ`, so $n = 0$ is allowed, and with $n = 0$ the condition holds for each $x \in A$. `isIrreducible_of_le_measure` is the first property above, and an instance gives the case `c • φ`.

<?decl ProbabilityTheory.Kernel.IsIrreducible?>
:::

### Theorems and proofs

**Proposition.** Let $g \ge 0$ be measurable. For kernels $\kappa$ from $X$ to $Y$ and $\eta$ from $Y$ to $Z$, a measurable map $f : Y \to Z$, a measurable map $h : W \to X$ and a point $x \in X$,
$$\int g\, d(\eta \circ \kappa)(x) = \int_Y \int_Z g(z)\, \eta(y)(dz)\, \kappa(x)(dy), \qquad \int g\, d(\operatorname{map} \kappa\, f)(x) = \int_Y g(f(y))\, \kappa(x)(dy),$$
and $\int g\, d(\operatorname{comap} \kappa\, h)(w) = \int g\, d\kappa(h(w))$. For s-finite $\kappa$ and $\eta$ from $X \times Y$ to $Z$, and measurable $g \ge 0$ on $Y \times Z$, $\int g\, d(\kappa \otimes \eta)(x) = \int_Y \int_Z g(y, z)\, \eta(x, y)(dz)\, \kappa(x)(dy)$.

*Proof.* For $g = \mathbf{1}_C$ with $C$ measurable, each formula is the definition of the operation. Both sides of each formula are additive and positively homogeneous in $g$, so the formulas hold for simple functions. A measurable $g \ge 0$ is the increasing limit of simple functions, and the monotone convergence theorem, applied to the inner and to the outer integral, gives the general case. The comap formula is an equality of measures, so it holds for each $g$. $\square$

**Lemma.** Let $\kappa$ and $\eta$ be kernels from $X$ to $Y$ with $\int f\, d\kappa(x) = \int f\, d\eta(x)$ for each $x$ and each measurable $f \ge 0$. Then $\kappa = \eta$.

*Proof.* Take $f = \mathbf{1}_B$: then $\kappa(x)(B) = \eta(x)(B)$ for each $x$ and each measurable $B$. $\square$

**Theorem (Associativity).** For kernels $\kappa : X \to Y$, $\eta : Y \to Z$ and $\xi : Z \to W$, $(\xi \circ \eta) \circ \kappa = \xi \circ (\eta \circ \kappa)$.

*Proof.* For a measurable $D \subseteq W$ and $x \in X$, both sides at $x$ give $D$ the value $\int_Y \int_Z \xi(z)(D)\, \eta(y)(dz)\, \kappa(x)(dy)$. For the left side this is the definition with $(\xi \circ \eta)(y)(D) = \int_Z \xi(z)(D)\, \eta(y)(dz)$. For the right side it is the integral of the measurable function $z \mapsto \xi(z)(D)$ against $(\eta \circ \kappa)(x)$, which is the iterated integral by `Kernel.lintegral_comp`. $\square$

**Theorem (Composition of Markov kernels).** If $\kappa$ and $\eta$ are Markov kernels, then $\eta \circ \kappa$ and $\kappa \otimes \eta$ are Markov kernels.

*Proof.* $(\eta \circ \kappa)(x)(Z) = \int \eta(y)(Z)\, \kappa(x)(dy) = \int 1\, \kappa(x)(dy) = 1$. For the composition-product, the inner integral of $\mathbf{1}_{Y \times Z}$ is $\eta(x, y)(Z) = 1$, and the outer integral is $\kappa(x)(Y) = 1$. $\square$

**Theorem (Markov chains and invariant laws).** Let $\kappa$ be a Markov kernel on $X$ and let $X_0, X_1, \ldots$ be a process with $X_0 \sim \mu$ and with the law of $X_{n+1}$ given $(X_0, \ldots, X_n)$ equal to $\kappa(X_n)$. Then $X_n \sim \kappa^n \circ \mu$. If $\mu$ is invariant, then each $X_n$ has the law $\mu$.

*Proof.* By induction, using that the law of $(X_n, X_{n+1})$ is $\mathcal{L}(X_n) \otimes \kappa$, and that its second marginal is $\kappa \circ \mathcal{L}(X_n)$. $\square$

Section 3 constructs such a process with the Ionescu-Tulcea theorem.

**Theorem (Chapman and Kolmogorov).** Let $\kappa$ be a kernel from $X$ to $X$. For $m, n \in \mathbb{N}$, $x \in X$ and a measurable $B \subseteq X$,
$$\kappa^{m+n}(x)(B) = \int_X \kappa^n(y)(B)\, \kappa^m(x)(dy).$$

*Proof.* First, $\kappa^{m+n} = \kappa^n \circ \kappa^m$, by induction on $m$. For $m = 0$, $\kappa^n \circ \operatorname{id} = \kappa^n$ by the identity law. For the step, the definition of the powers and associativity give
$$\kappa^{(m+1)+n} = \kappa^{m+n} \circ \kappa = (\kappa^n \circ \kappa^m) \circ \kappa = \kappa^n \circ (\kappa^m \circ \kappa) = \kappa^n \circ \kappa^{m+1}.$$
Second, the definition of the composition gives $(\kappa^n \circ \kappa^m)(x)(B) = \int \kappa^n(y)(B)\, \kappa^m(x)(dy)$. The integrand is measurable in $y$, because $\kappa^n$ is a kernel. $\square$

To go from $x$ to $B$ in $m + n$ steps, the chain goes to some $y$ in $m$ steps and then to $B$ in $n$ steps. For a finite state space the formula is the matrix identity $P^{m+n} = P^m P^n$.

::: mathlib
`ProbabilityTheory.Kernel.pow_add_apply_eq_lintegral` · `Mathlib.Probability.Kernel.Composition.Comp`

The statement is `(κ ^ (m + n)) a s = ∫⁻ b, (κ ^ n) b s ∂(κ ^ m) a` for `MeasurableSet s`, with no finiteness hypothesis on `κ`. The identity of kernels is `Kernel.pow_add`, and `Kernel.pow_succ_apply_eq_lintegral` is the case $n = 1$.

<?decl ProbabilityTheory.Kernel.pow_add_apply_eq_lintegral?>
:::

**Proposition.** Let $\kappa$ be a kernel from $X$ to $X$ with $\kappa(x)(X) > 0$ for each $x$, for example a Markov kernel. Then $\kappa$ is $\varphi$-irreducible if and only if for each measurable $A$ with $\varphi(A) > 0$ and each $x$, there is $n \ge 1$ with $\kappa^n(x)(A) > 0$.

*Proof.* The condition with $n \ge 1$ implies the condition with $n \ge 0$. For the converse, fix $A$ with $\varphi(A) > 0$ and $x \in X$. Let $B_k = \{y : \kappa^k(y)(A) > 0\}$, a measurable set because $\kappa^k$ is a kernel. By irreducibility each $y$ is in some $B_k$, so $X = \bigcup_k B_k$. Since $\kappa(x)(X) > 0$ and the union is countable, $\kappa(x)(B_k) > 0$ for some $k$. By the theorem of Chapman and Kolmogorov with $m = 1$,
$$\kappa^{1+k}(x)(A) = \int \kappa^k(y)(A)\, \kappa(x)(dy) \ge \int_{B_k} \kappa^k(y)(A)\, \kappa(x)(dy) > 0,$$
because the integrand is positive on $B_k$ and $\kappa(x)(B_k) > 0$. So $n = k + 1 \ge 1$ works. $\square$

### Examples

**Example (The stationary law of a two-state chain).** Let $X = \{0, 1\}$ and let $\kappa(0) = (1 - p)\delta_0 + p\delta_1$ and $\kappa(1) = q\delta_0 + (1 - q)\delta_1$, with $0 < p, q < 1$. A measure $\pi = a\delta_0 + b\delta_1$ is invariant if $a(1 - p) + bq = a$, that is, $ap = bq$. With $a + b = 1$,
$$\pi = \frac{q}{p + q}\,\delta_0 + \frac{p}{p + q}\,\delta_1.$$
For $p = 0.1$ and $q = 0.3$, a machine that breaks with probability $0.1$ each day and is repaired with probability $0.3$ each day works $75\%$ of the days in the long run. The matrix $\begin{pmatrix} 1-p & p \\ q & 1-q \end{pmatrix}$ has the eigenvalues $1$ and $1 - p - q$, so $\kappa^n \circ \mu \to \pi$ at the rate $|1 - p - q|^n = 0.6^n$ for each initial law $\mu$.

**Example (A random sum as a composition).** Let $N$ have the Poisson law with mean $\lambda$, and given $N = n$ let $S$ be the number of heads in $n$ tosses of a coin with bias $r$. This is the kernel $\kappa(n) = \operatorname{Bin}(n, r)$ from $\mathbb{N}$ to $\mathbb{N}$, and the law of $S$ is $\kappa \circ \operatorname{Poi}(\lambda)$. A computation with generating functions shows that it is $\operatorname{Poi}(\lambda r)$: the thinning of a Poisson variable is a Poisson variable. The joint law of $(N, S)$ is $\operatorname{Poi}(\lambda) \otimes \kappa$.

**Example (Two steps of the two-state chain).** For the chain of the first example, the theorem of Chapman and Kolmogorov with $m = n = 1$ gives
$$\kappa^2(0)(\{0\}) = \kappa(0)(\{0\})\,\kappa(0)(\{0\}) + \kappa(0)(\{1\})\,\kappa(1)(\{0\}) = (1 - p)^2 + pq.$$
For $p = 0.1$ and $q = 0.3$ this is $0.81 + 0.03 = 0.84$. A machine that works today works in two days with probability $0.84$.

**Example (A binomial identity from the random walk).** Let $\kappa(x) = \frac12(\delta_{x-1} + \delta_{x+1})$ on $\mathbb{Z}$. Then $\kappa^n(x)(\{x + 2k - n\}) = \binom{n}{k} 2^{-n}$. The theorem with $m = n$, $x = 0$ and $B = \{0\}$ splits the walk at time $n$:
$$\binom{2n}{n} 4^{-n} = \sum_{k=0}^{n} \kappa^n(0)(\{2k - n\})\, \kappa^n(2k - n)(\{0\}) = \sum_{k=0}^{n} \binom{n}{k} 2^{-n} \binom{n}{n - k} 2^{-n}.$$
So $\sum_k \binom{n}{k}^2 = \binom{2n}{n}$.

**Example (Irreducible chains).** The two-state chain with $0 < p, q < 1$ is irreducible for the counting measure: from $0$ the set $\{1\}$ has $\kappa(0)(\{1\}) = p > 0$, from $1$ the set $\{0\}$ has $\kappa(1)(\{0\}) = q > 0$, and $n = 0$ works for the start point. The random walk on $\mathbb{Z}$ is irreducible for the counting measure: from $x$ it reaches $y$ in $n = |y - x|$ steps with probability at least $2^{-n}$.

**Example (An irreducible chain on the real line).** Let $\rho \in \mathbb{R}$ and let $\kappa(x)$ be the normal law with mean $\rho x$ and variance $1$. This is the chain $X_{n+1} = \rho X_n + \varepsilon_{n+1}$ with i.i.d. standard normal $\varepsilon_n$. Let $\lambda$ be the Lebesgue measure. If $\lambda(A) > 0$, then $\kappa(x)(A) = \int_A (2\pi)^{-1/2} e^{-(y - \rho x)^2/2}\, dy > 0$, since the density is positive. So $\kappa$ is $\lambda$-irreducible, with $n = 1$ for each $x$. No point is reached: $\kappa^n(x)(\{y\}) = 0$ for all $n \ge 1$.

**Counterexample (Two closed classes).** Let $X = \{0, 1, 2, 3\}$, and let $\kappa(0) = \delta_1$, $\kappa(1) = \delta_0$, $\kappa(2) = \delta_3$ and $\kappa(3) = \delta_2$. Let $\varphi$ be the counting measure. From $0$ the chain never reaches $\{2\}$, so $\kappa^n(0)(\{2\}) = 0$ for all $n$, and $\kappa$ is not $\varphi$-irreducible. For $\varphi = \delta_0 + \delta_1$ it is not irreducible either, since from $2$ the chain never reaches $\{0\}$. Only $\varphi = 0$ works. The restriction of $\kappa$ to $\{0, 1\}$ is irreducible for the counting measure.

**Counterexample (A family of probability measures that is not a kernel).** Let $A \subseteq [0, 1]$ be a set that is not Borel and let $\kappa(x) = \delta_1$ for $x \in A$ and $\kappa(x) = \delta_0$ otherwise. Each $\kappa(x)$ is a probability measure, but $x \mapsto \kappa(x)(\{1\}) = \mathbf{1}_A(x)$ is not measurable, so $\kappa$ is not a kernel. The integral $\int \kappa(x)(\{1\})\, \mu(dx)$ that defines a composition has no meaning.

### The library around it

The kernel files are in `Mathlib/Probability/Kernel/`. The directory `Composition` has the operations of this section, in separate files for `comp`, `compProd`, `prod`, `map` and `comap` and the relations between them, such as `Kernel.compProd_deterministic_apply`. `Mathlib/Probability/Kernel/Integral.lean` and `Composition/IntegralCompProd.lean` have the Bochner integrals against compositions, for example `Kernel.integral_comp`. `Mathlib/Probability/Kernel/MeasurableLIntegral.lean` proves the measurability of integrals against kernels, such as `Kernel.measurable_kernel_prodMk_left`.

The independence of Chapter 2 is a special case of `ProbabilityTheory.Kernel.Indep`, the independence with respect to a kernel and a measure. With the constant kernel it is the independence of Chapter 2, and with `condExpKernel` it is the conditional independence of Chapter 6.

The module `Mathlib.Probability.Kernel.Irreducible` has only the definition of irreducibility and its first properties. The theorem `ProbabilityTheory.Kernel.isIrreducible_iff` unfolds the class. The proposition above, with $n \ge 1$, is not in the library.

- `ProbabilityTheory.Kernel.lintegral_comap`: the integral against `κ.comap g hg` at `c` is the integral against `κ (g c)`.
- `ProbabilityTheory.Kernel.lintegral_map`: the integral of `g'` against `κ.map f` is the integral of `g' ∘ f` against `κ`.
- `ProbabilityTheory.Kernel.ext_fun`: two kernels with the same integrals of all measurable functions to `ℝ≥0∞` are equal.
- `ProbabilityTheory.Kernel.isIrreducible_of_le_measure`: irreducibility for a measure gives irreducibility for each smaller measure.

### Exercises

1. (A) Prove that $\kappa \circ \delta_x = \kappa(x)$ and that $\kappa \circ \operatorname{id} = \kappa$.
2. (A) Prove that $\operatorname{deterministic}(g) \circ \operatorname{deterministic}(f) = \operatorname{deterministic}(g \circ f)$.
3. (A) For the two-state chain, compute $\kappa^2(0)$ and verify that $\pi$ is invariant for $\kappa^2$.
4. (B) Prove that the second marginal of $\mu \otimes \kappa$ is $\kappa \circ \mu$, and that its first marginal is $\mu$ for a Markov kernel $\kappa$.
5. (B) Prove the thinning result of the second example with generating functions.
6. (B) Let $\kappa$ be a Markov kernel on a finite set with the matrix $P$. Prove that the invariant probability measures are the non-negative left eigenvectors of $P$ for the eigenvalue $1$ with sum $1$. Give a chain with two invariant laws.
7. (B) Prove that $\mu \otimes \operatorname{const}(\nu) = \mu \times \nu$ for finite measures $\mu$ and $\nu$.
8. (A) For the two-state chain, let $a_n = \kappa^n(0)(\{0\})$. Use the theorem of Chapman and Kolmogorov to prove $a_{n+1} = q + (1 - p - q) a_n$, and deduce $\kappa^n(0)(\{0\}) = \frac{q}{p+q} + \frac{p}{p+q}(1 - p - q)^n$.
9. (B) Let $\kappa$ be $\varphi$-irreducible and let $\pi$ be an invariant probability measure. Prove that $\varphi \ll \pi$: if $\pi(A) = 0$, then $\varphi(A) = 0$. Use $\pi(A) = \int \kappa^n(x)(A)\, \pi(dx)$ for each $n$.
10. (C) Prove that the simple random walk on $\mathbb{Z}$, the kernel $\kappa(x) = \frac{1}{2}(\delta_{x-1} + \delta_{x+1})$, has no invariant probability measure, and that the counting measure is invariant.

### Notes and history

Markov studied chains of dependent trials from 1906. The measure theoretic notion of a transition probability, with measurability in the starting point, is in Kolmogorov's work on Markov processes of 1931. The measurable structure on the space of probability measures that makes a kernel a measurable map is due to Giry, in 1982.

### Reference

<?reference?>

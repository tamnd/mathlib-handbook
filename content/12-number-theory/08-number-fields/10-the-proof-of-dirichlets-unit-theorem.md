---
title: The proof of Dirichlet's unit theorem
kind: theory
modules:
  - Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
explains:
  E3: [NumberField.Units.basisModTorsion]
  E2: [NumberField.Units.dirichletUnitTheorem.logEmbedding_ker, NumberField.Units.dirichletUnitTheorem.unitLattice_inter_ball_finite, NumberField.Units.dirichletUnitTheorem.exists_unit, NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top, NumberField.Units.unitLattice_rank, NumberField.Units.basisUnitLattice]
  E1: auto
families: []
requires: [V07.C09, V18.C09]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The proof of Dirichlet's unit theorem

### Overview

Section 2 stated Dirichlet's unit theorem: the unit group $\mathcal{O}_K^\times$ of a number field $K$ is the product of the finite group $\mu_K$ of roots of unity and a free abelian group of rank $r = r_1 + r_2 - 1$. It proved the first part of the argument, that the kernel of the logarithmic embedding is $\mu_K$, and cited the rest. This section gives the full proof of the rank, and then defines a basis of $\mathcal{O}_K^\times/\mu_K$, the object that Mathlib calls `NumberField.Units.basisModTorsion`.

The proof has four steps. The logarithmic embedding sends the units to a hyperplane $H$ of dimension $r$. Its image is discrete. Its image spans $H$: this step uses Minkowski's theorem on convex bodies to build, for each place, a unit that is small at all the other places, and a determinant estimate. Then the structure theorem for discrete lattices gives a free group of rank $r$.

The section uses Minkowski's convex body theorem (Volume 18, Chapter 9), the discrete lattices of Volume 7, Chapter 9, Section 3, the mixed space of Section 3, and the finiteness of the set of ideals of bounded norm from Section 2.

### Definitions

Let $K$ have degree $n$, and let $w$ run over the infinite places, with $m_w = 1$ for a real place and $m_w = 2$ for a complex place. Then $\sum_w m_w = n$, and for $\alpha \in K^\times$ the norm is $|N(\alpha)| = \prod_w w(\alpha)^{m_w}$ (Section 3).

Fix one place $w_0$. The log space is $\mathbb{R}^{r}$ with the coordinates indexed by the places $w \ne w_0$. The logarithmic embedding is
$$L : \mathcal{O}_K^\times \to \mathbb{R}^r, \qquad L(u) = (m_w\log w(u))_{w \ne w_0}.$$
It is a homomorphism from the multiplicative group to the additive group, since $w(uv) = w(u)w(v)$. Its image is the unit lattice $\Lambda = L(\mathcal{O}_K^\times)$. For a unit, $|N(u)| = 1$, so $\sum_{\text{all } w}m_w\log w(u) = 0$. The coordinate at $w_0$ is therefore minus the sum of the others, and no information is lost when it is dropped.

**Theorem (Dirichlet's unit theorem).** $\Lambda$ is a discrete subgroup of $\mathbb{R}^r$ that spans $\mathbb{R}^r$. So $\mathcal{O}_K^\times/\mu_K \cong \Lambda$ is a free abelian group of rank $r$.

The proof is in the next part. With it, the following definition makes sense.

**Definition (basis modulo torsion).** A basis of the units modulo torsion is a family $\bar\varepsilon_1, \dots, \bar\varepsilon_r$ of classes in $\mathcal{O}_K^\times/\mu_K$ such that each class is $\bar\varepsilon_1^{e_1}\cdots\bar\varepsilon_r^{e_r}$ for exactly one $(e_1, \dots, e_r) \in \mathbb{Z}^r$. Representatives $\varepsilon_i$ of the classes are a system of fundamental units.

The motivation is that a basis gives coordinates on the units. Each unit is then $\zeta\varepsilon_1^{e_1}\cdots\varepsilon_r^{e_r}$ with $\zeta \in \mu_K$ and integers $e_i$, and both $\zeta$ and the $e_i$ are unique. The regulator of Section 2 is computed from the vectors $L(\varepsilon_i)$.

The first properties are as follows.

1. A basis exists and has exactly $r$ elements, by the theorem.
2. The decomposition $u = \zeta\prod_i\varepsilon_i^{e_i}$ exists and is unique. Indeed, the class of $u$ has unique coordinates $e_i$, and then $\zeta = u\prod_i\varepsilon_i^{-e_i}$ is in $\mu_K$.
3. A basis is not unique. Any other basis is $\bar\varepsilon'_j = \prod_i\bar\varepsilon_i^{a_{ij}}$ with an integer matrix $(a_{ij})$ of determinant $\pm1$. So the vectors $L(\varepsilon_i)$ change by such a matrix, and the regulator $|\det(L(\varepsilon_i))|$ does not change.

::: mathlib
`NumberField.Units.basisModTorsion` · `Mathlib.NumberTheory.NumberField.Units.DirichletTheorem`

`basisModTorsion K : Basis (Fin (rank K)) ℤ (Additive ((𝓞 K)ˣ ⧸ torsion K))`, a basis of the quotient written additively. Mathlib chooses it from `Module.Free` and the rank `NumberField.Units.finrank_modTorsion`. The units `NumberField.Units.fundSystem K` are representatives, and property 2 is `NumberField.Units.exist_unique_eq_mul_prod` of Section 2.

<?decl NumberField.Units.basisModTorsion?>
:::

**Example.** For $K = \mathbb{Q}(\sqrt2)$, $r_1 = 2$, $r_2 = 0$ and $r = 1$. The torsion is $\{\pm1\}$, and the class of $\varepsilon = 1 + \sqrt2$ is a basis (Section 2 and Chapter 4, Section 3). The class of $\varepsilon^{-1} = \sqrt2 - 1$ is the only other basis, since $\pm1$ are the only invertible $1 \times 1$ integer matrices. Then $L(\varepsilon) = \log(1 + \sqrt2)$ at one real place, and the regulator is $\log(1 + \sqrt2)$.

**Example.** For an imaginary quadratic field, $r_1 = 0$, $r_2 = 1$ and $r = 0$. The basis is empty, and every unit is a root of unity. For $K = \mathbb{Q}$, the same is true with $r_1 = 1$, $r_2 = 0$. For $K = \mathbb{Q}(\sqrt[3]2)$, $r_1 = 1$ and $r_2 = 1$, so $r = 1$. The element $\eta = \sqrt[3]2 - 1$ is a unit, because $(\sqrt[3]2 - 1)(\sqrt[3]4 + \sqrt[3]2 + 1) = 2 - 1 = 1$. It is not a root of unity, since its real embedding is $0.26$, so its class is a nonzero multiple of a basis element.

### Theorems and proofs

#### The image is discrete

**Lemma (kernel).** $\ker L = \mu_K$, and $\mu_K$ is finite.

*Proof.* If $L(u) = 0$, then $\log w(u) = 0$ for $w \ne w_0$, and the sum relation gives $\log w_0(u) = 0$. So $w(u) = 1$ at all places. Section 2 proves that the set of $\alpha \in \mathcal{O}_K$ with all $|\sigma(\alpha)| \le 1$ is finite, and that this gives the claim. $\square$

**Lemma (finiteness in balls).** For each $R \ge 0$, the set of $x \in \Lambda$ with $|x_w| \le R$ for all $w \ne w_0$ is finite.

*Proof.* Let $u$ be a unit with $|m_w\log w(u)| \le R$ for $w \ne w_0$. The sum relation gives $|m_{w_0}\log w_0(u)| \le rR$. So $w(u) \le e^{rR + R}$ at every place. Let $T = e^{rR + R}$. For each embedding $\sigma$, $|\sigma(u)| \le T$. The characteristic polynomial $\prod_\sigma(X - \sigma(u))$ has integer coefficients, and the coefficient of $X^{n-k}$ is a sum of $\binom nk$ products of $k$ of the $\sigma(u)$, so its absolute value is at most $\binom nkT^k$. So there are finitely many possible polynomials, each with at most $n$ roots, and finitely many such $u$. Their images form the set of the lemma. $\square$

A subgroup of $\mathbb{R}^r$ with this property is discrete: a ball around $0$ contains finitely many points of $\Lambda$, so a smaller ball contains only $0$.

::: mathlib
`NumberField.Units.dirichletUnitTheorem.unitLattice_inter_ball_finite` · `Mathlib.NumberTheory.NumberField.Units.DirichletTheorem`

The statement is the finiteness of `unitLattice K ∩ Metric.closedBall 0 r` for the sup norm on `logSpace K`. The kernel is `NumberField.Units.dirichletUnitTheorem.logEmbedding_ker`.

<?decl NumberField.Units.dirichletUnitTheorem.unitLattice_inter_ball_finite?>
:::

#### The image spans the log space

The next result is cited from Section 3 and Volume 18. It is Minkowski's theorem for the image of $\mathcal{O}_K$ in the mixed space $\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$, applied to the convex symmetric set $\{x : |x_w| < c_w \text{ for all } w\}$, whose volume is $2^{r_1}\pi^{r_2}\prod_w c_w^{m_w}$.

**Theorem (Minkowski, cited).** There is a constant $B_K > 0$ with this property: for all positive reals $c_w$ with $\prod_w c_w^{m_w} = B_K$, there is $\alpha \in \mathcal{O}_K$, $\alpha \ne 0$, with $w(\alpha) < c_w$ for all $w$.

Such an $\alpha$ has $|N(\alpha)| = \prod_w w(\alpha)^{m_w} < B_K$.

**Lemma (a unit small at all places but one).** For each place $w_1$, there is a unit $u$ with $w(u) < 1$ for all $w \ne w_1$.

*Proof.* First, for each $x \in \mathcal{O}_K$, $x \ne 0$, there is $y \in \mathcal{O}_K$, $y \ne 0$, with $w(y) < w(x)$ for all $w \ne w_1$ and $|N(y)| < B_K$. Put $c_w = w(x)/2$ for $w \ne w_1$, and choose $c_{w_1} > 0$ such that $\prod_w c_w^{m_w} = B_K$. Minkowski's theorem gives $y$ with $w(y) < c_w < w(x)$ for $w \ne w_1$.

Start with $x_0 = 1$, and let $x_{k+1}$ be the element $y$ for $x = x_k$. Then $w(x_l) < w(x_k)$ for $k < l$ and $w \ne w_1$, and $N(x_k\mathcal{O}_K) = |N(x_k)| \le B_K$ for all $k$. Section 2 proves that there are finitely many ideals of norm at most $B_K$. So $x_k\mathcal{O}_K = x_l\mathcal{O}_K$ for some $k < l$. Then $u = x_l/x_k$ is a unit, and $w(u) = w(x_l)/w(x_k) < 1$ for each $w \ne w_1$. $\square$

::: mathlib
`NumberField.Units.dirichletUnitTheorem.exists_unit` · `Mathlib.NumberTheory.NumberField.Units.DirichletTheorem`

The statement is `∃ u : (𝓞 K)ˣ, ∀ w, w ≠ w₁ → Real.log (w u) < 0`. The step from $x$ to $y$ is `NumberField.Units.dirichletUnitTheorem.seq_next`, which uses `NumberField.mixedEmbedding.exists_ne_zero_mem_ringOfIntegers_lt` for Minkowski's theorem.

<?decl NumberField.Units.dirichletUnitTheorem.exists_unit?>
:::

**Lemma (diagonal dominance).** Let $A = (a_{ij})$ be a real $r \times r$ matrix with $|a_{jj}| > \sum_{i \ne j}|a_{ij}|$ for each column $j$. Then $\det A \ne 0$.

*Proof.* Suppose that $yA = 0$ for a row vector $y \ne 0$. Choose $i_0$ with $|y_{i_0}|$ maximal, so $|y_{i_0}| > 0$. The entry of $yA$ in column $j = i_0$ gives $y_ja_{jj} = -\sum_{i \ne j}y_ia_{ij}$. So $|y_j||a_{jj}| \le \sum_{i \ne j}|y_i||a_{ij}| \le |y_j|\sum_{i \ne j}|a_{ij}| < |y_j||a_{jj}|$, a contradiction. So the rows of $A$ are independent, and $\det A \ne 0$. $\square$

**Theorem (the span).** The vectors of $\Lambda$ span $\mathbb{R}^r$.

*Proof.* For each place $w_1 \ne w_0$, let $u_{w_1}$ be a unit from the last lemma. Let $A$ be the $r \times r$ matrix with the entry $a_{w w_1} = m_w\log w(u_{w_1})$ in row $w$ and column $w_1$, for $w, w_1 \ne w_0$. Its columns are the vectors $L(u_{w_1})$. Fix the column $w_1$. For $w \ne w_1$, $a_{ww_1} < 0$. The sum relation over all places gives
$$a_{w_1w_1} = -\sum_{w \ne w_1,\ w \ne w_0}a_{ww_1} - m_{w_0}\log w_0(u_{w_1}) = \sum_{w \ne w_1,\ w \ne w_0}|a_{ww_1}| + m_{w_0}|\log w_0(u_{w_1})|.$$
The last term is positive, since $w_0 \ne w_1$. So $a_{w_1w_1} > \sum_{w \ne w_1}|a_{ww_1}|$, and $\det A \ne 0$ by the lemma. So the $r$ vectors $L(u_{w_1})$ are a basis of $\mathbb{R}^r$, and they lie in $\Lambda$. $\square$

::: mathlib
`NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top` · `Mathlib.NumberTheory.NumberField.Units.DirichletTheorem`

The statement is `Submodule.span ℝ (unitLattice K) = ⊤`. The determinant estimate is `det_ne_zero_of_sum_col_lt_diag` from `Mathlib.LinearAlgebra.Matrix.Gershgorin`.

<?decl NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top?>
:::

#### The end of the proof

*Proof of Dirichlet's unit theorem.* By the two lemmas of the first part, $\Lambda$ is a discrete subgroup of $\mathbb{R}^r$, and by the last theorem it spans $\mathbb{R}^r$. Volume 7, Chapter 9, Section 3 proves that such a subgroup is a free $\mathbb{Z}$-module of rank $r$. The map $L$ induces an isomorphism $\mathcal{O}_K^\times/\ker L \cong \Lambda$, and $\ker L = \mu_K$. So $\mathcal{O}_K^\times/\mu_K$ is free of rank $r$. $\square$

::: mathlib
`NumberField.Units.unitLattice_rank` · `Mathlib.NumberTheory.NumberField.Units.DirichletTheorem`

The instance `NumberField.Units.instZLattice_unitLattice` makes the unit lattice a discrete lattice, and `unitLattice_rank` gives its rank. The isomorphism with the quotient is `NumberField.Units.logEmbeddingEquiv`, and the image of `basisModTorsion` under it is `NumberField.Units.basisUnitLattice`.

<?decl NumberField.Units.unitLattice_rank?>
:::

**Example.** For $K = \mathbb{Q}(\sqrt3)$, $r = 1$. Let $w_1$ be the place with $w_1(\sqrt3) = \sqrt3$ and $w_0$ the other one. The lemma gives a unit small at $w_0$, for example $u = 2 + \sqrt3$, with $w_0(u) = 2 - \sqrt3 < 1$. The $1 \times 1$ matrix is $(\log(2 + \sqrt3))$, and its determinant is positive, as the proof says.

### Examples

**Example.** For $K = \mathbb{Q}(\sqrt5)$, the unit $\varphi = \frac{1 + \sqrt5}{2}$ has $L(\varphi) = \log\varphi \approx 0.48$ at one place. The ball lemma with $R = 1$ says that only finitely many units have $|\log w(u)| \le 1$. The units are $\pm\varphi^k$ (Section 2, Exercise 5), and these are the ten units $\pm\varphi^k$ with $|k| \le 2$, since $\log\varphi^2 \approx 0.96 \le 1$ and $\log\varphi^3 \approx 1.44 > 1$.

**Counterexample.** The discreteness needs all the places. In $\mathbb{Z}[\sqrt2]$, the numbers $(\sqrt2 - 1)^k$ tend to $0$ at the place $\sqrt2 \mapsto \sqrt2$, so the units are not discrete in $\mathbb{R}$ for one embedding alone. Only the pair of values $(\log|\sigma_1(u)|, \log|\sigma_2(u)|)$ gives a discrete set.

**Counterexample.** The theorem is about the ring $\mathcal{O}_K$. In the larger ring $\mathbb{Z}[\frac12]$, the units $\pm2^k$ form a group of rank $1$, although $\mathbb{Q}$ has unit rank $0$. The proof breaks at the ball lemma: $2^{-k}$ has a characteristic polynomial without integer coefficients.

### The library around it

The module `Mathlib.NumberTheory.NumberField.Units.DirichletTheorem` has the steps of this section in the namespace `NumberField.Units.dirichletUnitTheorem`. Section 2 gives the statements `NumberField.Units.rank`, `NumberField.Units.finrank_modTorsion` and `NumberField.Units.exist_unique_eq_mul_prod`, with the fundamental system `NumberField.Units.fundSystem` and the lemma `NumberField.Units.fundSystem_mk` on its classes. `NumberField.Units.finrank_eq` gives the rank of the whole unit group as a $\mathbb{Z}$-module, which is $r$ too, since the torsion does not count. The regulator, with the basis of this section, is in `Mathlib.NumberTheory.NumberField.Units.Regulator`, described in Section 2.

### Exercises

1. (A) Show that $\eta = \sqrt[3]2 - 1$ has norm $1$ by the formula $N(a + b\sqrt[3]2 + c\sqrt[3]4) = a^3 + 2b^3 + 4c^3 - 6abc$.
2. (A) For $K = \mathbb{Q}(\sqrt2)$, compute $L(\varepsilon^k)$ for $\varepsilon = 1 + \sqrt2$, and show that $\Lambda = \mathbb{Z}\log(1 + \sqrt2)$.
3. (A) Give the number $r$ for $\mathbb{Q}(\zeta_7)$ and for a totally real field of degree $5$.
4. (B) Show that the matrix $\begin{pmatrix}3 & -1 \\ -1 & 3\end{pmatrix}$ and each matrix with positive diagonal, negative entries off the diagonal and positive column sums is invertible.
5. (B) Show that a subgroup $\Gamma$ of $\mathbb{R}^r$ that meets each bounded set in a finite set has no limit point.
6. (B) Let $u_1, \dots, u_r$ be units such that $L(u_1), \dots, L(u_r)$ are linearly independent. Show that the subgroup they generate, with $\mu_K$, has finite index in $\mathcal{O}_K^\times$.
7. (C) Let $K$ be a cubic field with one real place. Show that each unit $u \ne \pm1$ of $K$ satisfies $|u| \ne 1$ at the real place, and that the units $u > 1$ have a smallest element.
8. (C) Prove the ball lemma with an explicit bound on the number of units: show that at most $\prod_{k=1}^{n}(2\binom nkT^k + 1)$ polynomials are possible.

### Notes and history

The proof of this section follows the plan of the Mathlib file. The part that needs work is the existence of units with prescribed signs of the logarithms at the places. It uses only Minkowski's theorem and the finiteness of the ideals of bounded norm. The same method gives the $S$-unit theorem, where the units are allowed to have denominators at a finite set $S$ of primes, with rank $r + |S|$.

### Reference

<?reference?>

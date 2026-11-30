---
title: Number fields and rings of integers
kind: theory
modules:
  - Mathlib.NumberTheory.NumberField.Basic
  - Mathlib.NumberTheory.NumberField.Norm
  - Mathlib.NumberTheory.NumberField.Discriminant.Defs
  - Mathlib.NumberTheory.NumberField.Discriminant.Basic
  - Mathlib.NumberTheory.FundamentalDiscriminant
  - Mathlib.NumberTheory.KummerDedekind
explains:
  E3: [NumberField, NumberField.RingOfIntegers, NumberField.RingOfIntegers.norm, NumberField.discr, KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map]
  E2: [NumberField.RingOfIntegers.isIntegral_coe, NumberField.isAlgebraic, NumberField.RingOfIntegers.instIsDedekindDomain, NumberField.RingOfIntegers.rank, NumberField.RingOfIntegers.basis, NumberField.integralBasis, Rat.ringOfIntegersEquiv, NumberField.RingOfIntegers.coe_norm, NumberField.RingOfIntegers.isUnit_norm, NumberField.discr_eq_discr, NumberField.abs_discr_gt_two, NumberField.abs_discr_ge, NumberField.finite_of_discr_bdd, IsCyclotomicExtension.Rat.discr_prime, KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk, KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span, KummerDedekind.Ideal.irreducible_map_of_irreducible_minpoly]
  E1: auto
lower:
  KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk: "the bijection of prime factors in the statement of the Kummer-Dedekind theorem normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map"
  KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span: "the explicit form of the inverse of the bijection normalizedFactorsMapEquivNormalizedFactorsMinPolyMk, a step of the proof of the Kummer-Dedekind theorem"
  KummerDedekind.Ideal.irreducible_map_of_irreducible_minpoly: "the special case of the Kummer-Dedekind theorem with an irreducible reduction of the minimal polynomial"
  NumberField.abs_discr_gt_two: "the case of degree at least 2 of the Minkowski bound NumberField.abs_discr_ge, with the constant pi squared over 4 rounded down to 2"
  NumberField.finite_of_discr_bdd: "the theorem of Hermite, a consequence of the Minkowski bound NumberField.abs_discr_ge and of the convex body theorem, which the handbook states with a proof idea"
families: [NumberField.RingOfIntegers.*]
requires: [V06.C06, V07.C02, V12.C04]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Number fields and rings of integers

### Overview

A number field is a field $K$ that is a finite extension of $\mathbb{Q}$. Its ring of integers $\mathcal{O}_K$ is the set of the elements of $K$ that are roots of a monic polynomial with integer coefficients. For $K = \mathbb{Q}$ it is $\mathbb{Z}$, and for $K = \mathbb{Q}(i)$ it is the ring $\mathbb{Z}[i]$ of Volume 6, Chapter 6. This section gives the definitions as Mathlib has them, computes $\mathcal{O}_K$ for every quadratic field, introduces the norm and the discriminant, and proves the theorem of Kummer and Dedekind on the factorization of a prime. Section 2 uses both for the class group and the units.

### Definitions

**Definition (Number field).** A field $K$ is a number field if it has characteristic $0$ and is finite dimensional over $\mathbb{Q}$. Its degree is $[K : \mathbb{Q}] = \dim_{\mathbb{Q}}K$.

::: mathlib
`NumberField` · `Mathlib.NumberTheory.NumberField.Basic`

`class NumberField (K : Type*) [Field K] : Prop` with the fields `to_charZero : CharZero K` and `to_finiteDimensional : FiniteDimensional ℚ K`. Every number field is algebraic over `ℚ` (`NumberField.isAlgebraic`). Instances exist for `ℚ` and for the cyclotomic fields.

<?decl NumberField?>
:::

**Definition (Ring of integers).** $\mathcal{O}_K$ is the integral closure of $\mathbb{Z}$ in $K$: the set of $\alpha \in K$ with $f(\alpha) = 0$ for some monic $f \in \mathbb{Z}[X]$.

::: mathlib
`NumberField.RingOfIntegers` · `Mathlib.NumberTheory.NumberField.Basic`

`NumberField.RingOfIntegers K`, notation `𝓞 K`, is a type, not a subset of `K`. The map to `K` is `algebraMap (𝓞 K) K`, and `NumberField.RingOfIntegers.isIntegral_coe` says that its image is integral. For `ℚ`, `Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ`. Mathlib proves that `𝓞 K` is a Dedekind domain (`NumberField.RingOfIntegers.instIsDedekindDomain`) and a free `ℤ`-module of rank $[K : \mathbb{Q}]$ (`NumberField.RingOfIntegers.rank`), with a basis `NumberField.RingOfIntegers.basis` and its image `NumberField.integralBasis` in `K`.

<?decl NumberField.RingOfIntegers?>
:::

**Definition (Norm).** For $\alpha \in K$, the norm $N(\alpha) = N_{K/\mathbb{Q}}(\alpha)$ is the determinant of the $\mathbb{Q}$-linear map $x \mapsto \alpha x$ of $K$. It is multiplicative, and $N(\alpha) \in \mathbb{Z}$ for $\alpha \in \mathcal{O}_K$. For $K = \mathbb{Q}(\sqrt d)$, $N(x + y\sqrt d) = x^2 - dy^2$.

::: mathlib
`NumberField.RingOfIntegers.norm` · `Mathlib.NumberTheory.NumberField.Norm`

`RingOfIntegers.norm K : 𝓞 L →* 𝓞 K` for an extension `L / K`, with `coe_norm` relating it to `Algebra.norm K`. `NumberField.RingOfIntegers.isUnit_norm` says that `x` is a unit if and only if its norm is a unit.

<?decl NumberField.RingOfIntegers.norm?>
:::

**Definition (Discriminant).** Let $\omega_1, \dots, \omega_n$ be a $\mathbb{Z}$-basis of $\mathcal{O}_K$ and $\sigma_1, \dots, \sigma_n$ the embeddings $K \to \mathbb{C}$. The discriminant is $d_K = \det(\sigma_i(\omega_j))^2 = \det(\operatorname{Tr}(\omega_i\omega_j)) \in \mathbb{Z}$. It does not depend on the basis, since a change of basis multiplies the determinant by $\pm1$.

::: mathlib
`NumberField.discr` · `Mathlib.NumberTheory.NumberField.Discriminant.Defs`

`NumberField.discr K : ℤ` is `Algebra.discr ℤ` of the chosen basis, and `NumberField.discr_eq_discr` says that every basis of `𝓞 K` gives the same value.

<?decl NumberField.discr?>
:::

### Theorems and proofs

**Theorem (Integers of a quadratic field).** Let $d \ne 0, 1$ be a squarefree integer and $K = \mathbb{Q}(\sqrt d)$. Then
$$\mathcal{O}_K = \mathbb{Z}[\sqrt d] \ \text{ if } d \equiv 2, 3 \pmod 4, \qquad \mathcal{O}_K = \mathbb{Z}\left[\tfrac{1 + \sqrt d}{2}\right] \ \text{ if } d \equiv 1 \pmod 4,$$
and $d_K = 4d$ or $d_K = d$ in the two cases.

*Proof.* Let $\alpha = x + y\sqrt d$ with $x, y \in \mathbb{Q}$ and $y \ne 0$. Its minimal polynomial over $\mathbb{Q}$ is $X^2 - 2xX + (x^2 - dy^2)$. An element integral over $\mathbb{Z}$ has its minimal polynomial over $\mathbb{Q}$ in $\mathbb{Z}[X]$. This is a form of Gauss's lemma, cited here; Mathlib has it as `minpoly.isIntegrallyClosed_eq_field_fractions'`. So $\alpha \in \mathcal{O}_K$ if and only if $2x \in \mathbb{Z}$ and $x^2 - dy^2 \in \mathbb{Z}$. For $y = 0$ the condition is $x \in \mathbb{Z}$, which is the same condition with $b = 0$ below.

Write $a = 2x \in \mathbb{Z}$. Then $4(x^2 - dy^2) = a^2 - d(2y)^2 \in 4\mathbb{Z}$, so $d(2y)^2 \in \mathbb{Z}$. If $2y = u/v$ in lowest terms, $v^2 \mid du^2$ gives $v^2 \mid d$, and $v = 1$ since $d$ is squarefree. So $b = 2y \in \mathbb{Z}$, and the condition is $a^2 \equiv db^2 \pmod 4$.

The squares modulo $4$ are $0$ and $1$. If $d \equiv 2$ or $3 \pmod 4$, the only solutions are $a \equiv b \equiv 0 \pmod 2$: for $b$ odd, $db^2 \equiv d \in \{2, 3\}$ is not a square. So $x, y \in \mathbb{Z}$. If $d \equiv 1 \pmod 4$, the condition is $a \equiv b \pmod 2$, and $\alpha = \frac{a - b}{2} + b\cdot\frac{1 + \sqrt d}{2}$ with $\frac{a-b}{2} \in \mathbb{Z}$.

For the discriminant, the embeddings send $\sqrt d$ to $\pm\sqrt d$. With the basis $1, \sqrt d$, the matrix $\begin{pmatrix}1 & \sqrt d\\ 1 & -\sqrt d\end{pmatrix}$ has determinant $-2\sqrt d$, with square $4d$. With $1, \frac{1 + \sqrt d}{2}$, the determinant is $-\sqrt d$, with square $d$. $\square$

::: mathlib
`QuadraticAlgebra.Int.isIntegralClosure_iff` · `Mathlib.Algebra.QuadraticAlgebra.Int`

Mathlib works with `QuadraticAlgebra ℤ a b`, the ring $\mathbb{Z}[\omega]$ with $\omega^2 = a + b\omega$. The theorem says that $\mathbb{Z}[\omega]$ is the integral closure of $\mathbb{Z}$ in $\mathbb{Q}(\omega)$ if and only if its discriminant $b^2 + 4a$ is a fundamental discriminant. This is the theorem above in another form. The index of this edition has no declaration that identifies `𝓞 K` for a quadratic field `K` given as an abstract number field.

<?decl QuadraticAlgebra.Int.isIntegralClosure_iff?>
:::

**Proposition (Units and the norm).** An element $\alpha \in \mathcal{O}_K$ is a unit if and only if $N(\alpha) = \pm1$.

*Proof.* If $\alpha\beta = 1$ in $\mathcal{O}_K$, then $N(\alpha)N(\beta) = 1$ with both factors in $\mathbb{Z}$, so $N(\alpha) = \pm1$. Conversely, let $f(X) = X^m + c_{m-1}X^{m-1} + \cdots + c_0$ be the minimal polynomial of $\alpha$, with $c_i \in \mathbb{Z}$. Then $N(\alpha) = \pm c_0^{n/m}$, so $c_0 = \pm1$. From $f(\alpha) = 0$, $\alpha\cdot(\alpha^{m-1} + c_{m-1}\alpha^{m-2} + \cdots + c_1) = -c_0 = \mp1$, and the second factor is in $\mathcal{O}_K$. $\square$

::: mathlib
`NumberField.RingOfIntegers.isUnit_norm` · `Mathlib.NumberTheory.NumberField.Norm`

`IsUnit (norm K x) ↔ IsUnit x` for `x : 𝓞 F` and `F / K` finite. Over `ℚ`, the version with `|N x| = 1` is in Section 2.

<?decl NumberField.RingOfIntegers.isUnit_norm?>
:::

**Theorem (Minkowski and Hermite).** If $[K : \mathbb{Q}] = n > 1$, then $|d_K| \ge \frac49\left(\frac{3\pi}{4}\right)^n > 2$; in particular $\mathbb{Q}$ has no unramified extension. For each $N$ there are only finitely many number fields in $\mathbb{C}$ with $|d_K| \le N$.

*Proof idea.* Both proofs apply Minkowski's theorem on convex bodies to the lattice $\mathcal{O}_K$ in the space $\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$ of Section 3, whose covolume is $2^{-r_2}\sqrt{|d_K|}$. For the bound, the body $\{x : \sum_v|x_v| \le t\}$ gives an $\alpha \ne 0$ in $\mathcal{O}_K$ with $1 \le |N(\alpha)| \le \frac{n!}{n^n}\left(\frac4\pi\right)^{r_2}\sqrt{|d_K|}$, and an induction on $n$ turns this into the bound. For $n \ge 2$, it gives $|d_K| \ge \frac49\left(\frac{3\pi}{4}\right)^2 = \frac{\pi^2}{4} > 2$. For the finiteness, the bound limits the degree $n$. A body that is large at one place and small at the others gives an $\alpha \in \mathcal{O}_K$ with $K = \mathbb{Q}(\alpha)$ and $|\sigma(\alpha)| \le C(n, N)$ for each embedding $\sigma$. The minimal polynomial of $\alpha$ then has integer coefficients of bounded size, so there are finitely many such polynomials, and each has finitely many roots. $\square$

::: mathlib
`NumberField.abs_discr_ge`, `NumberField.finite_of_discr_bdd` · `Mathlib.NumberTheory.NumberField.Discriminant.Basic`

`abs_discr_ge : 1 < finrank ℚ K → 4 / 9 * (3 * π / 4) ^ finrank ℚ K ≤ |discr K|`, with the corollary `abs_discr_gt_two`. The theorem of Hermite is `finite_of_discr_bdd`, stated for subfields of a field `A` of characteristic $0$.

<?decl NumberField.abs_discr_ge?>
<?decl NumberField.finite_of_discr_bdd?>
:::

The last theorem of this section describes how a prime splits in a ring of integers that is generated by one element, at least near the prime.

**Theorem (Kummer and Dedekind).** Let $R$ be an integrally closed domain, and let $S$ be a Dedekind domain that is an $R$-algebra without $R$-torsion. Let $\alpha \in S$ be integral over $R$, with minimal polynomial $f \in R[X]$, and let $\mathfrak{f} = \{s \in S : sS \subseteq R[\alpha]\}$ be the conductor of $R[\alpha]$. Let $\mathfrak{p} \ne 0$ be a maximal ideal of $R$ with $\mathfrak{p} + (\mathfrak{f} \cap R) = R$, and let $k = R/\mathfrak{p}$. Write
$$\bar f = \bar g_1^{e_1}\cdots\bar g_s^{e_s}$$
in $k[X]$, with distinct monic irreducible $\bar g_i$, and lift each $\bar g_i$ to $g_i \in R[X]$. Then the ideals $\mathfrak{P}_i = \mathfrak{p}S + g_i(\alpha)S$ are distinct prime ideals, $S/\mathfrak{P}_i \cong k[X]/(\bar g_i)$, and
$$\mathfrak{p}S = \mathfrak{P}_1^{e_1}\cdots\mathfrak{P}_s^{e_s}.$$

::: mathlib
`KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map` · `Mathlib.NumberTheory.KummerDedekind`

Mathlib states the factorization as an equality of multisets: `normalizedFactors (I.map (algebraMap R S))` is the image of `normalizedFactors` of $\bar f$ under the bijection of the definition below. The hypothesis on the conductor is `comap (algebraMap R S) (conductor R x) ⊔ I = ⊤`. The isomorphism of Step 1 is `KummerDedekind.quotMapEquivQuotQuotMap`. For the exponents, Mathlib compares the lattices of divisors of $\mathfrak{p}S$ and of $\bar f$, in place of the count of dimensions of Step 3.

<?decl KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map?>
:::

The idea of the proof: near $\mathfrak{p}$ the ring $S$ looks like $R[\alpha] \cong R[X]/(f)$, so $S/\mathfrak{p}S \cong k[X]/(\bar f)$, and the ideals of $k[X]/(\bar f)$ are given by the factors of $\bar f$.

*Proof.* Step 1: $S/\mathfrak{p}S \cong k[X]/(\bar f)$. Choose $c \in \mathfrak{f} \cap R$ with $1 - c \in \mathfrak{p}$. The map $R[\alpha] \to S/\mathfrak{p}S$ is surjective: for $s \in S$, $cs \in R[\alpha]$ and $s - cs = (1 - c)s \in \mathfrak{p}S$. Its kernel is $R[\alpha] \cap \mathfrak{p}S$, and this is $\mathfrak{p}R[\alpha]$. Indeed, let $x = \sum_j p_js_j$ with $p_j \in \mathfrak{p}$ be in $R[\alpha]$. Then $(1 - c)x \in \mathfrak{p}R[\alpha]$, and $cx = \sum_jp_j(cs_j) \in \mathfrak{p}R[\alpha]$ since $cs_j \in R[\alpha]$, so $x = cx + (1 - c)x \in \mathfrak{p}R[\alpha]$. So $S/\mathfrak{p}S \cong R[\alpha]/\mathfrak{p}R[\alpha]$. Since $R$ is integrally closed, $f$ divides each $g \in R[X]$ with $g(\alpha) = 0$ (`minpoly.isIntegrallyClosed_dvd`, a form of Gauss's lemma), so $R[\alpha] \cong R[X]/(f)$. Then $R[\alpha]/\mathfrak{p}R[\alpha] \cong R[X]/(\mathfrak{p}, f) \cong k[X]/(\bar f)$. The isomorphism sends the class of $g(\alpha)$ to the class of $\bar g$.

Step 2: the primes. The prime ideals of $S$ that contain $\mathfrak{p}S$ correspond to the prime ideals of $S/\mathfrak{p}S$, and so to those of $k[X]/(\bar f)$. Since $k[X]$ is a principal ideal domain, these are the ideals $(\bar g_i)/(\bar f)$. The preimage of $(\bar g_i)$ in $S$ is $\mathfrak{p}S + g_i(\alpha)S = \mathfrak{P}_i$. So the $\mathfrak{P}_i$ are distinct prime ideals, they are all the primes of $S$ over $\mathfrak{p}$, and $S/\mathfrak{P}_i \cong k[X]/(\bar g_i)$ is a field of degree $d_i = \deg\bar g_i \ge 1$ over $k$.

Step 3: the exponents. The lifts satisfy $\prod_ig_i^{e_i} = f + h$ with $h \in \mathfrak{p}[X]$. So $\prod_ig_i(\alpha)^{e_i} = h(\alpha) \in \mathfrak{p}S$, and $\prod_i\mathfrak{P}_i^{e_i} \subseteq \mathfrak{p}S + \prod_ig_i(\alpha)^{e_i}S = \mathfrak{p}S$. In the Dedekind domain $S$, an ideal that contains another one divides it, and only the primes over $\mathfrak{p}$ divide $\mathfrak{p}S$. So $\mathfrak{p}S = \prod_i\mathfrak{P}_i^{a_i}$ with $0 \le a_i \le e_i$. Now count dimensions over $k$. By Step 1, $\dim_kS/\mathfrak{p}S = \deg f = \sum_ie_id_i$. By the Chinese remainder theorem, $S/\mathfrak{p}S \cong \prod_iS/\mathfrak{P}_i^{a_i}$. Each quotient $\mathfrak{P}^j/\mathfrak{P}^{j+1}$ is a vector space of dimension $1$ over $S/\mathfrak{P}$ (Volume 10, Chapter 4), so $\dim_kS/\mathfrak{P}_i^{a_i} = a_id_i$. So $\sum_ia_id_i = \sum_ie_id_i$, and with $a_i \le e_i$ and $d_i \ge 1$ this gives $a_i = e_i$ for each $i$. $\square$

The hypothesis on the conductor is needed. It holds for every $\mathfrak{p}$ when $S = R[\alpha]$, and for $R = \mathbb{Z}$ it holds when $p$ does not divide the index $[S : \mathbb{Z}[\alpha]]$, because this index is in $\mathfrak{f}$. The counterexample below shows what goes wrong without it. Section 7 gives the form of the theorem for number fields, with the ramification indices and the inertia degrees.

**Definition (The Kummer-Dedekind correspondence).** Under the hypotheses of the theorem, the correspondence $\mathfrak{P}_i \mapsto \bar g_i$ is a bijection from the set of prime factors of $\mathfrak{p}S$ to the set of monic irreducible factors of $\bar f$. It keeps the multiplicities, and it describes the residue fields: $S/\mathfrak{P}_i \cong k[X]/(\bar g_i)$.

::: mathlib
`KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk` · `Mathlib.NumberTheory.KummerDedekind`

The bijection is an `Equiv` between the subtypes of the members of the two multisets `normalizedFactors`. Its inverse is explicit by the next corollary.

<?decl KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk?>
:::

**Corollary.** Let $g \in R[X]$ be a lift of a monic irreducible factor $\bar g$ of $\bar f$. Then the prime factor of $\mathfrak{p}S$ that corresponds to $\bar g$ is $\mathfrak{p}S + g(\alpha)S$. If $\bar f$ is irreducible, then $\mathfrak{p}S$ is a prime ideal.

*Proof.* The first statement is Step 2 of the proof. It does not depend on the lift, because two lifts differ by an element of $\mathfrak{p}[X]$, which sends $\alpha$ into $\mathfrak{p}S$. If $\bar f$ is irreducible, then $s = 1$ and $e_1 = 1$, so $\mathfrak{p}S = \mathfrak{P}_1$ is prime. $\square$

::: mathlib
`KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span` · `Mathlib.NumberTheory.KummerDedekind`

The first statement, with the ideal written as `span (I.map (algebraMap R S) ∪ {aeval x Q})`. The second statement is `KummerDedekind.Ideal.irreducible_map_of_irreducible_minpoly`, which concludes `Irreducible (I.map (algebraMap R S))`. In a Dedekind domain, a nonzero ideal is irreducible exactly when it is prime.

<?decl KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span?>
<?decl KummerDedekind.Ideal.irreducible_map_of_irreducible_minpoly?>
:::

### Examples

**Example (The Gaussian integers).** For $d = -1 \equiv 3 \pmod 4$, $\mathcal{O}_K = \mathbb{Z}[i]$ and $d_K = -4$. The norm $a^2 + b^2$ is the one of Volume 6, Chapter 6, and the units are the four elements of norm $1$: $\pm1, \pm i$.

**Example (The golden ratio).** For $d = 5 \equiv 1 \pmod 4$, $\mathcal{O}_K = \mathbb{Z}[\varphi]$ with $\varphi = \frac{1 + \sqrt5}{2}$, a root of $X^2 - X - 1$, and $d_K = 5$. The element $\varphi$ has norm $\frac{1 - 5}{4} = -1$, so it is a unit, with inverse $\varphi - 1$.

**Example (Eisenstein integers).** For $d = -3 \equiv 1 \pmod 4$, $\mathcal{O}_K = \mathbb{Z}[\omega]$ with $\omega = \frac{-1 + \sqrt{-3}}{2}$ a primitive cube root of unity, and $d_K = -3$. This ring is used in the proof of Fermat's last theorem for $n = 3$ (Chapter 4).

**Example (Primes in the Gaussian integers).** Take $R = \mathbb{Z}$, $S = \mathbb{Z}[i]$, $\alpha = i$ and $f = X^2 + 1$, so $S = R[\alpha]$ and the hypothesis holds for each $p$. Modulo $5$, $X^2 + 1 = (X - 2)(X + 2)$, so $5\mathbb{Z}[i] = (5, i - 2)(5, i + 2)$. Since $(i - 2)(i + 2) = -5$, these ideals are $(i - 2)$ and $(i + 2)$. Modulo $3$, $X^2 + 1$ has no root, so it is irreducible, and $3\mathbb{Z}[i]$ is prime with residue field $\mathbb{F}_9$. Modulo $2$, $X^2 + 1 = (X + 1)^2$, so $2\mathbb{Z}[i] = (2, i + 1)^2 = (1 + i)^2$.

**Counterexample (A ring that is too small).** For $d = 5$, the ring $\mathbb{Z}[\sqrt5]$ is not integrally closed: $\varphi$ is integral but not in $\mathbb{Z}[\sqrt5]$. The ring $\mathbb{Z}[\sqrt5]$ has discriminant $20 = 2^2 \cdot 5$, and the index $[\mathbb{Z}[\varphi] : \mathbb{Z}[\sqrt5]] = 2$ is the square root of $20/5$. So the theorem of Kummer and Dedekind does not apply to $\alpha = \sqrt5$ and $p = 2$. Indeed, $X^2 - 5 \equiv (X + 1)^2 \pmod 2$ suggests that $2$ ramifies, but with $\alpha = \varphi$ the polynomial $X^2 - X - 1$ is irreducible modulo $2$, so $2$ is prime in $\mathcal{O}_K$.

### The library around it

The cyclotomic fields have their own files: `Mathlib.NumberTheory.NumberField.Cyclotomic.Basic` proves that $\mathcal{O}_K = \mathbb{Z}[\zeta_{p^k}]$ for $K = \mathbb{Q}(\zeta_{p^k})$, and computes the discriminant, for example `IsCyclotomicExtension.Rat.discr_prime`: $d_K = (-1)^{(p-1)/2}p^{p-2}$ for $K = \mathbb{Q}(\zeta_p)$. The general theory of Dedekind domains and of the ideal norm `Ideal.absNorm` is in `Mathlib.RingTheory`.

The module `Mathlib.NumberTheory.FundamentalDiscriminant` defines `Int.IsFundamentalDiscr D`, the fundamental discriminants, which for $D \neq 1$ are the discriminants of the quadratic fields: by `Int.isFundamentalDiscr_iff_squarefree`, $D$ is fundamental when $D \equiv 1 \pmod 4$ and $D$ is squarefree, or $D = 4m$ with $m$ squarefree and $m \equiv 2, 3 \pmod 4$, and `Int.isFundamentalDiscr_four_mul`, `Int.isFundamentalDiscr_four_mul_add_one` and `Int.isFundamentalDiscr_iff_forall_prime` are other forms of this test.

The module `Mathlib.NumberTheory.KummerDedekind` gives the factorization of a prime in a monogenic part of the ring of integers: for $\mathcal{O}_K \supseteq \mathbb{Z}[\alpha]$ and a prime $p$ prime to the conductor of $\mathbb{Z}[\alpha]$, `KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk` matches the prime factors of $p\mathcal{O}_K$ with the irreducible factors of the minimal polynomial of $\alpha$ modulo $p$, `KummerDedekind.emultiplicity_factors_map_eq_emultiplicity` says that the exponents agree, and `KummerDedekind.quotMapEquivQuotQuotMap` is the isomorphism $\mathcal{O}_K/p\mathcal{O}_K \cong \mathbb{F}_p[X]/(\bar{f})$ behind it; Section 7 applies this to number fields.

Common errors of a learner:

- `𝓞 K` is a separate type. To use an element `x : 𝓞 K` in `K`, write `(x : K)`, which is `algebraMap (𝓞 K) K x`.
- `NumberField.discr K` is an integer that depends on `K` only; `Algebra.discr ℤ b` depends on the family `b`, and is the discriminant of the field only when `b` is a basis of `𝓞 K`.
- `Algebra.norm ℚ` lands in `ℚ`, and `RingOfIntegers.norm ℚ` lands in `𝓞 ℚ`. Use `Rat.ringOfIntegersEquiv` to pass to `ℤ`.

### Exercises

1. (A) Find the ring of integers and the discriminant of $\mathbb{Q}(\sqrt{-5})$, $\mathbb{Q}(\sqrt{-7})$ and $\mathbb{Q}(\sqrt{12})$.
2. (A) Show that $1 + \sqrt2$ is a unit of $\mathbb{Z}[\sqrt2]$ and find its inverse.
3. (A) Show that $\frac{1 + \sqrt{-7}}{2}$ is integral, and find its minimal polynomial.
4. (B) Show that for $d < 0$ squarefree the units of $\mathcal{O}_K$, $K = \mathbb{Q}(\sqrt d)$, are $\pm1$, except for $d = -1$ (four units) and $d = -3$ (six units).
5. (B) Show that $\mathbb{Z}[\sqrt{-3}]$ is not a UFD: $4 = 2 \cdot 2 = (1 + \sqrt{-3})(1 - \sqrt{-3})$. Explain why this does not contradict unique factorization in $\mathbb{Z}[\omega]$.
6. (B) Show that $\mathcal{O}_K \cap \mathbb{Q} = \mathbb{Z}$ for every number field $K$.
7. (C) Let $K$ be a number field of degree $n$ and $\alpha \in \mathcal{O}_K$ with $K = \mathbb{Q}(\alpha)$. Show that $\operatorname{disc}(1, \alpha, \dots, \alpha^{n-1}) = [\mathcal{O}_K : \mathbb{Z}[\alpha]]^2\,d_K$.
8. (A) Let $K = \mathbb{Q}(\sqrt{-7})$ and $\alpha = \frac{1 + \sqrt{-7}}{2}$, with minimal polynomial $X^2 - X + 2$. Use the theorem of Kummer and Dedekind to factor $2$, $3$, $7$ and $11$ in $\mathcal{O}_K = \mathbb{Z}[\alpha]$.
9. (B) Let $R = \mathbb{Z}$ and $S = \mathcal{O}_K$. Show that the index $m = [\mathcal{O}_K : \mathbb{Z}[\alpha]]$ is in the conductor $\mathfrak{f}$, and deduce that the hypothesis of the theorem holds for each prime $p \nmid m$.

### Notes and history

Gauss studied $\mathbb{Z}[i]$ and binary quadratic forms. Kummer worked with the cyclotomic integers in the 1840s and introduced ideal numbers to restore unique factorization. Dedekind gave the definition of the ring of integers and of ideals in his supplements to Dirichlet's lectures from 1871 on. Minkowski proved the lower bound for the discriminant in 1891, and Hermite proved the finiteness for bounded discriminant. A reference is Marcus, *Number Fields*, Chapters 2 and 5, and Neukirch, *Algebraic Number Theory*, Chapter I.

### Reference

<?reference?>

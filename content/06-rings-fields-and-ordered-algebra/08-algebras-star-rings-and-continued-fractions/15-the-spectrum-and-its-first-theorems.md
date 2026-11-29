---
title: The spectrum and its first theorems
kind: theory
modules:
  - Mathlib.Algebra.Algebra.Spectrum.Basic
  - Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
  - Mathlib.Algebra.Algebra.Spectrum.Pi
explains:
  E3: [spectrum, spectrum.unit_mem_mul_comm]
  E2: [spectrum.scalar_eq, spectrum.unit_smul_eq_smul, spectrum.smul_eq_smul, spectrum.preimage_units_mul_comm, Prod.spectrum_eq, PreQuasiregular, Unitization.unitsFstOne, Unitization.unitsFstOne_mulEquiv_quasiregular, Unitization.isQuasiregular_inr_iff, quasispectrum_eq_spectrum_union_zero, Prod.quasispectrum_eq, Pi.quasispectrum_eq]
  E1: auto
lower:
  spectrum.scalar_eq: "a first property of the definition spectrum, its value at a scalar over a field"
  spectrum.unit_smul_eq_smul: "a first property of the definition spectrum, the rule for the product with a unit scalar"
  spectrum.smul_eq_smul: "the form of spectrum.unit_smul_eq_smul over a field, with the extra case of the scalar 0"
  spectrum.preimage_units_mul_comm: "the set form of spectrum.unit_mem_mul_comm, as preimages under Units.val"
  Prod.spectrum_eq: "the case of two factors of Pi.spectrum_eq, proved from Prod.isUnit_iff"
  PreQuasiregular: "a type synonym that carries the circle product, used only to define IsQuasiregular"
  Unitization.unitsFstOne: "the subgroup of units that states Unitization.unitsFstOne_mulEquiv_quasiregular"
  Unitization.unitsFstOne_mulEquiv_quasiregular: "the group form of the identity behind isQuasiregular_iff_isUnit, for the unitization"
  Unitization.isQuasiregular_inr_iff: "a step of the proof of Unitization.quasispectrum_eq_spectrum_inr"
  quasispectrum_eq_spectrum_union_zero: "the case of a semifield of quasispectrum_eq_spectrum_union"
  Prod.quasispectrum_eq: "the form of Prod.spectrum_eq for the quasispectrum, proved from isQuasiregular_prod_iff"
  Pi.quasispectrum_eq: "the form of Pi.spectrum_eq for the quasispectrum, proved from isQuasiregular_pi_iff"
families: []
requires: [V06.C01, V06.C03, V05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The spectrum and its first theorems

### Overview

Section 12 lists the library of the spectrum and of the quasispectrum. This section proves the first theorems of the theory in full. The spectrum of an element $a$ of an algebra is the set of the scalars $r$ such that $r - a$ has no inverse. For a square matrix over a field it is the set of eigenvalues. For an operator on an infinite-dimensional space it can be larger, and Volume 16 studies it with analysis. The theorems here need no topology.

The first group of results computes the spectrum of a scalar, of a scalar multiple and of an element of a product. The main theorem is Jacobson's lemma: $1 - ab$ is invertible exactly when $1 - ba$ is invertible. Its consequence is that $ab$ and $ba$ have the same spectral values that are units of the scalar ring. The last group of results is about algebras with no unit. There the spectrum is replaced by the quasispectrum, which is defined with the circle product $x \circ y = x + y + xy$. The unitization of Section 14 connects the two notions.

In this section $R$ is a commutative semiring and $A$ is a ring with an $R$-algebra structure. For $r \in R$, the element $r \cdot 1$ of $A$ is the image of $r$ under the structure map.

### Definitions

**Definition (Spectrum).** Let $a \in A$. The resolvent set of $a$ is the set $\rho(a)$ of the $r \in R$ such that $r \cdot 1 - a$ is a unit of $A$. The spectrum of $a$ is its complement,
$$\sigma(a) = \{ r \in R : r \cdot 1 - a \text{ is not a unit of } A \}.$$

The spectrum generalizes the eigenvalues of a matrix. If $A$ is the algebra of $n \times n$ matrices over a field $K$, then $r \cdot 1 - a$ is invertible exactly when it has a zero kernel, so $\sigma(a)$ is the set of eigenvalues of $a$. The definition uses only the units of $A$, so it makes sense in every algebra. The first properties are the following.

1. $0 \in \sigma(a)$ exactly when $a$ is not a unit, since $0 \cdot 1 - a = -a$.
2. $\sigma(a + s \cdot 1) = \sigma(a) + s$ for $s$ in a commutative ring $R$, since $(r + s) \cdot 1 - (a + s \cdot 1) = r \cdot 1 - a$.
3. If $A = 0$, then each element is a unit, so $\sigma(a) = \emptyset$.
4. The spectrum depends on $R$. Over $\mathbb{R}$, the rotation matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ has the empty spectrum, and over $\mathbb{C}$ its spectrum is $\{i, -i\}$.

The propositions below give the value at a scalar and the rule for a scalar multiple.

::: mathlib
`spectrum` · `Mathlib.Algebra.Algebra.Spectrum.Basic`

Mathlib defines `spectrum R a` as the complement of `resolventSet R a`, and `spectrum.mem_iff` states $r \in \sigma(a) \iff \neg \operatorname{IsUnit}(\operatorname{algebraMap}(r) - a)$. The ring $R$ is an explicit argument, because the spectrum over $\mathbb{R}$ and over $\mathbb{C}$ are different sets. The type needs `Ring A`, since the definition subtracts.

<?decl spectrum?>
:::

**Definition (The circle monoid).** Let $A$ be a non-unital ring. On the set $A$, define the circle product $x \circ y = y + x + xy$. With the neutral element $0$ this is a monoid. An element $x$ is quasiregular if it is a unit of this monoid: there is $y$ with $x \circ y = 0$ and $y \circ x = 0$.

The circle monoid replaces the multiplicative monoid when $A$ has no unit. If $A$ has a unit, then $1 + x \circ y = (1 + x)(1 + y)$, so $x \mapsto 1 + x$ turns the circle product into the product. Associativity follows from this identity in the unitization of Section 14, or by a direct expansion: both $(x \circ y) \circ z$ and $x \circ (y \circ z)$ are $x + y + z + xy + xz + yz + xyz$.

::: mathlib
`PreQuasiregular` · `Mathlib.Algebra.Algebra.Spectrum.Quasispectrum`

`PreQuasiregular A` is a copy of $A$ whose `Monoid` instance is the circle product, with the identity $0$. The predicate `IsQuasiregular x` says that the copy of $x$ is a unit of this monoid, and `isQuasiregular_iff` states it with an element $y$.

<?decl PreQuasiregular?>
:::

**Definition (Units with scalar part 1).** Let $A$ be a non-unital $R$-algebra. The set of the units $(r, x)$ of the unitization $R \oplus A$ with $r = 1$ is a subgroup of the group of units.

It is a subgroup because the map $\pi : R \oplus A \to R$, $(r, x) \mapsto r$, is a ring map. So the product of two units with $r = 1$ has $r = 1$, and the inverse $u^{-1}$ of such a unit $u$ has $\pi(u^{-1}) = \pi(u)^{-1} = 1$.

::: mathlib
`Unitization.unitsFstOne` · `Mathlib.Algebra.Algebra.Spectrum.Quasispectrum`

`Unitization.unitsFstOne R A` is a `Subgroup` of `(Unitization R A)ˣ`, and `Unitization.mem_unitsFstOne` gives the condition on the first component.

<?decl Unitization.unitsFstOne?>
:::

**Definition (Units of the unitization and quasiregular elements).** The map $(1, x) \mapsto x$ is an isomorphism of groups from the units of $R \oplus A$ with scalar part $1$ to the quasiregular elements of $A$ with the circle product.

The map exists because $(1, x)(1, y) = (1, y + x + xy) = (1, x \circ y)$. So $(1, x)$ has the inverse $(1, y)$ exactly when $y$ is a circle inverse of $x$. The same identity says that the map is multiplicative.

::: mathlib
`Unitization.unitsFstOne_mulEquiv_quasiregular` · `Mathlib.Algebra.Algebra.Spectrum.Quasispectrum`

The map is a `MulEquiv` from `Unitization.unitsFstOne R A` to `(PreQuasiregular A)ˣ`. A consequence is `isQuasiregular_iff_isUnit'`: $x$ is quasiregular exactly when $1 + x$ is a unit of the unitization.

<?decl Unitization.unitsFstOne_mulEquiv_quasiregular?>
:::

Recall from Section 12 the quasispectrum of an element $a$ of a non-unital $R$-algebra:
$$\sigma'(a) = \{ r \in R : r \text{ is not a unit, or } r \text{ is a unit and } -r^{-1} a \text{ is not quasiregular} \}.$$
For a unit $r$ of $R$ in a unital algebra, $1 + (-r^{-1}a) = r^{-1}(r \cdot 1 - a)$, so $-r^{-1}a$ is quasiregular exactly when $r \cdot 1 - a$ is a unit. So the quasispectrum is the spectrum with the non-units of $R$ added. This is `quasispectrum_eq_spectrum_union`.

### Theorems and proofs

#### Scalars and scalar multiples

**Proposition (Spectrum of a scalar).** Let $K$ be a field and let $A$ be a nonzero $K$-algebra. For each $k \in K$, $\sigma(k \cdot 1) = \{k\}$.

*Proof.* For $r \in K$, $r \cdot 1 - k \cdot 1 = (r - k) \cdot 1$. If $r \neq k$, then $r - k$ has an inverse in $K$, so $(r - k) \cdot 1$ has the inverse $(r - k)^{-1} \cdot 1$. If $r = k$, the element is $0$, and $0$ is not a unit because $A$ is not the zero ring. $\square$

::: mathlib
`spectrum.scalar_eq` · `Mathlib.Algebra.Algebra.Spectrum.Basic`

The statement is `spectrum 𝕜 (algebraMap 𝕜 A k) = {k}`, with the hypothesis `Nontrivial A`. The cases $k = 0$ and $k = 1$ are `spectrum.zero_eq` and `spectrum.one_eq`.

<?decl spectrum.scalar_eq?>
:::

**Proposition (Unit scalar multiples).** Let $u$ be a unit of $R$ and let $a \in A$. Then $\sigma(u a) = u \, \sigma(a)$.

*Proof.* For $r \in R$, $r \cdot 1 - u a = u \, (u^{-1} r \cdot 1 - a)$. The element $u \cdot 1$ is a unit of $A$, so the left side is a unit exactly when $u^{-1} r \cdot 1 - a$ is a unit. So $r \in \sigma(ua)$ exactly when $u^{-1} r \in \sigma(a)$, that is, when $r \in u \, \sigma(a)$. $\square$

::: mathlib
`spectrum.unit_smul_eq_smul` · `Mathlib.Algebra.Algebra.Spectrum.Basic`

The statement is `spectrum R (r • a) = r • spectrum R a` for `r : Rˣ`, with the pointwise action of $R^\times$ on sets.

<?decl spectrum.unit_smul_eq_smul?>
:::

**Corollary (Scalar multiples over a field).** Let $K$ be a field, let $A$ be a nonzero $K$-algebra and let $a \in A$ with $\sigma(a) \neq \emptyset$. Then $\sigma(k a) = k \, \sigma(a)$ for each $k \in K$.

*Proof.* If $k \neq 0$, then $k$ is a unit, and the proposition applies. If $k = 0$, then $\sigma(0 \cdot a) = \sigma(0 \cdot 1) = \{0\}$ by the spectrum of a scalar. Since $\sigma(a)$ is not empty, $0 \cdot \sigma(a) = \{0\}$ too. $\square$

The hypothesis $\sigma(a) \neq \emptyset$ is needed for $k = 0$: if $\sigma(a) = \emptyset$, then $0 \cdot \sigma(a) = \emptyset$ but $\sigma(0) = \{0\}$. Over $\mathbb{R}$ the rotation matrix of the definition is such an element.

::: mathlib
`spectrum.smul_eq_smul` · `Mathlib.Algebra.Algebra.Spectrum.Basic`

The hypotheses are `Field 𝕜`, `Nontrivial A` and `(spectrum 𝕜 a).Nonempty`. Over $\mathbb{C}$ the last hypothesis holds in each nonzero complex Banach algebra, by a theorem of analysis.

<?decl spectrum.smul_eq_smul?>
:::

#### Jacobson's lemma

The spectra of $ab$ and $ba$ are closely related, also when $ab \neq ba$. The key is a lemma on $1 - ab$ and $1 - ba$.

**Lemma (Jacobson).** Let $A$ be a ring and let $a, b \in A$. Then $1 - ab$ is a unit exactly when $1 - ba$ is a unit. If $c$ is the inverse of $1 - ab$, then $1 + bca$ is the inverse of $1 - ba$.

*Proof.* Let $c$ satisfy $(1 - ab)c = 1$ and $c(1 - ab) = 1$. Then $c - abc = 1$ and $c - cab = 1$. Compute
$$(1 - ba)(1 + bca) = 1 - ba + bca - babca = 1 - ba + b(c - abc)a = 1 - ba + ba = 1.$$
In the same way,
$$(1 + bca)(1 - ba) = 1 - ba + bca - bcaba = 1 - ba + b(c - cab)a = 1 - ba + ba = 1.$$
So $1 - ba$ is a unit. The converse follows if the roles of $a$ and $b$ change. $\square$

The formula comes from the formal series $(1 - ba)^{-1} = 1 + b(1 + ab + abab + \cdots)a$, but the proof only checks the result.

**Theorem (Spectrum of $ab$ and $ba$).** Let $a, b \in A$ and let $r$ be a unit of $R$. Then $r \in \sigma(ab)$ exactly when $r \in \sigma(ba)$.

*Proof.* Since $r$ is a unit, $r \cdot 1$ is a unit of $A$, and
$$r \cdot 1 - ab = r \, (1 - (r^{-1} a) b), \qquad r \cdot 1 - ba = r \, (1 - b (r^{-1} a)).$$
The second equality uses $b(r^{-1}a) = r^{-1}(ba)$, which holds in an algebra. So $r \cdot 1 - ab$ is a unit exactly when $1 - (r^{-1}a) b$ is a unit. By Jacobson's lemma for the elements $r^{-1} a$ and $b$, this holds exactly when $1 - b (r^{-1} a)$ is a unit, that is, when $r \cdot 1 - ba$ is a unit. So $r \notin \sigma(ab)$ exactly when $r \notin \sigma(ba)$. $\square$

Over a field each $r \neq 0$ is a unit, so $\sigma(ab)$ and $\sigma(ba)$ agree outside $0$. The value $0$ can be different: the second example below shows it.

::: mathlib
`spectrum.unit_mem_mul_comm` · `Mathlib.Algebra.Algebra.Spectrum.Basic`

The statement is `↑r ∈ spectrum R (a * b) ↔ ↑r ∈ spectrum R (b * a)` for `r : Rˣ`. The field form, with $\sigma(ab) \setminus \{0\} = \sigma(ba) \setminus \{0\}$, is `spectrum.nonzero_mul_comm` in Section 12.

<?decl spectrum.unit_mem_mul_comm?>
:::

**Corollary.** The sets $\{u \in R^\times : u \in \sigma(ab)\}$ and $\{u \in R^\times : u \in \sigma(ba)\}$ are equal.

*Proof.* This is the theorem for each unit $u$. $\square$

::: mathlib
`spectrum.preimage_units_mul_comm` · `Mathlib.Algebra.Algebra.Spectrum.Basic`

The statement is `Units.val ⁻¹' spectrum R (a * b) = Units.val ⁻¹' spectrum R (b * a)`, an equality of sets of units of $R$.

<?decl spectrum.preimage_units_mul_comm?>
:::

#### Products

**Proposition (Spectrum in a product).** Let $A$ and $B$ be $R$-algebras, $a \in A$ and $b \in B$. Then $\sigma((a, b)) = \sigma(a) \cup \sigma(b)$ in $A \times B$.

*Proof.* An element $(x, y)$ of $A \times B$ is a unit exactly when $x$ and $y$ are units, since the product is computed in each component. Apply this to $r \cdot 1 - (a, b) = (r \cdot 1 - a, \ r \cdot 1 - b)$. It fails to be a unit exactly when $r \cdot 1 - a$ or $r \cdot 1 - b$ fails to be a unit, that is, when $r \in \sigma(a) \cup \sigma(b)$. $\square$

::: mathlib
`Prod.spectrum_eq` · `Mathlib.Algebra.Algebra.Spectrum.Pi`

The proof uses `Prod.isUnit_iff`. The form for a family of algebras is `Pi.spectrum_eq` of Section 12.

<?decl Prod.spectrum_eq?>
:::

#### The quasispectrum

**Proposition (Quasiregular elements of the unitization).** Let $A$ be a non-unital $R$-algebra and let $a \in A$. Then $a$ is quasiregular in $A$ exactly when $\iota(a) = (0, a)$ is quasiregular in $R \oplus A$.

*Proof.* The map $\iota$ preserves sums and products, so it preserves the circle product. A circle inverse $y$ of $a$ gives the circle inverse $\iota(y)$ of $\iota(a)$. Conversely, let $(s, y)$ be a circle inverse of $(0, a)$. The first component of $(0, a) \circ (s, y) = (s, y) + (0, a) + (0, a)(s, y)$ is $s + 0 + 0 \cdot s = s$, and it must be $0$. So the inverse is $\iota(y)$, and $\iota(a \circ y) = \iota(a) \circ \iota(y) = 0$ gives $a \circ y = 0$, since $\iota$ is injective. In the same way $y \circ a = 0$. $\square$

::: mathlib
`Unitization.isQuasiregular_inr_iff` · `Mathlib.Algebra.Algebra.Spectrum.Quasispectrum`

The statement is `IsQuasiregular ↑a ↔ IsQuasiregular a`, for a non-unital ring $A$. It is the main step of `Unitization.quasispectrum_eq_spectrum_inr` in Section 12.

<?decl Unitization.isQuasiregular_inr_iff?>
:::

**Proposition (Quasispectrum in a unital algebra).** Let $R$ be a semifield, for example a field, and let $A$ be a unital $R$-algebra. Then $\sigma'(a) = \sigma(a) \cup \{0\}$ for each $a \in A$.

*Proof.* The element $0$ is not a unit of $R$, so $0 \in \sigma'(a)$ by the definition. Let $r \neq 0$. Then $r$ is a unit, and by the computation after the definition of $\sigma'$, $-r^{-1}a$ is quasiregular exactly when $r \cdot 1 - a$ is a unit. So $r \in \sigma'(a)$ exactly when $r \in \sigma(a)$. $\square$

::: mathlib
`quasispectrum_eq_spectrum_union_zero` · `Mathlib.Algebra.Algebra.Spectrum.Quasispectrum`

The hypothesis is `Semifield R`, so that the non-units of $R$ are exactly $\{0\}$. Over a commutative semiring the general form is `quasispectrum_eq_spectrum_union`.

<?decl quasispectrum_eq_spectrum_union_zero?>
:::

**Proposition (Quasispectrum in a product).** Let $A$ and $B$ be non-unital $R$-algebras. Then $\sigma'((a, b)) = \sigma'(a) \cup \sigma'(b)$. For a nonempty family $(A_i)_{i \in I}$, $\sigma'((a_i)_i) = \bigcup_i \sigma'(a_i)$.

*Proof.* The circle product of $A \times B$ is computed in each component, so $(x, y)$ is quasiregular exactly when $x$ and $y$ are quasiregular. For a unit $r$, apply this to $-r^{-1}(a, b)$. A non-unit $r$ is in all three sets. For a family the same argument works, and a non-unit $r$ is in the union because $I$ is not empty. $\square$

The hypothesis $I \neq \emptyset$ is needed. For $I = \emptyset$ the product is the zero ring, and the union is empty. But $0 \in \sigma'(0)$ when $R$ is a nonzero ring, because $0$ is not a unit of $R$.

::: mathlib
`Prod.quasispectrum_eq` · `Mathlib.Algebra.Algebra.Spectrum.Pi`

The proof uses `isQuasiregular_prod_iff`.

<?decl Prod.quasispectrum_eq?>
:::

::: mathlib
`Pi.quasispectrum_eq` · `Mathlib.Algebra.Algebra.Spectrum.Pi`

The hypothesis `Nonempty ι` is the condition $I \neq \emptyset$, and the proof uses `isQuasiregular_pi_iff`.

<?decl Pi.quasispectrum_eq?>
:::

### Examples

**Example (A diagonal element).** Let $A = \mathbb{Q} \times \mathbb{Q}$ and $a = (1, 2)$. In each factor the element is a scalar, so the spectrum of a scalar and the spectrum in a product give $\sigma(a) = \{1\} \cup \{2\} = \{1, 2\}$. Directly, $r - (1, 2) = (r - 1, r - 2)$ is a unit exactly when $r \neq 1$ and $r \neq 2$. The rule for scalar multiples gives $\sigma(3a) = \{3, 6\}$, and $3a = (3, 6)$ confirms it.

**Example (The shift operators).** Let $V$ be the $\mathbb{Q}$-vector space of the sequences $(x_0, x_1, \dots)$ of rational numbers, and let $A$ be the algebra of linear maps $V \to V$. Let $S(x_0, x_1, \dots) = (0, x_0, x_1, \dots)$ and $T(x_0, x_1, \dots) = (x_1, x_2, \dots)$. Then $TS = 1$, so $\sigma(TS) = \{1\}$. The map $P = ST$ is $(x_0, x_1, \dots) \mapsto (0, x_1, x_2, \dots)$, and $P^2 = P$. If $r \notin \{0, 1\}$, then $(r - P)(1 + \frac{1}{r - 1} P) = r$, and the two factors commute, so $r - P$ is a unit. The map $P$ sends $(1, 0, 0, \dots)$ to $0$, and $1 - P$ sends $(0, 1, 0, \dots)$ to $0$. So $\sigma(ST) = \{0, 1\}$. The two spectra agree at the unit $1$, as Jacobson's lemma says, and they differ at $0$.

**Example (A zero product).** Let $A$ be the strictly upper triangular $2 \times 2$ matrices over $\mathbb{Q}$. The product of two such matrices is $0$, so $A$ is a non-unital algebra. Each $x \in A$ has the circle inverse $-x$, since $x \circ (-x) = -x + x - x^2 = 0$. So for $r \neq 0$ the element $-r^{-1}a$ is quasiregular, and $r \notin \sigma'(a)$. Since $0$ is not a unit of $\mathbb{Q}$, $\sigma'(a) = \{0\}$ for each $a \in A$.

**Counterexample (Scalars that are not a field).** Let $R = \mathbb{Z}$, $A = \mathbb{Q}$ and $a = 2$. Then $\sigma_{\mathbb{Z}}(2) = \{2\}$, but the quasispectrum adds all the non-units of $\mathbb{Z}$, so $\sigma'_{\mathbb{Z}}(2) = \mathbb{Z} \setminus \{1, -1\}$. So the form $\sigma(a) \cup \{0\}$ needs a semifield.

### The library around it

- `resolventSet`: the set $\rho(a)$, whose complement is `spectrum`.
- `spectrum.zero_mem_iff`: $0 \in \sigma(a)$ exactly when $a$ is not a unit.
- `spectrum.of_subsingleton`: in the zero algebra the spectrum is empty.
- `isQuasiregular_iff_isUnit`: in a unital ring, $x$ is quasiregular exactly when $1 + x$ is a unit.
- `quasispectrum.zero_mem`: over a semifield, $0 \in \sigma'(a)$.
- `Unitization.spectrum_eq_vadd_quasispectrum`: the spectrum of $(r, a)$ in the unitization is $r + \sigma'(a)$.

### Exercises

1. (A) Compute $\sigma((3, -1))$ and $\sigma(5 \cdot (3, -1))$ in $\mathbb{Q} \times \mathbb{Q}$.
2. (A) Show that $\sigma(u a u^{-1}) = \sigma(a)$ for a unit $u$ of $A$.
3. (B) Let $a^n = 0$ in a nonzero algebra over a field. Show that $1 - a$ has the inverse $1 + a + \cdots + a^{n-1}$, and conclude that $\sigma(a) = \{0\}$.
4. (B) Let $ab = 1$ in a nonzero ring. Use Jacobson's lemma to show that $1 - ba$ is not a unit.
5. (B) Let $P$ be an idempotent of an algebra over a field, with $P \neq 0$ and $P \neq 1$. Prove that $\sigma(P) = \{0, 1\}$.
6. (C) Let $A$ be a non-unital $K$-algebra with the zero product, over a field $K$. Show that $(t, x)$ is a unit of $K \oplus A$ exactly when $t \neq 0$, and compute $\sigma((r, a))$.

### Notes and history

The lemma on $1 - ab$ and $1 - ba$ carries the name of Nathan Jacobson in many textbooks. The circle product comes from the theory of the Jacobson radical, the largest ideal whose elements are all quasiregular.

### Reference

<?reference?>

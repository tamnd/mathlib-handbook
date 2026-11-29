---
title: The field of complex numbers
kind: theory
modules:
  - Mathlib.Basic.Complex.Basic
explains:
  E3: [Complex, Complex.instField]
  E2: [Complex.commRing, Complex.normSq_eq_zero, Complex.ofReal, Complex.equivRealProd]
  E1: auto
families: []
requires: [V02.C05, V02.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The field of complex numbers

### Overview

The equation $x^2 = -1$ has no solution in $\mathbb{R}$, because a square of a real number is not negative. The complex numbers add a solution $i$. This section builds $\mathbb{C}$ as the set of pairs of real numbers, defines the sum and the product, and proves that $\mathbb{C}$ is a field that contains $\mathbb{R}$. The key step is the inverse: for $z = (a, b) \neq 0$, the real number $a^2 + b^2$ is positive, and division by it gives $z^{-1}$.

The section uses the field $\mathbb{R}$ and its order from Chapter 7, and the casts of Chapter 5. Section 1 of this chapter shows the library around the construction: the projections, the conjugation, the squared norm and the lemmas on finite sums.

### Definitions

**Definition (Complex numbers).** A complex number is a pair $z = (a, b)$ of real numbers. The number $a = \operatorname{re} z$ is the real part, and $b = \operatorname{im} z$ is the imaginary part. Two complex numbers are equal if and only if they have the same real parts and the same imaginary parts. The set of complex numbers is $\mathbb{C}$.

As a set, $\mathbb{C}$ is the plane $\mathbb{R} \times \mathbb{R}$. The new content is the product below. The real number $x$ gives the complex number $(x, 0)$, and the map $x \mapsto (x, 0)$ is injective, because equal pairs have equal first entries.

::: mathlib
`Complex` · `Mathlib.Basic.Complex.Basic`

`Complex` is a structure with the two fields `Complex.re` and `Complex.im` of type `ℝ`, and `ℂ` is its notation. The constructor `Complex.mk` makes `⟨a, b⟩ : ℂ`. The extensionality lemma `Complex.ext` is the rule of equality of the definition, and `Complex.equivRealProd` is the bijection with `ℝ × ℝ`. The cast from `ℝ` is `Complex.ofReal`.

<?decl Complex?>
:::

**Definition (Sum and product).** For $z = (a, b)$ and $w = (c, d)$ put
$$z + w = (a + c, \; b + d), \qquad z w = (ac - bd, \; ad + bc).$$
Put $0 = (0, 0)$, $1 = (1, 0)$, $-z = (-a, -b)$ and $i = (0, 1)$.

The product rule comes from the wish $i^2 = -1$: expand $(a + b i)(c + d i)$ and replace $i^2$ by $-1$. Then $i \cdot i = (0 \cdot 0 - 1 \cdot 1, \; 0 \cdot 1 + 1 \cdot 0) = (-1, 0)$, which is $-1$. Also $(x, 0) + (y, 0) = (x + y, 0)$ and $(x, 0)(y, 0) = (xy, 0)$, so the operations extend those of $\mathbb{R}$. For a real $x$, $(x, 0)(c, d) = (xc, xd)$, and so $(a, b) = (a, 0) + (b, 0) \cdot i$. This is the usual form $a + bi$.

**Definition (Conjugate and squared norm).** For $z = (a, b)$, the conjugate is $\bar z = (a, -b)$, and the squared norm is the real number $\operatorname{normSq}(z) = a^2 + b^2$.

The two are connected by $z \bar z = (a^2 + b^2, \; -ab + ba) = (\operatorname{normSq}(z), 0)$. So the product of a number and its conjugate is real. Section 1 of this chapter lists the lemmas of Mathlib on both.

### Theorems and proofs

**Theorem (ℂ is a commutative ring).** With the sum and the product above, $\mathbb{C}$ is a commutative ring with zero $(0, 0)$ and one $(1, 0)$, and $x \mapsto (x, 0)$ is an injective map of rings $\mathbb{R} \to \mathbb{C}$.

*Proof.* The sum acts entry by entry, so the laws of the sum, the zero and the negation follow from those of $\mathbb{R}$ in each entry.

Let $z = (a, b)$, $w = (c, d)$ and $v = (e, f)$. Commutativity: $wz = (ca - db, \; cb + da)$, which is $zw$ because $\mathbb{R}$ is commutative. One: $(1, 0)(c, d) = (1 \cdot c - 0 \cdot d, \; 1 \cdot d + 0 \cdot c) = (c, d)$. Associativity: expand both sides with the laws of $\mathbb{R}$:
$$(zw)v = \left((ac - bd)e - (ad + bc)f, \; (ac - bd)f + (ad + bc)e\right) = (ace - bde - adf - bcf, \; acf - bdf + ade + bce),$$
$$z(wv) = \left(a(ce - df) - b(cf + de), \; a(cf + de) + b(ce - df)\right) = (ace - adf - bcf - bde, \; acf + ade + bce - bdf).$$
The two pairs have the same entries. Distributivity:
$$z(w + v) = \left(a(c + e) - b(d + f), \; a(d + f) + b(c + e)\right) = (ac - bd, \; ad + bc) + (ae - bf, \; af + be) = zw + zv.$$
With commutativity, this also gives $(w + v)z = wz + vz$.

The map $x \mapsto (x, 0)$ keeps $0$, $1$, sums and products by the remark after the definition, and it is injective by the definition. $\square$

**Lemma (The squared norm).** For each $z \in \mathbb{C}$, $\operatorname{normSq}(z) \geq 0$, and $\operatorname{normSq}(z) = 0$ if and only if $z = 0$.

*Proof.* Let $z = (a, b)$. In the ordered field $\mathbb{R}$ (Chapter 7, Section 1), each square is at least $0$, so $a^2 + b^2 \geq 0$. If $a^2 + b^2 = 0$, then $0 \leq a^2 = -b^2 \leq 0$, so $a^2 = 0$. A field has no zero divisors, so $a = 0$. In the same way $b = 0$, and $z = 0$. The converse is $0^2 + 0^2 = 0$. $\square$

**Theorem (ℂ is a field).** Put $z^{-1} = \left(\frac{a}{a^2 + b^2}, \; \frac{-b}{a^2 + b^2}\right)$ for $z = (a, b)$, with the division of $\mathbb{R}$. Then $\mathbb{C}$ is a field: $0 \neq 1$, $z z^{-1} = 1$ for each $z \neq 0$, and $0^{-1} = 0$.

*Proof.* The theorem on the ring gives a commutative ring. The pairs $(0, 0)$ and $(1, 0)$ are different, because $0 \neq 1$ in $\mathbb{R}$.

Let $z = (a, b) \neq 0$ and $N = a^2 + b^2$. The lemma gives $N \neq 0$. By the product rule,
$$z z^{-1} = \left(\frac{a \cdot a}{N} - \frac{b \cdot (-b)}{N}, \; \frac{a \cdot (-b)}{N} + \frac{b \cdot a}{N}\right) = \left(\frac{a^2 + b^2}{N}, \; 0\right) = (1, 0).$$
For $z = 0$, $N = 0$ and both entries of $z^{-1}$ are $0 / 0 = 0$ in $\mathbb{R}$, so $0^{-1} = 0$. $\square$

In the notation of the definitions, $z^{-1} = \bar z \cdot \left(\operatorname{normSq}(z)^{-1}, 0\right)$: the inverse is the conjugate divided by the squared norm. This is the form of the definition in Mathlib.

::: mathlib
`Complex.instField` · `Mathlib.Basic.Complex.Basic`

The instance extends `Complex.commRing` with the inverse of `Complex.inv_def`, $z^{-1} = \bar z \cdot \uparrow(\operatorname{normSq}(z)^{-1})$. The field axiom is `Complex.mul_inv_cancel`, and the junk value is `Complex.inv_zero`. The lemma of the proof is `Complex.normSq_eq_zero`. The instance is noncomputable, because the inverse of `ℝ` is noncomputable.

<?decl Complex.instField?>
:::

### Examples

**Example (A product and a quotient).** For $z = (1, 2)$ and $w = (3, -1)$, the product rule gives $z w = (1 \cdot 3 - 2 \cdot (-1), \; 1 \cdot (-1) + 2 \cdot 3) = (5, 5)$. In the usual form, $(1 + 2i)(3 - i) = 5 + 5i$. To divide $5 + 5i$ by $3 - i$, multiply by $(3 - i)^{-1}$. Here $\operatorname{normSq}(3 - i) = 10$, so $(3 - i)^{-1} = \frac{3}{10} + \frac{1}{10} i$. Then $(5 + 5i)\left(\frac{3}{10} + \frac{1}{10} i\right) = \left(\frac{15}{10} - \frac{5}{10}\right) + \left(\frac{5}{10} + \frac{15}{10}\right) i = 1 + 2i$, which is $z$.

**Example (An inverse).** For $z = 3 + 4i$, $\operatorname{normSq}(z) = 9 + 16 = 25$, so $z^{-1} = \frac{3}{25} - \frac{4}{25} i$. Check: the real part of $z z^{-1}$ is $\frac{9}{25} + \frac{16}{25} = 1$, and the imaginary part is $-\frac{12}{25} + \frac{12}{25} = 0$.

**Example (A number in Lean).** The term `(⟨3, 4⟩ : ℂ)` is the pair $(3, 4)$. By `Complex.mk_eq_add_mul_I` it equals `3 + 4 * Complex.I`, and its real and imaginary parts are `3` and `4` by definition.

**Counterexample (The product entry by entry).** On $\mathbb{R} \times \mathbb{R}$, the product $(a, b)(c, d) = (ac, bd)$ also gives a commutative ring, with the one $(1, 1)$. But it is not a field: $(1, 0) \neq 0$ and $(0, 1) \neq 0$, and $(1, 0)(0, 1) = (0, 0)$. A field has no zero divisors. So the rule $i^2 = -1$ of the product of $\mathbb{C}$ is what makes the inverse exist.

**Counterexample (No order of an ordered field).** No order makes $\mathbb{C}$ an ordered field. In an ordered field, each square is at least $0$, and $1 = 1^2 > 0$. Then $-1 = i^2 \geq 0$ and $1 > 0$ give $0 = -1 + 1 > 0$, which is false. So the field $\mathbb{C}$ has no order like the order of $\mathbb{R}$.

### The library around it

Section 1 of this chapter shows the rest of the module `Mathlib.Basic.Complex.Basic`. It has the parts of sums and products (`Complex.mul_re`, `Complex.mul_im`), the casts from `ℕ`, `ℤ`, `ℚ` and `ℝ`, the conjugation as `starRingEnd ℂ`, the table of lemmas on `Complex.normSq`, the parts of an inverse and a quotient, and the instance `Complex.instCharZero`. The ring map $\mathbb{R} \to \mathbb{C}$ of the theorem is `Complex.ofRealHom`, and its injectivity is `Complex.ofReal_injective`. The theorem that $\mathbb{C}$ is algebraically closed, `Complex.isAlgClosed`, needs analysis and is not in this volume.

### Exercises

1. (A) Compute $(2 - i)^3$ and $(1 + i)^{-1}$ in the form $a + bi$. *Hint.* $(1 + i)(1 - i) = 2$.
2. (A) Show that $\overline{z w} = \bar z \, \bar w$ and $\overline{z + w} = \bar z + \bar w$. *Hint.* Compare the entries.
3. (B) Prove that $\operatorname{normSq}(z w) = \operatorname{normSq}(z) \operatorname{normSq}(w)$, and deduce that a product of two sums of two squares of integers is a sum of two squares of integers. *Hint.* $(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2$.
4. (B) Find all $z \in \mathbb{C}$ with $z^2 = -3 + 4i$. *Hint.* Write $z = (x, y)$ and solve $x^2 - y^2 = -3$ and $2xy = 4$.
5. (B) Show that the map that sends $(a, b)$ to the matrix with the rows $(a, -b)$ and $(b, a)$ is an injective map of rings from $\mathbb{C}$ to the real $2 \times 2$ matrices. *Hint.* Multiply two such matrices.
6. (C) Let $R$ be a commutative ring with an element $j$ with $j^2 = -1$, and with an injective map of rings $\mathbb{R} \to R$. Show that $(a, b) \mapsto a + b j$ is a map of rings $\mathbb{C} \to R$. *Hint.* Use the product rule and $j^2 = -1$.

### Notes and history

The construction of $\mathbb{C}$ as pairs of real numbers removes the question of what the symbol $i$ is: it is the pair $(0, 1)$. Mathlib follows this construction, and the structure with two fields gives the extensionality rule of the definition. The inverse as the conjugate divided by the squared norm is the same formula as the division of school algebra, $\frac{1}{a + bi} = \frac{a - bi}{a^2 + b^2}$.

### Reference

<?reference?>

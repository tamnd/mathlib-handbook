---
title: Normed rings and the norms of a unitization
kind: theory
modules:
  - Mathlib.Analysis.Normed.Ring.Basic
  - Mathlib.Analysis.Normed.Algebra.Unitization
  - Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
explains:
  E3: [NormedRing]
  E2: [TrivSqZeroExt.instL1SeminormedAddCommGroup, TrivSqZeroExt.instL1SeminormedRing, TrivSqZeroExt.instL1SeminormedCommRing, TrivSqZeroExt.instL1IsBoundedSMul, TrivSqZeroExt.instL1NormedAddCommGroup, TrivSqZeroExt.instL1NormedCommRing, TrivSqZeroExt.instL1NormedSpace, TrivSqZeroExt.instL1NormedAlgebra, TrivSqZeroExt.exp_inl, TrivSqZeroExt.exp_inr, TrivSqZeroExt.fst_exp, Unitization.instNormedAlgebra, Unitization.instNormOneClass, Unitization.norm_inr]
  E1: auto
lower:
  TrivSqZeroExt.instL1SeminormedAddCommGroup: "an instance that puts the l1 norm of a product on the square zero extension, with no new idea"
  TrivSqZeroExt.instL1SeminormedRing: "an instance whose only content is the bound of the product in the proposition on the l1 norm"
  TrivSqZeroExt.instL1SeminormedCommRing: "the commutative form of TrivSqZeroExt.instL1SeminormedRing, with the same proof"
  TrivSqZeroExt.instL1IsBoundedSMul: "an instance that bounds the action of scalars on the l1 norm, a direct estimate"
  TrivSqZeroExt.instL1NormedAddCommGroup: "the normed form of TrivSqZeroExt.instL1SeminormedAddCommGroup when both parts are normed"
  TrivSqZeroExt.instL1NormedCommRing: "the normed and commutative form of TrivSqZeroExt.instL1SeminormedRing"
  TrivSqZeroExt.instL1NormedSpace: "an instance for the action of a normed field on the l1 norm, a direct estimate"
  TrivSqZeroExt.instL1NormedAlgebra: "the combination of TrivSqZeroExt.instL1NormedRing and TrivSqZeroExt.instL1NormedSpace"
  TrivSqZeroExt.exp_inl: "a special case of the formula for the exponential of a square zero extension, for a pure first part"
  TrivSqZeroExt.exp_inr: "a special case of the formula for the exponential of a square zero extension, for a pure second part"
  TrivSqZeroExt.fst_exp: "the first part of the formula TrivSqZeroExt.exp_def for the exponential of a square zero extension"
  Unitization.instNormedAlgebra: "an instance whose only content is the identity of the norm under scalars, from the linearity of Unitization.splitMul"
  Unitization.instNormOneClass: "an instance that checks the norm of the unit, a one line computation from Unitization.norm_eq_sup"
  Unitization.norm_inr: "a computation from Unitization.norm_eq_sup and the regularity of the norm, the key step of Unitization.isometry_inr"
families: []
requires: [V06, V07, V16.C01, V16.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Normed rings and the norms of a unitization

### Overview

A normed ring is a ring with a norm that bounds the product: $\|ab\| \le \|a\|\,\|b\|$. This one inequality makes the product continuous, bounds the powers, and lets power series such as the exponential converge. Section 1 of this chapter lists the classes of normed rings in Mathlib. This section gives the definition in full, proves its first consequences, and then builds new normed rings from old ones.

Two constructions matter in practice. The unitization adds a unit to an algebra $A$ without one, and the square zero extension $R \oplus M$ adds a bimodule $M$ to a ring $R$ with the rule $m m' = 0$. Section 5 lists the library on both. Here the proofs are given: the $\ell^1$ norm on $R \oplus M$ is submultiplicative, the norm of the unitization extends the norm of $A$ and gives $\|1\| = 1$, and the exponential of $R \oplus M$ has a closed form.

### Definitions

**Definition (normed ring).** A *normed ring* is a ring $R$ with a function $\|\cdot\| : R \to \mathbb{R}$ such that $d(x, y) = \|y - x\|$ is a metric on $R$ and
$$\|ab\| \le \|a\|\,\|b\| \quad \text{for all } a, b \in R.$$
A *seminormed ring* has the same data, but $d$ is only a pseudometric, so $\|x\| = 0$ is possible for $x \ne 0$. A normed ring is *commutative* when its product is commutative.

The first condition makes $R$ a normed group, so $\|x\| \ge 0$, $\|x\| = 0$ only for $x = 0$, $\|-x\| = \|x\|$ and $\|x + y\| \le \|x\| + \|y\|$. The definition does not ask for $\|1\| = 1$. A normed ring with this property is said to satisfy `NormOneClass`. Over a normed field $\mathbb{K}$, a *normed algebra* is a normed ring $A$ that is an algebra over $\mathbb{K}$, with $\|k a\| \le |k|\,\|a\|$ for $k \in \mathbb{K}$ and $a \in A$.

::: mathlib
`NormedRing` · `Mathlib.Analysis.Normed.Ring.Basic`

The class of normed rings. It extends `Norm`, `Ring` and `MetricSpace`, with the field `dist_eq` for the metric and the field `norm_mul_le` for the bound of the product. The variants `SeminormedRing`, `NonUnitalNormedRing` and `NormedCommRing` drop or add one axiom.

<?decl NormedRing?>
:::

In Lean, `NormedRing` stores a metric and not only a norm, so that the metric of a product or a subtype is the one that the topology expects. The field `dist_eq` states $d(x, y) = \|-x + y\|$. To build a normed ring from a norm alone, use a constructor such as `NormedRing.induced` or `AbsoluteValue.toNormedRing`.

Let $\mathbb{K}$ be a normed field and $A$ an algebra over $\mathbb{K}$, possibly without a unit. The *unitization* of $A$ is $\mathbb{K} \times A$ with the product
$$(k, a)(l, b) = (k l, k b + l a + a b).$$
Its unit is $(1, 0)$. In Lean the pairs $(k, 0)$ and $(0, a)$ are written `Unitization.inl k` and `Unitization.inr a`, and `Unitization.inr` is a coercion. The norm of $A$ is *regular* when $\|a\| = \sup_{\|b\| \le 1} \|a b\|$, that is, when the map $a \mapsto L_a$ to the operators on $A$ is an isometry, with $L_a(b) = a b$. Then the norm of the unitization is
$$\|(k, a)\| = \max\big(|k|, \|k \cdot 1 + L_a\|\big),$$
where $k \cdot 1 + L_a$ is the operator $b \mapsto k b + a b$ on $A$.

Let $R$ be a ring and $M$ a bimodule over $R$, with a left action $r m$ and a right action $m r$. The *square zero extension* $R \oplus M$ is $R \times M$ with the product
$$(r, m)(r', m') = (r r', r m' + m r').$$
Here $m m'$ does not occur, so $(0, m)^2 = 0$. In Lean the type is `TrivSqZeroExt R M`, the parts of $x$ are `x.fst` and `x.snd`, and the right action is the action of the opposite ring $R^{\mathrm{op}}$. When $R$ and $M$ are seminormed, the *$\ell^1$ norm* on $R \oplus M$ is $\|(r, m)\| = \|r\| + \|m\|$.

### Theorems and proofs

**Proposition (first consequences).** Let $R$ be a seminormed ring.

1. $\|a^n\| \le \|a\|^n$ for each $a \in R$ and $n \ge 1$.
2. The product $R \times R \to R$ is continuous.
3. If $R$ is a normed ring with $1 \ne 0$, then $\|1\| \ge 1$.

*Proof.* (1) By induction on $n$. The case $n = 1$ is an equality. If the bound holds for $n$, then $\|a^{n+1}\| = \|a^n a\| \le \|a^n\|\,\|a\| \le \|a\|^{n+1}$.

(2) Let $a, a', b, b' \in R$. Then $a' b' - a b = (a' - a) b' + a (b' - b)$, so
$$\|a' b' - a b\| \le \|a' - a\|\,\|b'\| + \|a\|\,\|b' - b\| \le \|a' - a\|\,(\|b\| + \|b' - b\|) + \|a\|\,\|b' - b\|.$$
The right side tends to $0$ when $a' \to a$ and $b' \to b$.

(3) From $\|1\| = \|1 \cdot 1\| \le \|1\|^2$ and $\|1\| > 0$, divide by $\|1\|$. $\square$

Part (1) fails for $n = 0$ unless $\|1\| \le 1$. This is the reason that `norm_pow_le` needs `NormOneClass`, while `norm_pow_le'` asks for $n \ge 1$.

**Proposition (the $\ell^1$ norm on a square zero extension).** Let $R$ be a seminormed ring and $M$ a seminormed bimodule over $R$, with $\|r m\| \le \|r\|\,\|m\|$ and $\|m r\| \le \|m\|\,\|r\|$. Then the $\ell^1$ norm makes $R \oplus M$ a seminormed ring. It is a normed ring when $R$ and $M$ are normed, and a commutative one when $R$ is commutative and the two actions agree. If $\mathbb{K}$ is a normed field, $R$ is a normed algebra over $\mathbb{K}$ and $M$ a normed space over $\mathbb{K}$ with compatible actions, then $R \oplus M$ is a normed algebra over $\mathbb{K}$.

*Proof.* The $\ell^1$ norm of $R \times M$ is a seminorm, and it is a norm when the norms of $R$ and $M$ are. The only new point is the bound of the product. For $x = (r_1, m_1)$ and $y = (r_2, m_2)$,
$$\|x y\| = \|r_1 r_2\| + \|r_1 m_2 + m_1 r_2\| \le \|r_1\|\,\|r_2\| + \|r_1\|\,\|m_2\| + \|m_1\|\,\|r_2\|.$$
Add the term $\|m_1\|\,\|m_2\| \ge 0$. The sum is $(\|r_1\| + \|m_1\|)(\|r_2\| + \|m_2\|) = \|x\|\,\|y\|$. The ring $R \oplus M$ is commutative when $R$ is commutative and $r m = m r$, by the formula for the product. For a scalar $k$,
$$\|k x\| = \|k r_1\| + \|k m_1\| \le |k|\,\|r_1\| + |k|\,\|m_1\| = |k|\,\|x\|,$$
which is the axiom of a normed algebra. $\square$

The proof does not use $\|m_1\|\,\|m_2\|$ at all: the product has no term $m_1 m_2$. So the bound holds with room to spare, and the $\ell^1$ norm is only one of many possible choices. Mathlib registers it as an instance, which is convenient but not canonical.

**Proposition (the exponential of a square zero extension).** Let $R$ be an algebra over $\mathbb{Q}$ and $M$ a bimodule over it, both topological, and let $x = (r, m) \in R \oplus M$ with $r m = m r$. If the series $\sum_n r^n / n!$ converges to $\exp(r)$, then
$$\exp(x) = \big(\exp(r),\ \exp(r)\, m\big).$$

*Proof.* First, $x^{n+1} = (r^{n+1}, (n + 1)\, r^n m)$ for each $n \ge 0$. The case $n = 0$ is clear. If it holds for $n$, then
$$x^{n+2} = (r^{n+1}, (n + 1) r^n m)(r, m) = (r^{n+2}, r^{n+1} m + (n + 1) r^n m r) = (r^{n+2}, (n + 2) r^{n+1} m),$$
since $m r = r m$ and $r^n$ commutes with $r$. Divide by $(n + 1)!$. The second part of $x^{n+1} / (n + 1)!$ is $r^n m / n!$, and the second part of $x^0 / 0!$ is $0$. So the second parts of the terms of the series of $\exp(x)$ sum to $\sum_n (r^n / n!)\, m = \exp(r)\, m$, by the continuity of $s \mapsto s m$. The first parts are the terms of the series of $\exp(r)$. A series in $R \times M$ converges when both parts converge. $\square$

In Mathlib the exponential is defined for each topological algebra, and its value is $0$ when the series does not converge. Then both sides of the formula are $(0, 0)$, so `TrivSqZeroExt.exp_def_of_smul_comm` needs no hypothesis on convergence. Two special cases need no hypothesis of commutation, since one of the parts is $0$:
$$\exp(r, 0) = (\exp(r), 0), \qquad \exp(0, m) = (1, m) = 1 + (0, m).$$
The second one is also a direct computation: $(0, m)^2 = 0$, so the series stops after two terms.

**Proposition (the norm of the unitization).** Let $\mathbb{K}$ be a nontrivially normed field and $A$ a normed algebra over $\mathbb{K}$ without a unit, with a regular norm. Give the unitization the norm $\|(k, a)\| = \max(|k|, \|k \cdot 1 + L_a\|)$. Then:

1. the unitization is a normed algebra over $\mathbb{K}$;
2. $\|1\| = 1$;
3. $\|(0, a)\| = \|a\|$ for each $a \in A$, so $A$ is an isometric part of its unitization;
4. $\max(|k|, \|a\|) \le 2\,\|(k, a)\|$ and $\|(k, a)\| \le 2 \max(|k|, \|a\|)$;
5. if $\mathbb{K}$ and $A$ are complete, then so is the unitization.

*Proof.* Let $\Phi(k, a) = (k, k \cdot 1 + L_a)$, a map from the unitization to $\mathbb{K} \times (A \to_L A)$. It is linear, and it preserves products: the operator of $(k, a)(l, b)$ is $b' \mapsto k l b' + k b b' + l a b' + a b b'$, which is $(k \cdot 1 + L_a)(l \cdot 1 + L_b)$. So $\Phi$ is a homomorphism of algebras. It is injective: if $\Phi(k, a) = 0$, then $k = 0$, so $L_a = 0$, and $\|a\| = \|L_a\| = 0$ by regularity. The norm of the unitization is the norm of $\Phi(k, a)$ in the product.

(1) The product $\mathbb{K} \times (A \to_L A)$ is a normed algebra, with the maximum of the two norms. A norm pulled back along an injective homomorphism keeps the bound of the product, since $\|x y\| = \|\Phi(x) \Phi(y)\| \le \|\Phi(x)\|\,\|\Phi(y)\|$. The same argument gives $\|c x\| = \|c\,\Phi(x)\| \le |c|\,\|x\|$.

(2) $\Phi(1, 0) = (1, I)$ with $I$ the identity operator, and $\|I\| \le 1$. So $\|(1, 0)\| = \max(1, \|I\|) = 1$.

(3) $\Phi(0, a) = (0, L_a)$, so $\|(0, a)\| = \|L_a\| = \|a\|$ by regularity. The map $a \mapsto (0, a)$ is additive, so it preserves distances.

(4) By regularity and the triangle inequality, $\|a\| = \|L_a\| \le \|k \cdot 1 + L_a\| + |k|\,\|I\| \le 2\,\|(k, a)\|$, and $|k| \le \|(k, a)\|$. For the other bound, $\|k \cdot 1 + L_a\| \le |k| + \|a\| \le 2 \max(|k|, \|a\|)$.

(5) By (4), a sequence is Cauchy for the norm of the unitization if and only if it is Cauchy in the product $\mathbb{K} \times A$, and the same holds for limits. The product of two complete spaces is complete. $\square$

Part (4) is why the topology of the unitization is the product topology. Mathlib uses it to replace the uniform structure of the pulled back metric by the one of $\mathbb{K} \times A$, so that the two agree by definition.

### Examples

**Example (fields of numbers).** $\mathbb{R}$ and $\mathbb{C}$ with the absolute value are normed commutative rings, with $|ab| = |a|\,|b|$. Here the bound of the product is an equality, and $\|1\| = 1$.

**Example (square matrices).** The $n \times n$ complex matrices with the operator norm $\|T\| = \sup_{\|v\| \le 1} \|T v\|$ form a normed ring, since $\|S T v\| \le \|S\|\,\|T v\| \le \|S\|\,\|T\|\,\|v\|$. The norm $\max_{i,j} |T_{ij}|$ is a norm on the same space, but it does not make a normed ring: for the $2 \times 2$ matrix $J$ with all entries $1$, $J^2 = 2J$, so $\|J^2\| = 2 > 1 = \|J\|^2$. The bound of the product is a condition on the norm, not on the ring.

**Example (continuous functions).** For a compact space $X$, the continuous functions $X \to \mathbb{C}$ with the sup norm form a normed commutative ring with $\|1\| = 1$, since $|f(x) g(x)| \le \|f\|\,\|g\|$ for each $x$.

**Example (the unitization of a field).** Let $A = \mathbb{C}$, which already has a unit. Its norm is regular, since $\sup_{|b| \le 1} |a b| = |a|$. The operator $k \cdot 1 + L_a$ is multiplication by $k + a$, so $\|(k, a)\| = \max(|k|, |k + a|)$. For $(k, a) = (1, -1)$ the norm is $1$, while $|k| + |a| = 2$: the norm of the unitization is not the $\ell^1$ norm. The map $(k, a) \mapsto (k, k + a)$ is an isomorphism from the unitization to $\mathbb{C} \times \mathbb{C}$ with the maximum norm.

**Example (dual numbers).** The dual numbers over $\mathbb{R}$ are $\mathbb{R} \oplus \mathbb{R}$, with $\varepsilon = (0, 1)$ and $\varepsilon^2 = 0$. With the $\ell^1$ norm, $\|a + b \varepsilon\| = |a| + |b|$. By the proposition on the exponential, $\exp(a + b \varepsilon) = e^a + e^a b\, \varepsilon$. This is the rule $f(a + b \varepsilon) = f(a) + f'(a) b\, \varepsilon$ for $f = \exp$.

### The library around it

- `NormedRing`, with the fields `dist_eq` and `norm_mul_le`: the definition of this section. The general lemma `norm_mul_le` reads the bound of the product.
- `norm_pow_le'` and `one_le_norm_one`: parts (1) and (3) of the first proposition.
- `TrivSqZeroExt.instL1SeminormedAddCommGroup` and `TrivSqZeroExt.instL1NormedAddCommGroup`: the $\ell^1$ norm on $R \oplus M$, with `TrivSqZeroExt.norm_def` for its formula.
- `TrivSqZeroExt.instL1SeminormedRing` and `TrivSqZeroExt.instL1NormedRing`: the bound of the product in the proposition on the $\ell^1$ norm.
- `TrivSqZeroExt.instL1SeminormedCommRing` and `TrivSqZeroExt.instL1NormedCommRing`: the commutative forms. They ask for `IsCentralScalar R M`, which states that the two actions agree.
- `TrivSqZeroExt.instL1IsBoundedSMul`, `TrivSqZeroExt.instL1NormedSpace` and `TrivSqZeroExt.instL1NormedAlgebra`: the bound $\|k x\| \le |k|\,\|x\|$ for scalars.
- `TrivSqZeroExt.exp_def_of_smul_comm`: the proposition on the exponential, with the hypothesis $r m = m r$ written as `MulOpposite.op x.fst • x.snd = x.fst • x.snd`.
- `TrivSqZeroExt.exp_inl` and `TrivSqZeroExt.exp_inr`: the two special cases $\exp(r, 0) = (\exp(r), 0)$ and $\exp(0, m) = 1 + (0, m)$.
- `TrivSqZeroExt.fst_exp` and `TrivSqZeroExt.snd_exp`: the two parts of $\exp(x)$ over a commutative ring, from `TrivSqZeroExt.exp_def`.
- `Unitization.splitMul` and `Unitization.splitMul_injective`: the homomorphism $\Phi$ of the proof and its injectivity.
- `Unitization.instNormedRing` and `Unitization.instNormedAlgebra`: part (1) of the proposition on the unitization.
- `Unitization.instNormOneClass`: part (2).
- `Unitization.norm_inr` and `Unitization.isometry_inr`: part (3).
- `Unitization.lipschitzWith_addEquiv`, `Unitization.antilipschitzWith_addEquiv` and `Unitization.instCompleteSpace`: parts (4) and (5).

All the results on the unitization need the class `RegularNormedAlgebra 𝕜 A`. A unital algebra with $\|1\| = 1$ and a $C^*$ algebra have instances of this class.

### Exercises

1. (A) Show that $\|a^n b^m\| \le \|a\|^n \|b\|^m$ for $n, m \ge 1$ in a normed ring.
2. (A) Let $R$ be a normed ring with $\|1\| = c > 1$. Show that $\|x\|' = \sup_{\|y\| \le 1} \|x y\|$ is at most $\|x\|$, and that $\|1\|' \le 1$.
3. (A) Compute $\exp(0, m)$ in $R \oplus M$ from the series, with $(0, m)^2 = 0$.
4. (B) Show that the set of units of $R \oplus M$ is the set of $(r, m)$ with $r$ a unit of $R$, and give the inverse.
5. (B) In the dual numbers over $\mathbb{R}$, show that $(a + b \varepsilon)^n = a^n + n a^{n-1} b\, \varepsilon$, and deduce $p(a + b\varepsilon) = p(a) + p'(a) b\, \varepsilon$ for each real polynomial $p$.
6. (B) For the unitization of $A = \mathbb{C}$, find all $(k, a)$ with $\|(k, a)\| = |k| + |a|$.
7. (B) Show that the $\ell^1$ norm of the unitization, $\|(k, a)\|_1 = |k| + \|a\|$, is submultiplicative for each normed algebra $A$, and compare it with the norm of this section.
8. (C) Let $A$ be a normed algebra with a regular norm and $\|\cdot\|'$ a norm of normed algebra on its unitization with $\|1\|' = 1$ and $\|(0, a)\|' = \|a\|$, for which the map $(k, a) \mapsto k$ is continuous. Show that $\|(k, a)\| \le \|(k, a)\|' \le |k| + \|a\|$.

### Notes and history

The unitization is the standard first step in the theory of Banach algebras without a unit. The norm by left multiplication is the one used in the theory of $C^*$ algebras, since it is again a $C^*$ norm, and exercise 8 states that it is the smallest of the admissible norms. The dual numbers carry automatic differentiation in the forward mode.

### Reference

<?reference?>

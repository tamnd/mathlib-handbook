---
title: Contraction, the exterior algebra and the even subalgebra
kind: theory
modules:
  - Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
  - Mathlib.LinearAlgebra.CliffordAlgebra.Even
  - Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
explains:
  E3: [CliffordAlgebra.equivExterior]
  E2: [CliffordAlgebra.contractLeft, CliffordAlgebra.contractRight, CliffordAlgebra.EvenHom, CliffordAlgebra.even.lift, CliffordAlgebra.toEven, CliffordAlgebra.ofEven, CliffordAlgebra.coe_toEven_reverse_involute, CliffordAlgebra.evenToNeg, CliffordAlgebra.evenEquivEvenNeg]
  E1: auto
lower:
  CliffordAlgebra.contractLeft: "the contraction by a linear form, a tool of the proof of `CliffordAlgebra.equivExterior`"
  CliffordAlgebra.contractRight: "the mirror form of `CliffordAlgebra.contractLeft` through the reversion `CliffordAlgebra.reverse`"
  CliffordAlgebra.EvenHom: "the data of the universal property `CliffordAlgebra.even.lift` of the even part"
  CliffordAlgebra.even.lift: "the universal property of the even part, the tool that builds `CliffordAlgebra.ofEven` and `CliffordAlgebra.evenToNeg`"
  CliffordAlgebra.toEven: "the forward map of the isomorphism `CliffordAlgebra.equivEven` of Section 2"
  CliffordAlgebra.ofEven: "the inverse map of the isomorphism `CliffordAlgebra.equivEven` of Section 2"
  CliffordAlgebra.coe_toEven_reverse_involute: "a compatibility of `CliffordAlgebra.toEven` with the Clifford conjugate, checked on generators"
  CliffordAlgebra.evenToNeg: "each direction of the isomorphism `CliffordAlgebra.evenEquivEvenNeg`"
  CliffordAlgebra.evenEquivEvenNeg: "an application of the universal property `CliffordAlgebra.even.lift`: the even parts for Q and for -Q agree"
families: []
requires: [V08.C03, V08.C04, V08.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Contraction, the exterior algebra and the even subalgebra

### Overview

Section 1 of this chapter shows that $\mathrm{Cl}(Q)$ has rank $2^n$ when $M$ has an orthogonal basis of $n$ vectors. The exterior algebra $\Lambda(M)$ of Chapter 4 has the same rank for each free module $M$ of rank $n$. This section proves a stronger fact. When $2$ is a unit in $R$, the module $\mathrm{Cl}(Q)$ is isomorphic to $\Lambda(M)$ for every module $M$, with no basis. The isomorphism is linear but not multiplicative, since the two products are different. It is the identity on $R$ and on $M$, and it changes a product of two vectors by a scalar.

The proof has three steps. The first step builds the contraction $\delta_d$ of $\mathrm{Cl}(Q)$ by a linear form $d \in M^*$. It removes one vector from a product, as the inner derivative of differential forms does. The second step uses the contraction to build the change of form of Section 2: for each bilinear form $F$ with $F(x, x) = Q'(x) - Q(x)$, a linear map $\lambda_F : \mathrm{Cl}(Q) \to \mathrm{Cl}(Q')$. The third step shows that $\lambda_0 = \mathrm{id}$ and $\lambda_{F'} \circ \lambda_F = \lambda_{F + F'}$. So each $\lambda_F$ is bijective. The choice $F = -\frac12 B$ gives $Q' = 0$, and the Clifford algebra of the zero form is $\Lambda(M)$.

The second half of the section treats the even subalgebra $\mathrm{Cl}^0(Q)$ of Section 2. It has a universal property of its own, stated with bilinear maps on pairs of vectors. This property gives the inverse of the isomorphism $\mathrm{Cl}(Q) \cong \mathrm{Cl}^0(Q')$ of Section 2, and an isomorphism $\mathrm{Cl}^0(Q) \cong \mathrm{Cl}^0(-Q)$.

The tools are the universal property, the folds and the one-sided induction of Section 1, and the grading and the reversion $\beta$ of Section 2. Here $R$ is a commutative ring, $Q$ is a quadratic form on $M$ with polar form $B$, so that $B(x, x) = 2 Q(x)$, and $M^*$ is the dual module.

### Definitions

**Definition (Contraction).** For $d \in M^*$, the left contraction by $d$ is the linear map $\delta_d : \mathrm{Cl}(Q) \to \mathrm{Cl}(Q)$ with
$$\delta_d(1) = 0, \qquad \delta_d(\iota(a)\, b) = d(a)\, b - \iota(a)\, \delta_d(b)$$
for all $a \in M$ and $b \in \mathrm{Cl}(Q)$. The lemma on the contraction below shows that it exists and is unique. The right contraction is $\delta^{r}_d(b) = \beta(\delta_d(\beta(b)))$. Since $\beta$ reverses products and fixes vectors, it satisfies $\delta^{r}_d(b\, \iota(a)) = d(a)\, b - \delta^{r}_d(b)\, \iota(a)$.

On a vector, $\delta_d(\iota(a)) = d(a)$. On two vectors, $\delta_d(\iota(a)\iota(b)) = d(a)\, \iota(b) - d(b)\, \iota(a)$. So $\delta_d$ removes one factor from a product, with alternating signs.

::: mathlib
`CliffordAlgebra.contractLeft` · `Mathlib.LinearAlgebra.CliffordAlgebra.Contraction`

The map `contractLeft : Module.Dual R M →ₗ[R] CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q` is linear in $d$ and in $x$, with the rule `CliffordAlgebra.contractLeft_ι_mul`. The right contraction `contractRight` is defined through `reverse` (`CliffordAlgebra.contractRight_eq`), with the rule `CliffordAlgebra.contractRight_mul_ι`.

<?decl CliffordAlgebra.contractLeft?>
<?decl CliffordAlgebra.contractRight?>
:::

**Definition (Even homomorphism).** Let $A$ be an $R$-algebra. An even homomorphism from $Q$ to $A$ is a bilinear map $f : M \times M \to A$ with
$$f(m, m) = Q(m) \cdot 1, \qquad f(m_1, m_2)\, f(m_2, m_3) = Q(m_2)\, f(m_1, m_3)$$
for all vectors. The main example is $(m_1, m_2) \mapsto \iota(m_1)\iota(m_2)$, with values in $\mathrm{Cl}^0(Q)$. The two conditions are the relations that products of pairs of vectors satisfy in $\mathrm{Cl}(Q)$, and the universal property of the even part says that they are the only relations.

::: mathlib
`CliffordAlgebra.EvenHom` · `Mathlib.LinearAlgebra.CliffordAlgebra.Even`

A structure with the field `bilin : M →ₗ[R] M →ₗ[R] A` and the two conditions `contract` and `contract_mid`. The main example is `CliffordAlgebra.even.ι`.

<?decl CliffordAlgebra.EvenHom?>
:::

### Theorems and proofs

**Lemma (The contraction).** For each $d \in M^*$ the map $\delta_d$ exists and is unique, and it depends linearly on $d$. For all $d, d' \in M^*$ and $x \in \mathrm{Cl}(Q)$,
$$\delta_d(\delta_d(x)) = 0, \qquad \delta_d(\delta_{d'}(x)) = -\delta_{d'}(\delta_d(x)).$$

*Proof.* Uniqueness. A linear map with the two rules is $0$ on the scalars $r \cdot 1$, and its value on $\iota(a)\, b$ is fixed by its value on $b$. So two such maps agree, by the one-sided induction of Section 1. The sum $\delta_d + \delta_{d'}$ and the multiple $r \delta_d$ satisfy the rules for $d + d'$ and for $r d$, so uniqueness gives linearity in $d$.

Existence. Let $N = \mathrm{Cl}(Q) \times \mathrm{Cl}(Q)$, and define the bilinear map $f : M \times N \to N$ by $f(a, (x, y)) = (\iota(a)\, x, \; d(a)\, x - \iota(a)\, y)$. Then
$$f(a, f(a, (x, y))) = \bigl(\iota(a)^2 x, \; d(a)\, \iota(a)\, x - \iota(a)\,(d(a)\, x - \iota(a)\, y)\bigr) = Q(a)\,(x, y).$$
Let $\Phi$ be the fold of $f$ from Section 1, and write $\Phi((1, 0), b) = (p(b), c(b))$. The fold satisfies $\Phi(n, \iota(a)\, b) = f(a, \Phi(n, b))$. The first part of this rule reads $p(\iota(a)\, b) = \iota(a)\, p(b)$, and $p(1) = 1$, so $p(b) = b$ for all $b$ by the one-sided induction. The second part reads $c(\iota(a)\, b) = d(a)\, b - \iota(a)\, c(b)$, and $c(1) = 0$. So $\delta_d = c$ has the two rules.

The identities. Use the one-sided induction on $x$, for all $d$ and $d'$ at once. Both sides are $0$ on scalars, and both are additive. For $x = \iota(a)\, b$, two uses of the rule give
$$\delta_d(\delta_{d'}(\iota(a)\, b)) = d'(a)\, \delta_d(b) - d(a)\, \delta_{d'}(b) + \iota(a)\, \delta_d(\delta_{d'}(b)).$$
Exchange $d$ and $d'$ and add. The first two terms cancel, and the last terms give $\iota(a)\bigl(\delta_d(\delta_{d'}(b)) + \delta_{d'}(\delta_d(b))\bigr) = 0$ by the induction hypothesis. For $d' = d$, the first two terms of the display cancel, and the last term is $\iota(a)\, \delta_d(\delta_d(b)) = 0$. $\square$

In Mathlib these identities are `CliffordAlgebra.contractLeft_contractLeft` and `CliffordAlgebra.contractLeft_comm`. Mathlib builds $\delta_d$ with the variant `CliffordAlgebra.foldr'` of the fold, which also passes the rest of the product to $f$.

**Lemma (The change of form).** Let $Q'$ be a second quadratic form on $M$, with the map $\iota' : M \to \mathrm{Cl}(Q')$, and let $F$ be a bilinear form on $M$ with $F(x, x) = Q'(x) - Q(x)$. For $m \in M$ write $F_m = F(m, \cdot) \in M^*$. There is a unique linear map $\lambda_F : \mathrm{Cl}(Q) \to \mathrm{Cl}(Q')$ with
$$\lambda_F(1) = 1, \qquad \lambda_F(\iota(m)\, b) = \iota'(m)\, \lambda_F(b) - \delta_{F_m}(\lambda_F(b)).$$
It commutes with each contraction: $\lambda_F(\delta_d(x)) = \delta_d(\lambda_F(x))$ for all $d \in M^*$ and $x \in \mathrm{Cl}(Q)$.

*Proof.* Uniqueness follows from the one-sided induction, as for the contraction. For existence, let $N = \mathrm{Cl}(Q')$ and $f(m, y) = \iota'(m)\, y - \delta_{F_m}(y)$. By the rules of the contraction and by the lemma on the contraction,
$$f(m, f(m, y)) = \iota'(m)^2 y - \iota'(m)\, \delta_{F_m}(y) - F(m, m)\, y + \iota'(m)\, \delta_{F_m}(y) + \delta_{F_m}(\delta_{F_m}(y)) = (Q'(m) - F(m, m))\, y = Q(m)\, y.$$
Let $\Phi$ be the fold of $f$ and put $\lambda_F(x) = \Phi(1, x)$. The rules of the fold give the two rules of $\lambda_F$.

For the contraction, use the one-sided induction on $x$, for all $d$ at once. Both sides are $0$ on scalars. For $x = \iota(m)\, b$, the rules give
$$\lambda_F(\delta_d(\iota(m)\, b)) = d(m)\, \lambda_F(b) - \iota'(m)\, \lambda_F(\delta_d(b)) + \delta_{F_m}(\lambda_F(\delta_d(b))),$$
$$\delta_d(\lambda_F(\iota(m)\, b)) = d(m)\, \lambda_F(b) - \iota'(m)\, \delta_d(\lambda_F(b)) - \delta_d(\delta_{F_m}(\lambda_F(b))).$$
By the induction hypothesis, $\lambda_F(\delta_d(b)) = \delta_d(\lambda_F(b))$. By the lemma on the contraction, $\delta_{F_m} \circ \delta_d = -\delta_d \circ \delta_{F_m}$. So the two right sides agree. $\square$

The rules give $\lambda_F(\iota(x)) = \iota'(x)$ and $\lambda_F(\iota(x)\iota(y)) = \iota'(x)\iota'(y) - F(x, y)$, the statement of the proposition on the change of form in Section 2. In Mathlib the rules are `CliffordAlgebra.changeForm_ι_mul` and `CliffordAlgebra.changeForm_contractLeft`.

**Lemma (Composition of changes of form).** $\lambda_0 = \mathrm{id}$. If $Q''$ is a third quadratic form and $F'$ is a bilinear form with $F'(x, x) = Q''(x) - Q'(x)$, then $\lambda_{F'} \circ \lambda_F = \lambda_{F + F'}$.

*Proof.* Both claims follow by the one-sided induction. For $F = 0$, each $F_m$ is $0$, so the rule reads $\lambda_0(\iota(m)\, b) = \iota(m)\, \lambda_0(b)$, and $\lambda_0(x) = x$ follows. For the composition, note that $F + F'$ satisfies $(F + F')(x, x) = Q''(x) - Q(x)$, so $\lambda_{F + F'}$ exists. Both sides send $1$ to $1$. For $x = \iota(m)\, b$, put $y = \lambda_F(b)$. By the rule of $\lambda_{F'}$ and the lemma on the change of form,
$$\lambda_{F'}(\lambda_F(\iota(m)\, b)) = \lambda_{F'}(\iota'(m)\, y) - \lambda_{F'}(\delta_{F_m}(y)) = \iota''(m)\, \lambda_{F'}(y) - \delta_{F'_m}(\lambda_{F'}(y)) - \delta_{F_m}(\lambda_{F'}(y)).$$
By the induction hypothesis, $\lambda_{F'}(y) = \lambda_{F + F'}(b)$. By linearity in $d$, $\delta_{F_m} + \delta_{F'_m} = \delta_{(F + F')_m}$. So the right side is $\lambda_{F + F'}(\iota(m)\, b)$. $\square$

In Mathlib this is `CliffordAlgebra.changeForm_changeForm`, and `CliffordAlgebra.changeForm_self` is the case $F = 0$. The linear equivalence `CliffordAlgebra.changeFormEquiv` has the inverse $\lambda_{-F}$.

**Theorem (Chevalley).** Suppose that $2$ is a unit in $R$. Then there is an $R$-linear isomorphism $\mathrm{Cl}(Q) \cong \Lambda(M)$. It is the identity on the scalars and on the vectors, and it sends $\iota(x)\iota(y)$ to $x \wedge y + \frac12 B(x, y)$.

::: mathlib
`CliffordAlgebra.equivExterior` · `Mathlib.LinearAlgebra.CliffordAlgebra.Contraction`

Mathlib states `equivExterior Q : CliffordAlgebra Q ≃ₗ[R] ExteriorAlgebra R M` under `[Invertible (2 : R)]`. It is `changeFormEquiv` for the form `QuadraticMap.associated (-Q)`, which is $-\frac12 B$. Since `ExteriorAlgebra R M` is `CliffordAlgebra 0` by definition, no further identification is needed.

<?decl CliffordAlgebra.equivExterior?>
:::

*Proof.* Put $F = -\frac12 B$. Then $F(x, x) = -Q(x) = 0 - Q(x)$, so the lemma on the change of form, with $Q' = 0$, gives a linear map $\lambda_F : \mathrm{Cl}(Q) \to \mathrm{Cl}(0)$. The form $-F$ satisfies $-F(x, x) = Q(x) - 0$, so it gives a linear map $\lambda_{-F} : \mathrm{Cl}(0) \to \mathrm{Cl}(Q)$. By the lemma on composition, $\lambda_{-F} \circ \lambda_F = \lambda_0$ is the identity of $\mathrm{Cl}(Q)$, and $\lambda_F \circ \lambda_{-F} = \lambda_0$ is the identity of $\mathrm{Cl}(0)$. So $\lambda_F$ is bijective. The Clifford algebra of the zero form is the tensor algebra modulo the ideal generated by the $x \otimes x$, which is $\Lambda(M)$ by Chapter 4, Section 1. Last, the rules of the change of form give $\lambda_F(r) = r$, $\lambda_F(\iota(x)) = x$ and $\lambda_F(\iota(x)\iota(y)) = x \wedge y - F(x, y) = x \wedge y + \frac12 B(x, y)$. $\square$

The proof uses the unit $2$ only to find a bilinear form $F$ with $F(x, x) = -Q(x)$. Exercise 7 finds such a form on each free module without this hypothesis.

**Proposition (Universal property of the even part).** Let $A$ be an $R$-algebra and $f$ an even homomorphism from $Q$ to $A$. There is a unique algebra map $\bar f : \mathrm{Cl}^0(Q) \to A$ with $\bar f(\iota(m_1)\iota(m_2)) = f(m_1, m_2)$ for all $m_1, m_2$. Each algebra map $\mathrm{Cl}^0(Q) \to A$ arises in this way from exactly one even homomorphism.

*Proof idea.* The products $\iota(m_1)\iota(m_2)$ generate $\mathrm{Cl}^0(Q)$ as an algebra, which gives uniqueness. So $\bar f$ must send $\iota(m_1) \cdots \iota(m_{2k})$ to $f(m_1, m_2) \cdots f(m_{2k-1}, m_{2k})$. To show that this is well defined, Mathlib applies the fold of Section 1 to pairs $(a, g)$, with $a \in A$ and $g$ a linear map $M \to A$, by the rule $(a, g) \mapsto (g(m), \; m' \mapsto f(m', m)\, a)$. Two steps of the rule multiply $a$ by $f(m_1, m_2)$. The two conditions of an even homomorphism give the condition of the fold, that two steps with the same $m$ multiply by $Q(m)$. In the other direction, an algebra map $g$ gives the even homomorphism $(m_1, m_2) \mapsto g(\iota(m_1)\iota(m_2))$. $\square$

::: mathlib
`CliffordAlgebra.even.lift` · `Mathlib.LinearAlgebra.CliffordAlgebra.Even`

The equivalence `even.lift Q : EvenHom Q A ≃ (even Q →ₐ[R] A)`. The value on pairs is `CliffordAlgebra.even.lift_ι`, and the uniqueness is `CliffordAlgebra.even.algHom_ext`.

<?decl CliffordAlgebra.even.lift?>
:::

**Proposition (The inverse of the isomorphism with the even part).** Let $Q'(m, r) = Q(m) - r^2$ on $M \times R$, with $e_0 = \iota'(0, 1)$ and $v(m) = \iota'(m, 0)$ as in Section 2, and let $\varphi : \mathrm{Cl}(Q) \to \mathrm{Cl}^0(Q')$ be the algebra map with $\varphi(\iota(m)) = e_0\, v(m)$. Then $\varphi$ is bijective. Its inverse $\psi$ satisfies
$$\psi(\iota'(m_1, r_1)\, \iota'(m_2, r_2)) = (\iota(m_1) + r_1)(\iota(m_2) - r_2).$$

*Proof.* The right side $f((m_1, r_1), (m_2, r_2))$ is bilinear. Scalars commute with all elements, so $f((m, r), (m, r)) = \iota(m)^2 - r^2 = Q'(m, r)$. In the product $f(x_1, x_2)\, f(x_2, x_3)$ the middle factors give $(\iota(m_2) - r_2)(\iota(m_2) + r_2) = Q'(x_2)$, so $f(x_1, x_2)\, f(x_2, x_3) = Q'(x_2)\, f(x_1, x_3)$. So $f$ is an even homomorphism, and the universal property of the even part gives $\psi$. On generators, $\psi(\varphi(\iota(m))) = \psi(\iota'(0, 1)\, \iota'(m, 0)) = \iota(m)$, so $\psi \circ \varphi = \mathrm{id}$ by the uniqueness in the universal property of Section 1. For the other composite, use $\iota'(m, r) = v(m) + r e_0$, $e_0^2 = -1$, $v(m) e_0 = -e_0 v(m)$ and so $e_0 v(m) e_0 = v(m)$. Then
$$\varphi(\psi(\iota'(m_1, r_1)\, \iota'(m_2, r_2))) = (e_0 v(m_1) + r_1)(e_0 v(m_2) - r_2) = v(m_1) v(m_2) + r_1 e_0 v(m_2) - r_2 e_0 v(m_1) - r_1 r_2,$$
and the expansion of $(v(m_1) + r_1 e_0)(v(m_2) + r_2 e_0)$ gives the same four terms. So $\varphi \circ \psi$ is the identity on pairs, and it is the identity by the uniqueness in the universal property of the even part. $\square$

::: mathlib
`CliffordAlgebra.toEven` · `Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv`

Mathlib names the two directions `toEven Q` and `ofEven Q`, with the values `CliffordAlgebra.toEven_ι` and `CliffordAlgebra.ofEven_ι`. The identities `CliffordAlgebra.toEven_comp_ofEven` and `CliffordAlgebra.ofEven_comp_toEven` show that they are inverse.

<?decl CliffordAlgebra.toEven?>
<?decl CliffordAlgebra.ofEven?>
:::

**Proposition (The Clifford conjugate in the even part).** For all $x \in \mathrm{Cl}(Q)$, $\varphi(\beta(\alpha(x))) = \beta'(\varphi(x))$, where $\beta'$ is the reversion of $\mathrm{Cl}(Q')$.

*Proof.* Both sides are linear in $x$ and fix the scalars. Both reverse products, since $\varphi$ is multiplicative and $\beta \circ \alpha$ and $\beta'$ reverse products. So the set of $x$ where they agree is closed under sums and products. On a generator, $\varphi(\beta(\alpha(\iota(m)))) = -e_0 v(m)$ and $\beta'(e_0 v(m)) = v(m) e_0 = -e_0 v(m)$. The scalars and the generators generate $\mathrm{Cl}(Q)$. $\square$

- `CliffordAlgebra.coe_toEven_reverse_involute`: the identity of the proposition, stated in `CliffordAlgebra (EquivEven.Q' Q)`.

**Proposition (Even parts of $Q$ and of $-Q$).** Let $\iota_-$ be the map into $\mathrm{Cl}(-Q)$. There is an algebra isomorphism $\sigma : \mathrm{Cl}^0(Q) \cong \mathrm{Cl}^0(-Q)$ with $\sigma(\iota(m_1)\iota(m_2)) = -\iota_-(m_1)\iota_-(m_2)$.

*Proof.* Let $f(m_1, m_2) = -\iota_-(m_1)\iota_-(m_2)$. Then $f(m, m) = -(-Q(m)) = Q(m)$, and
$$f(m_1, m_2)\, f(m_2, m_3) = \iota_-(m_1)\, \iota_-(m_2)^2\, \iota_-(m_3) = -Q(m_2)\, \iota_-(m_1)\iota_-(m_3) = Q(m_2)\, f(m_1, m_3).$$
So $f$ is an even homomorphism, and the universal property gives $\sigma$. Since $-(-Q) = Q$, the same construction gives $\sigma' : \mathrm{Cl}^0(-Q) \to \mathrm{Cl}^0(Q)$. The composite $\sigma' \circ \sigma$ sends $\iota(m_1)\iota(m_2)$ to $-\sigma'(\iota_-(m_1)\iota_-(m_2)) = \iota(m_1)\iota(m_2)$. By the uniqueness in the universal property it is the identity, and the same holds for $\sigma \circ \sigma'$. $\square$

This proves Exercise 5 of Section 2 for every module $M$.

::: mathlib
`CliffordAlgebra.evenEquivEvenNeg` · `Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv`

The isomorphism `evenEquivEvenNeg Q : even Q ≃ₐ[R] even (-Q)`. Each direction is `evenToNeg`, which takes a form `Q'` and a proof of `Q' = -Q`. The value on pairs is `CliffordAlgebra.evenToNeg_ι`.

<?decl CliffordAlgebra.evenEquivEvenNeg?>
<?decl CliffordAlgebra.evenToNeg?>
:::

### Examples

**Example (A contraction of three vectors).** Let $Q(x, y, z) = x^2 + y^2 + z^2$ on $\mathbb{R}^3$, with $e_i$ the image under $\iota$ of the $i$-th standard basis vector, and let $d$ be the second coordinate. Two uses of the rule give
$$\delta_d(e_1 e_2 e_3) = d(e_1)\, e_2 e_3 - e_1\, \delta_d(e_2 e_3) = 0 - e_1 \bigl(d(e_2)\, e_3 - d(e_3)\, e_2\bigr) = -e_1 e_3.$$
So $\delta_d$ removes the factor $e_2$ with the sign $(-1)^1$, as the inner derivative of a differential form does.

**Example (The Chevalley map for the quaternions).** Let $Q(x, y) = -x^2 - y^2$ on $\mathbb{R}^2$, so $\mathrm{Cl}(Q) = \mathbb{H}$ with $i = \iota(1, 0)$, $j = \iota(0, 1)$ and $k = ij$. The polar form has $B(e_1, e_1) = B(e_2, e_2) = -2$ and $B(e_1, e_2) = 0$. The theorem gives $1 \mapsto 1$, $i \mapsto e_1$, $j \mapsto e_2$ and $k \mapsto e_1 \wedge e_2 + \frac12 B(e_1, e_2) = e_1 \wedge e_2$. So the map sends the basis $1, i, j, k$ to the basis $1, e_1, e_2, e_1 \wedge e_2$ of $\Lambda(\mathbb{R}^2)$. It is not multiplicative: $i \cdot i = -1$, but $e_1 \wedge e_1 = 0$. The formula of the theorem agrees with this: $\iota(e_1)\iota(e_1) = -1$ maps to $e_1 \wedge e_1 + \frac12 B(e_1, e_1) = -1$.

**Example (A pair that is not orthogonal).** Let $Q(x, y) = xy$ on $\mathbb{R}^2$, so $Q(e_1) = Q(e_2) = 0$ and $B(e_1, e_2) = 1$. Then $\iota(e_1)\iota(e_2) \mapsto e_1 \wedge e_2 + \frac12$ and $\iota(e_2)\iota(e_1) \mapsto -e_1 \wedge e_2 + \frac12$. The sum of the two images is $1$, which is the image of $\iota(e_1)\iota(e_2) + \iota(e_2)\iota(e_1) = B(e_1, e_2) = 1$.

**Example (The even parts of the plane).** Let $Q(x, y) = x^2 + y^2$ on $\mathbb{R}^2$. Then $\mathrm{Cl}^0(Q)$ has the basis $1, e_1 e_2$, and $(e_1 e_2)^2 = -e_1^2 e_2^2 = -1$. So $\mathrm{Cl}^0(Q) \cong \mathbb{C}$. For $-Q$ the same computation gives $(e_1 e_2)^2 = -(-1)(-1) = -1$, so $\mathrm{Cl}^0(-Q) \cong \mathbb{C}$ too. The isomorphism $\sigma$ sends $e_1 e_2$ to $-e_1 e_2$, so under these identifications it is the complex conjugation.

### The library around it

The file `Mathlib.LinearAlgebra.CliffordAlgebra.Contraction` holds the contractions, the change of form and the theorem of Chevalley. The rules `CliffordAlgebra.contractLeft_ι` and `CliffordAlgebra.contractLeft_ι_mul` are the rules of the definition of the contraction. The auxiliary lemma `CliffordAlgebra.changeForm.associated_neg_proof` is the computation $F(x, x) = -Q(x)$ for $F = -\frac12 B$ of the proof of the theorem.

The file `Mathlib.LinearAlgebra.CliffordAlgebra.Even` holds the universal property of the even part, and `Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv` holds the isomorphisms `CliffordAlgebra.equivEven` of Section 2 and `CliffordAlgebra.evenEquivEvenNeg` of this section.

### Exercises

1. (A) Show that $\delta_d$ maps $\mathrm{Cl}^0(Q)$ into $\mathrm{Cl}^1(Q)$ and $\mathrm{Cl}^1(Q)$ into $\mathrm{Cl}^0(Q)$. Hint: use the one-sided induction.
2. (A) Show that $\delta^{r}_d(\iota(a)) = d(a)$ and $\delta^{r}_d(\iota(a)\iota(b)) = d(b)\, \iota(a) - d(a)\, \iota(b)$. Hint: use the rule for the right contraction.
3. (A) Show that an even homomorphism satisfies $f(m_1, m_2) + f(m_2, m_1) = B(m_1, m_2)$. Hint: expand $f(m_1 + m_2, m_1 + m_2)$.
4. (B) Show that $\delta_d(x y) = \delta_d(x)\, y + \alpha(x)\, \delta_d(y)$ for all $x, y \in \mathrm{Cl}(Q)$, with the grade involution $\alpha$. Hint: use the one-sided induction on $x$.
5. (B) Show that $\lambda_F(\iota(x)\iota(y)\iota(z)) = \iota'(x)\iota'(y)\iota'(z) - F(y, z)\, \iota'(x) + F(x, z)\, \iota'(y) - F(x, y)\, \iota'(z)$.
6. (B) Show that $\lambda_F \circ \alpha = \alpha' \circ \lambda_F$, with the grade involutions $\alpha$ of $\mathrm{Cl}(Q)$ and $\alpha'$ of $\mathrm{Cl}(Q')$. Hint: first show that $\alpha'(\delta_d(y)) = -\delta_d(\alpha'(y))$.
7. (C) Let $M$ be free with a basis $(e_i)_{i \in I}$ and a total order on $I$. Define the bilinear form $F$ by $F(e_i, e_i) = -Q(e_i)$, $F(e_i, e_j) = -B(e_i, e_j)$ for $i < j$ and $F(e_i, e_j) = 0$ for $i > j$. Show that $F(x, x) = -Q(x)$. Deduce that $\mathrm{Cl}(Q) \cong \Lambda(M)$ as modules over any commutative ring, and that $\mathrm{Cl}(Q)$ is free of rank $2^n$ when $M$ is free of rank $n$.
8. (B) Let $Q = x^2 + y^2 + z^2$ on $\mathbb{R}^3$. Use the proposition on the even parts of $Q$ and $-Q$ and Exercise 6 of Section 2 to show that $\mathrm{Cl}^0(Q) \cong \mathbb{H}$.

### Notes and history

The linear isomorphism of the theorem is often called the Chevalley map, or the quantization map, since it identifies the Clifford algebra with the exterior algebra with a changed product. The construction through the contraction and the maps $\lambda_F$ follows Bourbaki, Algebra, Chapter 9. The docstring of the Mathlib file also cites the notes of Grinberg on Clifford algebras. The universal property of the even part is less common in textbooks, and Mathlib uses it to build the inverse maps of this section without a basis.

### Reference

<?reference?>

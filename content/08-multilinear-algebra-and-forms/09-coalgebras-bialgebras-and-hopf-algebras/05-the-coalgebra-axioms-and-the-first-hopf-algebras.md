---
title: The coalgebra axioms and the first Hopf algebras
kind: theory
modules:
  - Mathlib.RingTheory.Coalgebra.Basic
  - Mathlib.RingTheory.Coalgebra.Quotient
  - Mathlib.RingTheory.Bialgebra.Basic
  - Mathlib.RingTheory.Bialgebra.MonoidAlgebra
  - Mathlib.RingTheory.HopfAlgebra.Basic
  - Mathlib.RingTheory.HopfAlgebra.Primitive
explains:
  E3: [Coalgebra]
  E2: [Coalgebra.Quotient.mkQCoalgHom, CommSemiring.toBialgebra, LaurentPolynomial.instBialgebra, HopfAlgebra.ofConvInverse, HopfAlgebra.ofAlgHom, Bialgebra.IsPrimitiveElem.antipode]
  E1: auto
lower:
  Coalgebra.Quotient.mkQCoalgHom: "the projection onto the quotient coalgebra by a Submodule.IsCoideal, as a CoalgHom"
  CommSemiring.toBialgebra: "the smallest example of Bialgebra, the ring over itself, which extends CommSemiring.toCoalgebra"
  LaurentPolynomial.instBialgebra: "the case of AddMonoidAlgebra.instBialgebra for the additive group of integers"
  HopfAlgebra.ofConvInverse: "a constructor of HopfAlgebra from the two antipode axioms in the convolution algebra"
  HopfAlgebra.ofAlgHom: "the form of HopfAlgebra.ofConvInverse for a commutative bialgebra, with equalities of algebra maps"
  Bialgebra.IsPrimitiveElem.antipode: "a corollary of Bialgebra.IsPrimitiveElem.antipode_eq_neg, since the primitive elements are closed under negation"
families: []
requires: [V08.C02, V06.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The coalgebra axioms and the first Hopf algebras

### Overview

Sections 1 to 4 describe the library of coalgebras, bialgebras and Hopf algebras. This section gives the theory behind the first definitions in the form of a textbook. It states the coalgebra axioms as equations of linear maps and checks them on the main examples. It shows that the dual of a coalgebra is an algebra. This explains the axioms: they are the axioms of an algebra, read backwards.

The section then builds new structures from old ones. A coideal gives a quotient coalgebra, and the projection is a coalgebra map. The ring $R$ is a bialgebra over itself, and the Laurent polynomials over a bialgebra form a bialgebra. A Hopf algebra structure is a convolution inverse of the identity, so it is unique. For a commutative bialgebra, it is enough to give an algebra map $S$ and to check the axioms on generators. This gives the Hopf algebras $R[t]$ and $R[T, T^{-1}]$. The section ends with the antipode of a primitive element.

Throughout, $R$ is a commutative ring, $\otimes$ is $\otimes_R$, and $\alpha : (C \otimes C) \otimes C \to C \otimes (C \otimes C)$ is the associativity map of Chapter 2.

### Definitions

**Definition (Coalgebra).** A coalgebra over $R$ is an $R$-module $C$ with two linear maps, the comultiplication $\Delta : C \to C \otimes C$ and the counit $\varepsilon : C \to R$, such that
$$\alpha \circ (\Delta \otimes \mathrm{id}) \circ \Delta = (\mathrm{id} \otimes \Delta) \circ \Delta, \qquad (\varepsilon \otimes \mathrm{id})(\Delta c) = 1 \otimes c, \qquad (\mathrm{id} \otimes \varepsilon)(\Delta c) = c \otimes 1$$
for all $c \in C$. The first equation is coassociativity, and the other two are the counit laws. In the second, $1 \otimes c$ lies in $R \otimes C$. In the third, $c \otimes 1$ lies in $C \otimes R$.

An algebra is a module $A$ with a multiplication $A \otimes A \to A$ and a unit $R \to A$, and its axioms are equations between maps built from these two. The coalgebra axioms are the same equations with every arrow reversed. With the Sweedler notation $\Delta c = \sum c_{(1)} \otimes c_{(2)}$ of Section 1, the counit laws read $\sum \varepsilon(c_{(1)})\, c_{(2)} = c = \sum c_{(1)}\, \varepsilon(c_{(2)})$.

::: mathlib
`Coalgebra` · `Mathlib.RingTheory.Coalgebra.Basic`

`Coalgebra R A` extends `CoalgebraStruct R A`, which holds the maps `CoalgebraStruct.comul` and `CoalgebraStruct.counit`. The axioms are the fields `Coalgebra.coassoc`, `Coalgebra.rTensor_counit_comp_comul` and `Coalgebra.lTensor_counit_comp_comul`, all equalities of linear maps. The second field has the right side `TensorProduct.mk R R A 1`, the map $a \mapsto 1 \otimes a$. The class asks only for a commutative semiring $R$ and an additive commutative monoid $A$.

<?decl Coalgebra?>
:::

**Definition (Coideal).** A submodule $I$ of a coalgebra $C$ is a coideal if $\varepsilon(I) = 0$ and $\Delta(I)$ lies in the sum of the images of $I \otimes C$ and $C \otimes I$ in $C \otimes C$.

The coideals play the role for coalgebras that the ideals play for rings. Let $\pi : C \to C / I$ be the projection. By the right exactness of the tensor product (Chapter 2, Section 2), applied in each factor, the kernel of $\pi \otimes \pi$ is the sum of the images of $I \otimes C$ and $C \otimes I$. So the second condition says that $(\pi \otimes \pi)(\Delta x) = 0$ for $x \in I$. The library takes this form as the definition `Submodule.IsCoideal`, and `Submodule.isCoideal_iff_comul_mem` gives the form above.

**Definition (Quotient coalgebra).** Let $I$ be a coideal of $C$ and $\pi : C \to C / I$ the projection. The quotient coalgebra is $C / I$ with the maps
$$\bar\Delta(\pi c) = (\pi \otimes \pi)(\Delta c), \qquad \bar\varepsilon(\pi c) = \varepsilon(c).$$

A coalgebra map $f : C \to D$ is a linear map with $(f \otimes f) \circ \Delta_C = \Delta_D \circ f$ and $\varepsilon_D \circ f = \varepsilon_C$ (Section 1). The proposition below shows that $\bar\Delta$ and $\bar\varepsilon$ are well defined, that they make $C / I$ a coalgebra, and that $\pi$ is a coalgebra map.

::: mathlib
`Coalgebra.Quotient.mkQCoalgHom` · `Mathlib.RingTheory.Coalgebra.Quotient`

For `I : Submodule R C` with `[I.IsCoideal]`, the projection `Submodule.mkQ I` as a term of `C →ₗc[R] C ⧸ I`. Its value is the class of `x` (`Coalgebra.Quotient.mkQCoalgHom_apply`). The file needs `CommRing R` and an additive group `C`, since quotient modules need negation. The two equations of the definition are `Coalgebra.Quotient.comul_comp_mkQ` and `Coalgebra.Quotient.counit_comp_mkQ`.

<?decl Coalgebra.Quotient.mkQCoalgHom?>
:::

**Definition (Hopf algebra by a convolution inverse).** Let $A$ be a bialgebra over $R$, with the multiplication $\mu$ and the unit $\eta : R \to A$. A linear map $S : A \to A$ with
$$S * \mathrm{id} = \eta \circ \varepsilon = \mathrm{id} * S$$
in the convolution algebra $\mathrm{End}(A)$ of Section 3 is an antipode, and it makes $A$ a Hopf algebra.

The convolution product is $f * g = \mu \circ (f \otimes g) \circ \Delta$, with the unit $\eta \circ \varepsilon$. So the two equations say that $S$ is a two-sided inverse of $\mathrm{id}$ in this monoid. This point of view gives the uniqueness of the antipode below.

::: mathlib
`HopfAlgebra.ofConvInverse` · `Mathlib.RingTheory.HopfAlgebra.Basic`

It takes `antipode : A →ₗ[R] A` and the two equations `toConv antipode * toConv LinearMap.id = 1` and `toConv LinearMap.id * toConv antipode = 1` on the type synonym `WithConv`, and it gives `HopfAlgebra R A`. It is an abbreviation, so the antipode of the result is the given map by definition. The axioms of the class are `HopfAlgebra.mul_antipode_rTensor_comul` and `HopfAlgebra.mul_antipode_lTensor_comul`.

<?decl HopfAlgebra.ofConvInverse?>
:::

**Definition (Hopf algebra by an algebra map).** Let $A$ be a commutative bialgebra. An algebra map $S : A \to A$ is an antipode if the two maps
$$a \mapsto \sum S(a_{(1)})\, a_{(2)}, \qquad a \mapsto \sum a_{(1)}\, S(a_{(2)})$$
are both equal to $\eta \circ \varepsilon$.

For commutative $A$ these two maps are algebra maps, as a proposition below shows. So the equations need to be checked only on a set of generators of the algebra $A$. This is the usual way to give the antipode of a commutative Hopf algebra that is presented by generators.

::: mathlib
`HopfAlgebra.ofAlgHom` · `Mathlib.RingTheory.HopfAlgebra.Basic`

It needs `CommSemiring A` and takes `antipode : A →ₐ[R] A`. The two hypotheses are equalities of algebra maps $A \to A$. The first says that `Bialgebra.comulAlgHom R A` followed by `Algebra.TensorProduct.lift antipode (AlgHom.id R A) _` equals `Bialgebra.counitAlgHom R A` followed by `Algebra.ofId R A`. The second swaps the two factors of the lift. The definition calls `HopfAlgebra.ofConvInverse`.

<?decl HopfAlgebra.ofAlgHom?>
:::

### Theorems and proofs

**Proposition (The dual algebra).** Let $C$ be a coalgebra. The dual $C^* = \mathrm{Hom}(C, R)$ is an $R$-algebra with the product $(f g)(c) = \sum f(c_{(1)})\, g(c_{(2)})$ and the unit $\varepsilon$.

*Proof.* The product is $f g = m \circ (f \otimes g) \circ \Delta$, where $m : R \otimes R \to R$ is the multiplication. It is bilinear in $f$ and $g$. For three forms $f, g, h$, the value $((f g) h)(c)$ is the image of $(\Delta \otimes \mathrm{id})(\Delta c)$ under $f \otimes g \otimes h$ followed by the multiplication of $R$. The value $(f (g h))(c)$ is the image of $(\mathrm{id} \otimes \Delta)(\Delta c)$ in the same way. These two elements agree under $\alpha$ by coassociativity, so $(f g) h = f (g h)$. By the first counit law, $(\varepsilon g)(c) = \sum \varepsilon(c_{(1)})\, g(c_{(2)}) = g\big(\sum \varepsilon(c_{(1)})\, c_{(2)}\big) = g(c)$. The second counit law gives $f \varepsilon = f$ in the same way. $\square$

This is the convolution algebra of Section 3 in the case $A = R$. The proof shows the role of each axiom: coassociativity makes the dual product associative, and the counit laws make $\varepsilon$ its unit.

**Proposition (Quotient coalgebra).** Let $I$ be a coideal of a coalgebra $C$. Then $\bar\Delta$ and $\bar\varepsilon$ are well defined, $C / I$ is a coalgebra, and $\pi$ is a coalgebra map.

*Proof.* The linear map $(\pi \otimes \pi) \circ \Delta$ vanishes on $I$ by the coideal condition, so it factors through $\pi$. This factor is $\bar\Delta$. In the same way $\varepsilon$ factors through $\pi$, since $\varepsilon(I) = 0$. The equations $\bar\Delta \circ \pi = (\pi \otimes \pi) \circ \Delta$ and $\bar\varepsilon \circ \pi = \varepsilon$ say that $\pi$ is a coalgebra map. The map $\pi$ is surjective, so it is enough to check the axioms on the elements $\pi c$. Both sides of coassociativity send $\pi c$ to the image under $\pi \otimes \pi \otimes \pi$ of the two equal sides for $c$. For the counit, $(\bar\varepsilon \otimes \mathrm{id})(\bar\Delta(\pi c)) = (\mathrm{id} \otimes \pi)\big((\varepsilon \otimes \mathrm{id})(\Delta c)\big) = (\mathrm{id} \otimes \pi)(1 \otimes c) = 1 \otimes \pi c$, and the other law is the same. $\square$

**Proposition (The ring as a bialgebra).** The ring $R$ is a bialgebra over itself, with $\Delta(r) = 1 \otimes r$ and $\varepsilon = \mathrm{id}$.

*Proof.* In $R \otimes R$, $1 \otimes r = r (1 \otimes 1) = r \otimes 1$. Both sides of coassociativity send $r$ to $r (1 \otimes 1 \otimes 1)$, and both counit laws hold since $1 \otimes r = r \otimes 1$. The map $\Delta$ is multiplicative, since $(1 \otimes r)(1 \otimes s) = 1 \otimes r s$, and $\Delta(1) = 1 \otimes 1$. The counit $\varepsilon = \mathrm{id}$ is an algebra map. $\square$

The ring $R$ is the terminal coalgebra of Section 1. Its antipode is the identity (`CommSemiring.toHopfAlgebra`, `CommSemiring.antipode_eq_id`).

**Proposition (Laurent polynomials).** Let $A$ be a bialgebra over $R$. The Laurent polynomials $A[T, T^{-1}]$ form a bialgebra over $R$ with
$$\Delta(a T^n) = \sum a_{(1)} T^n \otimes a_{(2)} T^n, \qquad \varepsilon(a T^n) = \varepsilon(a).$$
In particular $\Delta(T^n) = T^n \otimes T^n$ and $\varepsilon(T^n) = 1$ for all $n \in \mathbb{Z}$.

*Proof idea.* The ring $A[T, T^{-1}]$ is the monoid algebra $A[\mathbb{Z}]$ of the additive group $\mathbb{Z}$, and $T^n$ is the basis element of $n$. Section 4 makes $A[M]$ a bialgebra for each monoid $M$, and the formulas above are the formulas of that section for $M = \mathbb{Z}$. The last claim uses $\Delta(1) = 1 \otimes 1$ and $\varepsilon(1) = 1$ in $A$.

**Proposition (Uniqueness of the antipode).** A bialgebra has at most one antipode.

*Proof.* Let $S$ and $S'$ be antipodes of $A$. In the monoid $\mathrm{End}(A)$ with the convolution product, $S = S * (\mathrm{id} * S') = (S * \mathrm{id}) * S' = S'$. $\square$

So a Hopf algebra structure is a property of a bialgebra, and not extra data.

**Proposition (The commutative case).** Let $A$ be a commutative bialgebra and $S : A \to A$ an algebra map. Then $S * \mathrm{id}$ and $\mathrm{id} * S$ are algebra maps. So if they agree with $\eta \circ \varepsilon$ on a set of generators of the algebra $A$, then $S$ is an antipode.

*Proof.* Since $A$ is commutative, the map $A \otimes A \to A$, $a \otimes b \mapsto S(a)\, b$, is an algebra map. It is the map of Chapter 2, Section 4 from the tensor product of algebras, given by $S$ and $\mathrm{id}$. The map $\Delta$ is an algebra map, since $A$ is a bialgebra. So their composite $S * \mathrm{id}$ is an algebra map, and so is $\eta \circ \varepsilon$. Two algebra maps that agree on a set of generators are equal. The same argument works for $\mathrm{id} * S$. $\square$

**Proposition (Antipode of a primitive element).** Let $A$ be a Hopf algebra over $R$ that is a ring, and let $a \in A$ be primitive: $\Delta a = 1 \otimes a + a \otimes 1$ and $\varepsilon(a) = 0$. Then $S(a) = -a$, and $S(a)$ is primitive.

*Proof.* Apply the first antipode axiom to $a$: $S(1)\, a + S(a) \cdot 1 = \varepsilon(a) \cdot 1 = 0$. Since $S(1) = 1$ (Section 3), $S(a) = -a$. The primitive elements form a submodule, so $-a$ is primitive. $\square$

::: mathlib
`Bialgebra.IsPrimitiveElem.antipode` · `Mathlib.RingTheory.HopfAlgebra.Primitive`

From `ha : Bialgebra.IsPrimitiveElem R a` it gives `Bialgebra.IsPrimitiveElem R (antipode R a)`. The proof rewrites with `Bialgebra.IsPrimitiveElem.antipode_eq_neg` of Section 4 and uses the closure under negation. The lemma `Bialgebra.IsPrimitiveElem.antipode_antipode` then gives $S(S(a)) = a$.

<?decl Bialgebra.IsPrimitiveElem.antipode?>
:::

### Examples

**Example (The coalgebra of a set).** Let $X$ be a set and $C = R^{(X)}$ the free module on $X$. Put $\Delta(x) = x \otimes x$ and $\varepsilon(x) = 1$ for $x \in X$, and extend linearly. Both sides of coassociativity send $x$ to $x \otimes x \otimes x$. The counit laws hold, since $(\varepsilon \otimes \mathrm{id})(x \otimes x) = 1 \otimes x$ and $(\mathrm{id} \otimes \varepsilon)(x \otimes x) = x \otimes 1$. So $C$ is a coalgebra. For a monoid $M$, this is the coalgebra of the monoid algebra $R[M]$ of Section 4. When $X$ is finite, the dual algebra $C^*$ is the algebra $R^X$ of functions with the pointwise product. Indeed $(f g)(x) = f(x)\, g(x)$, and the unit $\varepsilon$ is the constant function $1$.

**Example (The binomial coalgebra).** Let $C = R[t]$, with the basis $t^n$, and put
$$\Delta(t^n) = \sum_{k=0}^{n} \binom{n}{k} t^k \otimes t^{n-k}, \qquad \varepsilon(t^n) = \begin{cases} 1 & n = 0, \\ 0 & n > 0. \end{cases}$$
This $\Delta$ is the algebra map with $\Delta(t) = t \otimes 1 + 1 \otimes t$, since $(t \otimes 1 + 1 \otimes t)^n$ expands by the binomial theorem. Both sides of coassociativity send $t^n$ to $\sum c_{ijk}\, t^i \otimes t^j \otimes t^k$, the sum over $i + j + k = n$, with $c_{ijk} = \binom{n}{i} \binom{n-i}{j} = \binom{n}{i+j} \binom{i+j}{i}$. Both products are $\frac{n!}{i!\, j!\, k!}$. For the first counit law, only the term $k = 0$ survives, and $(\varepsilon \otimes \mathrm{id})(\Delta t^n) = 1 \otimes t^n$. Over $\mathbb{Q}$, let $\lambda_n \in C^*$ be the form with $\lambda_n(t^m) = 1$ for $m = n$ and $0$ otherwise. Then $(\lambda_i \lambda_j)(t^m) = \binom{m}{i}$ for $m = i + j$ and $0$ otherwise, so $\lambda_i \lambda_j = \binom{i+j}{i} \lambda_{i+j}$. The span of the $\lambda_n$ is a subalgebra of $C^*$, and $\lambda_n \mapsto x^n / n!$ is an isomorphism of it with $\mathbb{Q}[x]$.

**Example (A coideal of the coalgebra of a set).** In the coalgebra of a set $X$, let $x, y \in X$ and $I = R (x - y)$. Then $\varepsilon(x - y) = 1 - 1 = 0$ and
$$\Delta(x - y) = x \otimes x - y \otimes y = (x - y) \otimes x + y \otimes (x - y),$$
which lies in the sum of the images of $I \otimes C$ and $C \otimes I$. So $I$ is a coideal. The quotient $C / I$ is the coalgebra of the set that $X$ gives when $x$ and $y$ are identified.

**Counterexample (Not a coideal).** In the binomial coalgebra over $\mathbb{Q}$ let $I = \mathbb{Q} t^2$. Then $\varepsilon(t^2) = 0$, but
$$\Delta(t^2) = t^2 \otimes 1 + 2\, t \otimes t + 1 \otimes t^2.$$
The tensors $t^i \otimes t^j$ form a basis of $C \otimes C$. The images of $I \otimes C$ and $C \otimes I$ are spanned by the $t^2 \otimes t^j$ and the $t^i \otimes t^2$, and $2\, t \otimes t$ is not in their sum. So $I$ is not a coideal, and the condition $\varepsilon(I) = 0$ alone is not sufficient. In contrast, $\mathbb{Q} t$ is a coideal, since $\varepsilon(t) = 0$ and $\Delta(t) = t \otimes 1 + 1 \otimes t$.

**Example (The Hopf algebra of the additive group).** Let $A = R[t]$ be the polynomial ring with the binomial coalgebra structure. Its $\Delta$ and $\varepsilon$ are algebra maps, so $A$ is a bialgebra, and $t$ is primitive. Let $S$ be the algebra map with $S(t) = -t$. The algebra $A$ is commutative and generated by $t$. On the generator, $\sum S(t_{(1)})\, t_{(2)} = S(t) \cdot 1 + S(1)\, t = -t + t = 0 = \varepsilon(t)$. The other map gives $t \cdot S(1) + 1 \cdot S(t) = 0$ in the same way. By the proposition on the commutative case, $S$ is the antipode, and $S(t^n) = (-t)^n$. This agrees with the proposition on primitive elements. The symmetric algebra of Section 2 is the same construction for a module in place of $R$ (`SymmetricAlgebra.comul_ι`).

**Example (The Hopf algebra of the multiplicative group).** In $R[T, T^{-1}]$, the case $A = R$ of the proposition on Laurent polynomials, there is an algebra map $S$ with $S(T) = T^{-1}$ and $S(T^{-1}) = T$, since $T^{-1}$ is a unit. The algebra is commutative and generated by $T$ and $T^{-1}$. On these generators, $S(T)\, T = T^{-1} T = 1 = \varepsilon(T)$ and $S(T^{-1})\, T^{-1} = T T^{-1} = 1 = \varepsilon(T^{-1})$. The other map gives the same products in the other order. So $S$ is the antipode, with $S(T^n) = T^{-n}$, as in Section 4.

### The library around it

The coalgebra class and its first examples are in `Mathlib.RingTheory.Coalgebra.Basic`, and the quotients by coideals are in `Mathlib.RingTheory.Coalgebra.Quotient`. The bialgebras and the Hopf algebras are in the files of Sections 2 to 4. The class `Bialgebra` states its axioms as equalities of bilinear maps, and `Bialgebra.mk'` builds a bialgebra from the pointwise axioms.

- `CommSemiring.toBialgebra`: the instance `Bialgebra R R` for a commutative semiring $R$, which extends the coalgebra `CommSemiring.toCoalgebra` with $\Delta r = 1 \otimes r$ (`CommSemiring.comul_apply`) and $\varepsilon = \mathrm{id}$ (`CommSemiring.counit_apply`).
- `LaurentPolynomial.instBialgebra`: for a bialgebra $A$ over $R$, the bialgebra structure on the Laurent polynomials over $A$, obtained from `AddMonoidAlgebra.instBialgebra` for the group $\mathbb{Z}$. The values on `LaurentPolynomial.T` are `LaurentPolynomial.comul_T` and `LaurentPolynomial.counit_T`.

### Exercises

1. (A) Let $C$ be the free module with the basis $x, y$, with $\Delta(x) = x \otimes x$, $\Delta(y) = y \otimes y$ and $\varepsilon(x) = \varepsilon(y) = 1$. Compute the products of the dual basis forms in $C^*$, and show that $C^* \cong R \times R$ as algebras. Hint: the coalgebra of a set.
2. (A) In the binomial coalgebra, compute $\Delta(t^3)$ and check both counit laws for $t^3$. Hint: the coefficients are $\binom{3}{k}$.
3. (A) Let $A$ be a Hopf algebra and $g \in A$ group-like: $\Delta g = g \otimes g$ and $\varepsilon(g) = 1$. Show that $S(g)\, g = 1 = g\, S(g)$. Hint: apply the two antipode axioms to $g$.
4. (A) In the Hopf algebra $R[t]$ of the additive group, check $\sum S(c_{(1)})\, c_{(2)} = \varepsilon(c)$ for $c = t^2$ by direct computation. Hint: $S(t^2) = t^2$.
5. (B) Let $X$ be a nonempty set. Show that $\ker \varepsilon$ is a coideal of the coalgebra of $X$, and that the quotient is the coalgebra $R$. Hint: fix $x_0 \in X$; the elements $x - x_0$ span $\ker \varepsilon$.
6. (B) Let $K$ be a field and $f : C \to D$ a coalgebra map of $K$-coalgebras. Show that $\ker f$ is a coideal. Hint: over a field, the kernel of $f \otimes f$ is the sum of the images of $\ker f \otimes C$ and $C \otimes \ker f$.
7. (C) Let $C$ be a coalgebra that is free with the finite basis $e_1, \dots, e_n$, and write $\Delta(e_k) = \sum_{i, j} c^k_{ij}\, e_i \otimes e_j$. Show that the dual basis forms multiply as $\lambda_i \lambda_j = \sum_k c^k_{ij} \lambda_k$. Show that coassociativity of $\Delta$ is equivalent to associativity of this product. Hint: evaluate both sides on $e_k$.

### Notes and history

Coalgebras and Hopf algebras arose in algebraic topology, from the cohomology of Lie groups, and in the theory of algebraic groups. The coordinate ring of an affine algebraic group is a commutative Hopf algebra. The two Hopf algebras $R[t]$ and $R[T, T^{-1}]$ of this section are the coordinate rings of the additive and of the multiplicative group. Standard texts are the books of Sweedler, of Abe and of Montgomery.

### Reference

<?reference?>

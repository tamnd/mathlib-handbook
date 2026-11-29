---
title: Products of families of types
kind: theory
modules:
  - Mathlib.Logic.Equiv.Basic
  - Mathlib.Logic.Equiv.Prod
explains:
  E2: [Equiv.piCongrRight, Equiv.piCongrLeft, Equiv.sumPiEquivProdPi]
  E1: auto
lower:
  Equiv.piCongrRight: "a basic construction of Equiv: a family of equivalences of the factors gives an equivalence of the products, a step of Equiv.piCongr"
  Equiv.piCongrLeft: "a basic construction of Equiv: the reindexing of a product along an equivalence of index types, a step of Equiv.piCongr"
  Equiv.sumPiEquivProdPi: "the dependent form of Equiv.sumArrowEquivProdArrow: a product over a sum of index types is a pair of products"
families: []
requires: [V01.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Products of families of types

### Overview

A textbook writes $\prod_{i \in I} X_i$ for the product of a family of sets, the set of families $(x_i)_{i \in I}$ with $x_i \in X_i$ for each $i$. In Lean, a family of types is a function $\beta : \iota \to \mathrm{Type}$, and its product is the type of dependent functions $\forall i, \beta\ i$. An element $f$ of this type picks a value $f(i)$ in the factor $\beta\ i$ for each index $i$. When all the factors are the same type $\gamma$, the product is the function type $\iota \to \gamma$.

The product has three natural operations on equivalences. The first changes each factor along an equivalence and keeps the index. The second changes the index along an equivalence and keeps the factors. The third cuts the index type into two parts and splits the product into two products. This section defines the three operations, proves that each one is an equivalence, and uses them to prove that a finite product of finite types has the product of the sizes as its size. It also explains the one point where dependent types make the formal proof harder than the paper proof: the change of the index needs a transport of values along an equation of indices.

Section 5 of this chapter lists many more equivalences of type constructors. This section gives the theory behind the equivalences of products.

### Definitions

**Definition (Product of a family).** Let $\iota$ be a type and let $\beta : \iota \to \mathrm{Type}$ be a family of types. The *product* $\prod_{i : \iota} \beta\ i$ is the type $\forall i, \beta\ i$ of dependent functions. Two elements $f$ and $g$ are equal when $f(i) = g(i)$ for every $i$, by function extensionality.

**Definition (Change of the factors).** Let $\beta, \gamma : \iota \to \mathrm{Type}$, and let $F_i : \beta\ i \simeq \gamma\ i$ be an equivalence for each $i$. The *change of the factors* is the map
$$\prod_{i} \beta\ i \to \prod_{i} \gamma\ i, \qquad f \mapsto (i \mapsto F_i(f(i))),$$
with the inverse $g \mapsto (i \mapsto F_i^{-1}(g(i)))$. It applies $F_i$ in each coordinate, so two families of factors that are equivalent one by one have equivalent products.

**Definition (Change of the index).** Let $e : \alpha \simeq \beta$, and let $P : \beta \to \mathrm{Type}$ be a family over $\beta$. The *change of the index* is the map
$$\prod_{a : \alpha} P(e(a)) \to \prod_{b : \beta} P(b)$$
that sends $f$ to the family $b \mapsto f(e^{-1}(b))$, with the inverse $g \mapsto (a \mapsto g(e(a)))$. It renames the coordinates of a product along a bijection of the index types.

The formula $b \mapsto f(e^{-1}(b))$ needs one comment. The value $f(e^{-1}(b))$ lies in $P(e(e^{-1}(b)))$, and the target asks for a value in $P(b)$. The two types are equal because $e(e^{-1}(b)) = b$, but this equation is a theorem, not a definitional equality. So the definition must transport the value along the equation. On paper the transport is invisible. In Lean it is a cast, and the lemmas of the library hide it in most uses.

**Definition (Product over a sum).** Let $\iota$ and $\iota'$ be types, and let $\pi : \iota \oplus \iota' \to \mathrm{Type}$ be a family over their sum. The *split* of a product over the sum is the map
$$\prod_{t : \iota \oplus \iota'} \pi(t) \to (\prod_{i : \iota} \pi(\mathrm{inl}\ i)) \times (\prod_{i' : \iota'} \pi(\mathrm{inr}\ i')), \qquad f \mapsto (i \mapsto f(\mathrm{inl}\ i),\ i' \mapsto f(\mathrm{inr}\ i')).$$
Its inverse takes a pair $(g, h)$ to the function defined by cases: $g$ on the left summand and $h$ on the right summand. It states that the coordinates of a product over a disjoint union fall into two groups.

### Theorems and proofs

**Proposition (Change of the factors).** The change of the factors is an equivalence. For the identity equivalences $F_i = \mathrm{refl}$ it is the identity, and for two families $F_i : \beta\ i \simeq \gamma\ i$ and $G_i : \gamma\ i \simeq \delta\ i$ the change along $F_i \cdot G_i$ is the composite of the two changes.

*Proof.* For $f$ in the product and each $i$, the left inverse law of $F_i$ gives $F_i^{-1}(F_i(f(i))) = f(i)$. So the composite of the map and its inverse sends $f$ to a family that agrees with $f$ at every index, and extensionality gives equality. The other inverse law is the same with $F_i(F_i^{-1}(g(i))) = g(i)$. The two last claims hold coordinate by coordinate: $\mathrm{refl}(f(i)) = f(i)$ and $G_i(F_i(f(i)))$ is the value of $F_i \cdot G_i$ at $f(i)$. $\square$

**Theorem (Change of the index).** Let $e : \alpha \simeq \beta$ and $P : \beta \to \mathrm{Type}$. The change of the index is an equivalence. Its value at $f$ satisfies $(\text{change of } f)(e(a)) = f(a)$ for every $a : \alpha$, and its inverse sends $g$ to $a \mapsto g(e(a))$.

*Proof.* Write $u(f)(b) = f(e^{-1}(b))$, transported along $e(e^{-1}(b)) = b$, and $v(g)(a) = g(e(a))$. For $a : \alpha$, the value $u(f)(e(a))$ is $f(e^{-1}(e(a)))$, transported along $e(e^{-1}(e(a))) = e(a)$. More generally, for every $a'$ with $a' = a$, the value $f(a')$ transported along $e(a') = e(a)$ is $f(a)$: replace $a'$ by $a$, and the transport along $e(a) = e(a)$ does nothing. With $a' = e^{-1}(e(a))$ this gives $u(f)(e(a)) = f(a)$. This is the claim on values, and it gives $v(u(f))(a) = u(f)(e(a)) = f(a)$, the first inverse law. For the second law, $u(v(g))(b)$ is $g(e(e^{-1}(b)))$ transported along $e(e^{-1}(b)) = b$, and a transport of $g(x)$ along $x = b$ is $g(b)$. So $u(v(g)) = g$ by extensionality. $\square$

The proof shows the rule for transports: a value of a dependent function $g(x)$, transported along an equation $x = b$, is $g(b)$. The proof never needs to compute a transport of an arbitrary value. It only meets transports of values of a function at the two ends of an equation.

**Corollary (Change of the index and of the factors).** Let $e : \alpha \simeq \beta$, let $W : \alpha \to \mathrm{Type}$ and $Z : \beta \to \mathrm{Type}$, and let $h_a : W(a) \simeq Z(e(a))$ for each $a$. Then $\prod_a W(a) \simeq \prod_b Z(b)$, by an equivalence that sends $f$ to a family whose value at $e(a)$ is $h_a(f(a))$.

*Proof.* First change the factors along $h_a$, to get $\prod_a Z(e(a))$. Then change the index along $e$. The formula for the value at $e(a)$ follows from the two previous results. $\square$

**Theorem (Product over a sum).** The split of a product over a sum is an equivalence.

*Proof.* Let $f$ be in the product over $\iota \oplus \iota'$, and let $f'$ be the function defined by cases from the pair $(i \mapsto f(\mathrm{inl}\ i),\ i' \mapsto f(\mathrm{inr}\ i'))$. Every element of $\iota \oplus \iota'$ is $\mathrm{inl}\ i$ or $\mathrm{inr}\ i'$. In the first case $f'(\mathrm{inl}\ i) = f(\mathrm{inl}\ i)$ by the definition by cases, and the second case is the same. So $f' = f$ by extensionality. Conversely, a pair $(g, h)$ gives the function by cases, and its restrictions to the two summands are $g$ and $h$ by the computation rule of the definition by cases. $\square$

**Corollary (Product over an option).** For a family $\beta$ over $\mathrm{Option}\ \alpha$,
$$\prod_{t : \mathrm{Option}\ \alpha} \beta(t) \simeq \beta(\mathrm{none}) \times \prod_{a : \alpha} \beta(\mathrm{some}\ a).$$

*Proof.* The proof of the theorem works with the two cases $\mathrm{none}$ and $\mathrm{some}\ a$ of an option in place of the two summands. The factor over $\mathrm{none}$ is a product over a type with one element, so it is $\beta(\mathrm{none})$ itself. $\square$

**Theorem (Size of a finite product).** Let $\iota$ be a finite type with $n$ elements, and let each factor $\beta\ i$ be finite with $m_i$ elements. Then $\prod_i \beta\ i$ is finite with $\prod_i m_i$ elements.

*Proof.* The proof is by induction on $n$. If $n = 0$, then $\iota$ is empty, and the product has exactly one element, the empty family. The empty product of numbers is $1$, so the claim holds. If $n = k + 1$, choose an equivalence $e : \mathrm{Option}\ \iota' \simeq \iota$ with $\iota'$ a type of $k$ elements, for example $\iota' = \mathrm{Fin}\ k$. The change of the index along $e$ gives $\prod_i \beta\ i \simeq \prod_t \beta(e(t))$. The corollary on options splits the right side as $\beta(e(\mathrm{none})) \times \prod_{a : \iota'} \beta(e(\mathrm{some}\ a))$. By the induction hypothesis the second factor has $\prod_{a} m_{e(\mathrm{some}\ a)}$ elements. The size of a product of two finite types is the product of the sizes, and $e$ is a bijection, so the total is $\prod_i m_i$. $\square$

The proof uses the three operations of the section: the change of the index to bring the index type into a standard form, and the split to peel off one factor. This is the typical use of the reindexing equivalences in Mathlib, where many inductions on finite types follow this pattern.

### Examples

**Example (A product over two indices).** Let $\iota = \mathrm{Bool}$. The product $\prod_{b : \mathrm{Bool}} \beta\ b$ is equivalent to $\beta(\mathrm{false}) \times \beta(\mathrm{true})$, since $\mathrm{Bool}$ is the sum of two types with one element. For a constant family $\beta\ b = \gamma$ this is `Equiv.boolArrowEquivProd`, the equivalence $(\mathrm{Bool} \to \gamma) \simeq \gamma \times \gamma$ of Section 2.

**Example (Shift of each coordinate).** Let $\beta\ i = \mathbb{Z}$ for every $i : \mathbb{N}$, and let $F_i$ be the translation $x \mapsto x + i$, an equivalence $\mathbb{Z} \simeq \mathbb{Z}$ with inverse $x \mapsto x - i$. The change of the factors sends the sequence $(x_0, x_1, x_2, \ldots)$ to $(x_0, x_1 + 1, x_2 + 2, \ldots)$. The inverse sends $(0, 0, 0, \ldots)$ to $(0, -1, -2, \ldots)$.

**Example (Reindexing a tuple).** Let $e : \mathrm{Fin}\ 3 \simeq \mathrm{Fin}\ 3$ be the cycle $0 \mapsto 1$, $1 \mapsto 2$, $2 \mapsto 0$, and let $P$ be the constant family $\mathbb{N}$. The change of the index sends the tuple $f = (f(0), f(1), f(2)) = (10, 20, 30)$ to the tuple $b \mapsto f(e^{-1}(b))$, that is, $(f(2), f(0), f(1)) = (30, 10, 20)$. The rule of the theorem holds: the new tuple takes the value $f(0) = 10$ at the index $e(0) = 1$. For a constant family no transport occurs, because the type $P(b)$ does not depend on $b$.

**Example (Counting a finite product).** Let $\iota = \mathrm{Fin}\ 3$ and let the factors have $2$, $3$ and $4$ elements. The theorem on the size gives $2 \cdot 3 \cdot 4 = 24$ elements. With a constant family of $m$ elements over $n$ indices, the product is the function type $\mathrm{Fin}\ n \to \gamma$, and the theorem gives $m^n$ functions.

**Example (Two halves of a sequence).** A sequence indexed by $\mathbb{N} \oplus \mathbb{N}$ is a pair of sequences: the split sends $f$ to $(n \mapsto f(\mathrm{inl}\ n),\ n \mapsto f(\mathrm{inr}\ n))$. Together with the equivalence between $\mathbb{N} \oplus \mathbb{N}$ and $\mathbb{N}$ that sends the left summand to the even numbers and the right summand to the odd numbers, this splits one sequence into its even and its odd terms.

### The library around it

The definitions of this section are these declarations.

- `Equiv.piCongrRight`: the change of the factors `(∀ a, β₁ a) ≃ (∀ a, β₂ a)` from `F : ∀ a, β₁ a ≃ β₂ a`, with `Equiv.piCongrRight_apply`, `Equiv.piCongrRight_symm_apply` and `Equiv.piCongrRight_refl`; it is defined with `Pi.map`.
- `Equiv.piCongrLeft`: the change of the index `(∀ a, P (e a)) ≃ ∀ b, P b` for `e : α ≃ β`, with `Equiv.piCongrLeft_apply_apply` for the value at `e a`, `Equiv.piCongrLeft_symm_apply` for the inverse and `Equiv.piCongrLeft_apply_eq_cast` for the value at a general point, where the transport appears as a cast.
- `Equiv.sumPiEquivProdPi`: the split of a product over `ι ⊕ ι'`, with `Equiv.sumPiEquivProdPi_apply` and `Equiv.sumPiEquivProdPi_symm_apply`; `Equiv.prodPiEquivSumPi` is the inverse direction for two families given apart.

The variant `Equiv.piCongrLeft'` changes the index in the other direction, `(∀ a, P a) ≃ ∀ b, P (e.symm b)`. The corollary on the change of the index and of the factors is `Equiv.piCongr`, with `Equiv.piCongr_apply_apply` and `Equiv.piCongr_symm_apply`, and `Equiv.piCongr'` takes the equivalences of the factors over $\beta$. For a constant family, `Equiv.arrowCongr` changes both the domain and the codomain of a function type.

Other equivalences of products in `Mathlib.Logic.Equiv.Basic` and `Mathlib.Logic.Equiv.Prod`:

| Equivalence | Statement |
|---|---|
| `Equiv.piOptionEquivProd` | `(∀ a : Option α, β a) ≃ β none × ∀ a : α, β (some a)` |
| `Equiv.piSplitAt` | `(∀ j, β j) ≃ β i × ∀ j : {j // j ≠ i}, β j` |
| `Equiv.piEquivPiSubtypeProd` | a product split along a decidable predicate |
| `Equiv.piComm` | `(∀ a b, φ a b) ≃ ∀ b a, φ a b` |
| `Equiv.piCurry` | functions on a sigma type as functions of two arguments |
| `Equiv.arrowProdEquivProdArrow` | `(∀ i, β i × γ i) ≃ (∀ i, β i) × (∀ i, γ i)` |
| `Equiv.sumArrowEquivProdArrow` | `(α ⊕ β → γ) ≃ (α → γ) × (β → γ)` |

The theorem on the size of a finite product is `Fintype.card_pi`, in `Mathlib.Data.Fintype.BigOperators`, and `Fin.consEquiv` is the split of a tuple over `Fin (n + 1)` into its first entry and the rest.

### Exercises

1. (A) Write the equivalence $\prod_{b : \mathrm{Bool}} \beta\ b \simeq \beta(\mathrm{false}) \times \beta(\mathrm{true})$ explicitly and check its two inverse laws.
2. (A) Let $F_i : \beta\ i \simeq \gamma\ i$. Prove that the inverse of the change of the factors along $F_i$ is the change along $F_i^{-1}$.
3. (B) Prove that the change of the index along $\mathrm{refl}_\alpha$ is the identity, and that the change along a composite $e \cdot e'$ is the composite of the changes, for a constant family.
4. (B) Let $\iota$ have exactly one element $i_0$. Prove that $\prod_i \beta\ i \simeq \beta\ i_0$, and compare with the corollary on options for $\alpha$ empty.
5. (B) Prove that $\prod_i (\beta\ i \times \gamma\ i) \simeq (\prod_i \beta\ i) \times (\prod_i \gamma\ i)$.
6. (B) Let $\iota$ be finite and let some factor $\beta\ i_0$ be empty. Prove that the product is empty, both directly and from the theorem on the size.
7. (C) Let $e : \alpha \simeq \beta$ and $P : \beta \to \mathrm{Type}$ be a family that is not constant, and let $u$ be the change of the index along $e$. Find a statement of the form "$u(f)(b) = f(e^{-1}(b))$" that is not well typed, and explain which equation of types fails to hold by definition.

### Notes and history

The product of a family of sets is the dependent product of type theory, and in category theory it is the product of a family of objects in the category of sets. The three operations of this section are the functoriality of the product in the factors, its functoriality in the index along bijections, and the rule that a product over a disjoint union is a product of products. The transport along equations of indices is the price of the dependent form. Mathlib states the main lemmas at the points $e(a)$ so that a proof can avoid the casts.

### Reference

<?reference?>

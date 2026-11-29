---
title: Unions of subobjects, regular monomorphisms and chosen pullbacks
kind: theory
modules:
  - Mathlib.CategoryTheory.Adhesive.Basic
  - Mathlib.CategoryTheory.Extensive
  - Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
  - Mathlib.CategoryTheory.LocallyCartesianClosed.Over
explains:
  E2: [CategoryTheory.FinitaryExtensive.mono_inr_of_isColimit, CategoryTheory.FinitaryExtensive.isVanKampen_finiteCoproducts, CategoryTheory.Type.adhesive, CategoryTheory.Adhesive.toRegularMonoCategory, CategoryTheory.Adhesive.desc_mono_of_mono, CategoryTheory.ChosenPullbacksAlong, CategoryTheory.ChosenPullbacksAlong.isPullback, CategoryTheory.ChosenPullbacksAlong.cartesianMonoidalCategoryOver, CategoryTheory.toOverPullbackIsoToOver, CategoryTheory.toOverIteratedSliceForwardIsoPullback]
  E1: auto
lower:
  CategoryTheory.FinitaryExtensive.mono_inr_of_isColimit: "the symmetric half of the theorem on disjoint coproducts of Section 2"
  CategoryTheory.FinitaryExtensive.isVanKampen_finiteCoproducts: "an induction that extends the binary van Kampen property to finite coproducts"
  CategoryTheory.Type.adhesive: "the basic example of an adhesive category, with a short proof from extensivity"
  CategoryTheory.Adhesive.toRegularMonoCategory: "a direct consequence of the theorem on adhesive pushouts of Section 2"
  CategoryTheory.Adhesive.desc_mono_of_mono: "a property of unions of subobjects in adhesive categories, with a proof idea from the van Kampen condition"
  CategoryTheory.ChosenPullbacksAlong: "a library device that gives the pullback functor as data, not a new mathematical notion"
  CategoryTheory.ChosenPullbacksAlong.isPullback: "the statement that the chosen data gives pullback squares, a short adjunction argument"
  CategoryTheory.ChosenPullbacksAlong.cartesianMonoidalCategoryOver: "the computable form of the cartesian structure of a slice, with a short proof"
  CategoryTheory.toOverPullbackIsoToOver: "a uniqueness of adjoints argument about the product functors to slices"
  CategoryTheory.toOverIteratedSliceForwardIsoPullback: "a uniqueness of adjoints argument that compares base change with a product in the slice"
families: []
requires: [V24.C04, V24.C05, V24.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Unions of subobjects, regular monomorphisms and chosen pullbacks

### Overview

Section 2 of this chapter defines extensive and adhesive categories. It proves two basic facts: the coproducts of an extensive category are disjoint, and a pushout along a monomorphism in an adhesive category is a pullback. This section continues that theory in two directions.

The first direction is about subobjects. In the category of sets, the union of two subsets $A$ and $B$ of $Z$ is the pushout of $A$ and $B$ over $A \cap B$. An adhesive category has the same property: the pushout of two subobjects over their intersection maps to the ambient object by a monomorphism. A second consequence of the adhesive axioms is that each monomorphism is an equalizer. The section also proves that the category of sets is adhesive, and that the van Kampen property of binary coproducts in an extensive category extends to all finite coproducts.

The second direction is about pullbacks as data. Mathlib states exponentiable morphisms and locally cartesian closed categories with the class `ChosenPullbacksAlong`. This class gives the pullback functor as data, and not as a proposition. The section shows that this data gives pullback squares, that it makes each slice category $C/X$ cartesian monoidal, and that it agrees with the product functors $C \to C/X$.

The reader needs the definitions of Section 2: van Kampen squares, extensive and adhesive categories, and the functor $\Sigma_f$. Volume 24 gives pullbacks, pushouts, slice categories and adjunctions.

### Definitions

**Definition (Comparison morphism of two subobjects).** Let $a : A \to Z$ and $b : B \to Z$ be monomorphisms. Let $P = A \times_Z B$ be their pullback, with projections $p_A : P \to A$ and $p_B : P \to B$. Let $U = A \sqcup_P B$ be the pushout of $p_A$ and $p_B$, with injections $u : A \to U$ and $v : B \to U$. Because $a \circ p_A = b \circ p_B$, there is exactly one morphism $d : U \to Z$ with $d \circ u = a$ and $d \circ v = b$. This $d$ is the comparison morphism of $A$ and $B$.

In the category of sets, $P$ is the intersection $A \cap B$, the pushout $U$ is the union $A \cup B$, and $d$ is the inclusion of $A \cup B$ into $Z$. The question of this section is whether $d$ is a monomorphism in other categories. When it is, $U$ is the union of the two subobjects.

**Definition (Regular monomorphism).** A morphism $m : W \to X$ is a regular monomorphism if it is an equalizer of a pair of morphisms $s, t : X \to V$. That is, $s \circ m = t \circ m$, and each $h : T \to X$ with $s \circ h = t \circ h$ is $m \circ k$ for exactly one $k : T \to W$. A category is a regular mono category if each monomorphism is regular.

A regular monomorphism is a monomorphism, by the uniqueness of $k$.

**Definition (Chosen pullbacks).** Let $f : Y \to X$ be a morphism of $C$. The functor $\Sigma_f : C/Y \to C/X$ sends $(W, p)$ to $(W, f \circ p)$. A choice of pullbacks along $f$ is a functor $f^* : C/X \to C/Y$ together with an adjunction $\Sigma_f \dashv f^*$. A category has chosen pullbacks if each morphism has a choice of pullbacks.

A right adjoint of $\Sigma_f$ exists exactly when all pullbacks along $f$ exist, and it is unique up to a unique isomorphism. So a choice adds no new mathematics. It adds control over the construction. In Mathlib, `HasPullbacks` is a proposition, and the pullback object comes from the axiom of choice, so its definition does not compute. A choice by hand, such as the set of pairs in the category of sets, keeps the equations of that construction.

For $g : Z \to X$ with chosen pullbacks and $f : Y \to X$, write $g^*(Y, f) = (Y \times_X Z, \mathrm{snd})$. The counit of the adjunction is a morphism $\Sigma_g g^*(Y, f) \to (Y, f)$ in $C/X$. Its underlying morphism is $\mathrm{fst} : Y \times_X Z \to Y$.

**Definition (The product functor to a slice).** Let $C$ be a cartesian monoidal category, with the product $\times$ and the terminal object $1$. For an object $X$, the functor $X^* : C \to C/X$ sends $A$ to the projection $\pi_2 : A \times X \to X$. It is right adjoint to the forgetful functor $C/X \to C$, because a morphism $W \to A$ is the same as a morphism $(W, p) \to (A \times X, \pi_2)$ over $X$. It is the pullback along $X \to 1$, which explains the notation.

### Theorems and proofs

The first two results are about coproducts in an extensive category.

**Lemma (The second injection).** In an extensive category, the second injection $\iota_2 : Y \to X \sqcup Y$ of each binary coproduct is a monomorphism.

*Proof.* The object $X \sqcup Y$ with the injections $\iota_2$ and $\iota_1$ is a coproduct of $Y$ and $X$. Its first injection is $\iota_2$. The theorem on disjoint coproducts of Section 2 says that the first injection of each binary coproduct is a monomorphism. So $\iota_2$ is a monomorphism. $\square$

**Proposition (Finite coproducts are van Kampen).** In an extensive category, each finite coproduct $\coprod_{i \in I} X_i$ is a van Kampen colimit. That is, let $p : Z \to \coprod_i X_i$, and let commutative squares with $a_i : X'_i \to Z$ over the injections $\iota_i$ be given. Then $Z$ with the morphisms $a_i$ is a coproduct of the $X'_i$ if and only if each square is a pullback.

*Proof idea.* Use induction on the number $n$ of elements of $I$. For $n = 0$ the coproduct is the initial object $0$. The initial object is strict by Section 2, so $p$ is an isomorphism and $Z$ is initial, and both sides of the equivalence are true. For $n + 1$, write the coproduct as $(\coprod_{i < n} X_i) \sqcup X_n$. Apply the binary van Kampen property of the definition of Section 2 to this decomposition, and then the induction hypothesis to the first summand. $\square$

The next three results use the adhesive axioms.

**Proposition (Sets are adhesive).** The category of sets is adhesive.

*Proof idea.* The category of sets has all pullbacks and pushouts. Let $m : W \to X$ be injective, let $g : W \to Y$, and let $Z = X \sqcup_W Y$. Put $E = X \setminus m(W)$. Then $X$ is the coproduct $m(W) \sqcup E$, and $Z$ is the coproduct $Y \sqcup E$. So the square is a pushout of the coproduct injection $W \to W \sqcup E$ along $g$. In an extensive category with pullbacks, each pushout of a coproduct injection is van Kampen, because a cube over the square splits into a cube over $Y$ and a cube over $E$ by extensivity at each corner. The category of sets is extensive by Section 2. $\square$

**Proposition (Monomorphisms are regular).** In an adhesive category, each monomorphism is regular.

*Proof.* Let $m : W \to X$ be a monomorphism. Let $X \sqcup_W X$ be the pushout of $m$ and $m$, with the injections $j_1, j_2 : X \to X \sqcup_W X$. By the theorem on adhesive pushouts of Section 2, this pushout square is also a pullback. So for each $h : T \to X$ with $j_1 \circ h = j_2 \circ h$, there is exactly one $k : T \to W$ with $m \circ k = h$. This says that $m$ is the equalizer of $j_1$ and $j_2$. $\square$

**Proposition (Unions of subobjects).** In an adhesive category, let $a : A \to Z$ and $b : B \to Z$ be monomorphisms. Then the comparison morphism $d : A \sqcup_{A \times_Z B} B \to Z$ is a monomorphism.

*Proof idea.* Keep the notation of the definition. The injections $u$ and $v$ are monomorphisms by the theorem on adhesive pushouts. First, pull back the pushout square along the projection $A \times_Z U \to U$. Because $a$ is a monomorphism, the corners become $P$, $A$ and $P$, and the pullback of a van Kampen square is a pushout, so $A \times_Z U \cong A$: the square $d \circ u = a \circ 1_A$ is a pullback. In the same way, $d \circ v = b \circ 1_B$ is a pullback. Now let $f, g : K \to U$ with $d \circ f = d \circ g$. Pulling the pushout square back along $f$ writes $K$ as a pushout of $K_A = A \times_U K$ and $K_B = B \times_U K$, and on $K_A$ the first pullback square forces $g$ to agree with $f$, and the same holds on $K_B$, so $f = g$. $\square$

The last three results are about chosen pullbacks.

**Proposition (Chosen pullbacks are pullbacks).** Let $g : Z \to X$ have chosen pullbacks, and let $f : Y \to X$. Then the square with the sides $\mathrm{fst} : Y \times_X Z \to Y$, $\mathrm{snd} : Y \times_X Z \to Z$, $f$ and $g$ is a pullback.

*Proof.* The counit is a morphism over $X$, so $f \circ \mathrm{fst} = g \circ \mathrm{snd}$. Let $s : W \to Y$ and $t : W \to Z$ with $f \circ s = g \circ t$. Then $s$ is a morphism $\Sigma_g(W, t) \to (Y, f)$ in $C/X$. By the adjunction, $s$ corresponds to exactly one morphism $k : (W, t) \to g^*(Y, f)$ in $C/Z$, that is, a morphism $k : W \to Y \times_X Z$ with $\mathrm{snd} \circ k = t$. The correspondence sends $k$ to $\mathrm{fst} \circ k$, so $k$ is the unique morphism with $\mathrm{fst} \circ k = s$ and $\mathrm{snd} \circ k = t$. $\square$

**Proposition (Slices are cartesian monoidal).** If $C$ has chosen pullbacks, then each slice $C/X$ is cartesian monoidal. The terminal object is $(X, 1_X)$, and the product of $(Y, f)$ and $(Z, g)$ is $(Y \times_X Z, g \circ \mathrm{snd})$ with the projections $\mathrm{fst}$ and $\mathrm{snd}$.

*Proof.* A morphism $(W, p) \to (X, 1_X)$ is a morphism $k : W \to X$ with $1_X \circ k = p$, so there is exactly one, and $(X, 1_X)$ is terminal. A pair of morphisms from $(W, p)$ to $(Y, f)$ and to $(Z, g)$ is a pair $(s, t)$ with $f \circ s = p = g \circ t$. By the previous proposition, the pair factors through $Y \times_X Z$ in exactly one way, and the factorization is a morphism over $X$. So the object is a product in $C/X$. A chosen terminal object and chosen binary products give a cartesian monoidal structure. $\square$

**Proposition (Pullback of a product).** Let $C$ be cartesian monoidal, and let $f : Y \to X$ have chosen pullbacks. Then $f^* \circ X^* \cong Y^*$ as functors $C \to C/Y$. In particular, $f^*(A \times X, \pi_2) \cong (A \times Y, \pi_2)$, naturally in $A$.

*Proof.* Let $V_X : C/X \to C$ and $V_Y : C/Y \to C$ be the forgetful functors. Then $V_X \circ \Sigma_f = V_Y$. The functor $f^* \circ X^*$ is right adjoint to $V_X \circ \Sigma_f$, as a composite of right adjoints. The functor $Y^*$ is right adjoint to $V_Y$. Two right adjoints of the same functor are isomorphic. $\square$

**Proposition (Pullback as a product in the slice).** Let $C$ have chosen pullbacks, and let $f : Y \to X$. By the previous propositions, the slice $C/X$ is cartesian monoidal, so the functor $(Y, f)^* : C/X \to (C/X)/(Y, f)$ is defined. Let $E : (C/X)/(Y, f) \to C/Y$ be the equivalence of the iterated slice. Then $E \circ (Y, f)^* \cong f^*$.

*Proof.* The inverse equivalence $E^{-1}$, followed by the forgetful functor $(C/X)/(Y, f) \to C/X$, is $\Sigma_f$. The functor $E \circ (Y, f)^*$ is right adjoint to this composite, because $E$ is right adjoint to $E^{-1}$ and $(Y, f)^*$ is right adjoint to the forgetful functor. The functor $f^*$ is also right adjoint to $\Sigma_f$. Two right adjoints of the same functor are isomorphic. $\square$

### Examples

**Example (The union of two subsets).** Let $Z = \{1, 2, 3, 4\}$, $A = \{1, 2, 3\}$ and $B = \{3, 4\}$, with the inclusions. Then $P = A \cap B = \{3\}$. The pushout $U$ is the disjoint union of $A$ and $B$ with the two copies of $3$ identified, so $U$ has the four elements $1, 2, 3, 4$. The comparison morphism $d : U \to Z$ sends each element to itself, so it is injective, and here it is a bijection.

**Example (An equalizer in sets).** Let $X = \{1, 2, 3\}$ and $W = \{1\}$, with the inclusion $m$. The pushout $X \sqcup_W X$ is two copies of $X$ glued at $1$, so it is the set $\{1, 2, 3, 2', 3'\}$. The injection $j_1$ sends $x$ to $x$, and $j_2$ sends $1$ to $1$, $2$ to $2'$ and $3$ to $3'$. The elements $x \in X$ with $j_1(x) = j_2(x)$ are exactly the elements of $m(W) = \{1\}$. So $m$ is the equalizer of $j_1$ and $j_2$, as the proposition on regular monomorphisms says.

**Counterexample (Abelian groups).** In the category of abelian groups, let $A \neq 0$. The direct sum $A \oplus A$ is the pushout of $0 \to A$ along $0 \to A$, and $0 \to A$ is a monomorphism. Pull this square back along the diagonal $\Delta : A \to A \oplus A$. An element $x$ with $\Delta(x) = (y, 0)$ has $x = y = 0$, so both front faces have the corner $0$. The top face then has the corners $0$, $0$, $0$ and $A$, and it is not a pushout, because the pushout of $0 \leftarrow 0 \to 0$ is $0$. So this pushout of a monomorphism is not van Kampen, and the category of abelian groups is not adhesive. Its monomorphisms are still regular, because each monomorphism is the kernel of its cokernel. So the converse of the proposition on regular monomorphisms is false.

**Example (Slices of sets).** In the category of sets, choose $Y \times_X Z = \{(y, z) : f(y) = g(z)\}$. The product of $f : Y \to X$ and $g : Z \to X$ in the slice is then the fiberwise product: its fiber over $x$ is $f^{-1}(x) \times g^{-1}(x)$. The pullback along $f : Y \to X$ of $\pi_2 : A \times X \to X$ is the set of triples $(a, x, y)$ with $x = f(y)$. The map $(a, x, y) \mapsto (a, y)$ is a bijection onto $A \times Y$ over $Y$, which is the proposition on the pullback of a product.

### The library around it

::: mathlib
`CategoryTheory.Adhesive.desc_mono_of_mono` · `Mathlib.CategoryTheory.Adhesive.Basic`

The proposition on unions of subobjects, as an instance. For `[Mono a]` and `[Mono b]` it says that `pushout.desc a b pullback.condition` is a monomorphism. The variant `IsPushout.desc_mono_of_isPullback` takes any pullback square and any pushout square in place of the chosen ones.

<?decl CategoryTheory.Adhesive.desc_mono_of_mono?>
:::

The other results of the first part have these names.

- `CategoryTheory.FinitaryExtensive.mono_inr_of_isColimit`: for a colimit binary cofan `c`, the morphism `c.inr` is a monomorphism; `FinitaryExtensive.mono_inl_of_isColimit` is the other injection.
- `CategoryTheory.FinitaryExtensive.isVanKampen_finiteCoproducts`: a colimit cocone over `Discrete ι` with `[Finite ι]` is an `IsVanKampenColimit`, proved from the case `Fin n` by induction on `n`.
- `CategoryTheory.Type.adhesive`: the instance `Adhesive (Type u)`, built from `IsPushout.isVanKampen_inl` and the coproduct decomposition `Types.isCoprodOfMono`.
- `CategoryTheory.Adhesive.toRegularMonoCategory`: the instance `IsRegularMonoCategory C` for an adhesive `C`, with the equalizer of the two injections of `pushout f f`.

::: mathlib
`CategoryTheory.ChosenPullbacksAlong` · `Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong`

The class has two fields: the functor `pullback : Over X ⥤ Over Y` and the adjunction `mapPullbackAdj f : Over.map f ⊣ pullback`. It is a class of data, not a proposition. The abbreviation `ChosenPullbacks C` asks for a choice along each morphism.

<?decl CategoryTheory.ChosenPullbacksAlong?>
:::

The object $Y \times_X Z$ is `ChosenPullbacksAlong.pullbackObj f g`, with the projections `ChosenPullbacksAlong.fst f g` and `ChosenPullbacksAlong.snd f g`.

- `CategoryTheory.ChosenPullbacksAlong.isPullback`: the proposition on chosen pullbacks, as an `IsPullback` square with `fst`, `snd`, `f` and `g`.

::: mathlib
`CategoryTheory.ChosenPullbacksAlong.cartesianMonoidalCategoryOver` · `Mathlib.CategoryTheory.LocallyCartesianClosed.Over`

The proposition on slices, as a definition of a `CartesianMonoidalCategory (Over X)` from `[ChosenPullbacks C]`. The product cone is `ChosenPullbacksAlong.binaryFanIsBinaryProduct`, and `ChosenPullbacksAlong.Over.tensorObj_left` says that the object part of `Y ⊗ Z` is `pullbackObj Y.hom Z.hom`. It is the computable form of the instance `Over.cartesianMonoidalCategory`.

<?decl CategoryTheory.ChosenPullbacksAlong.cartesianMonoidalCategoryOver?>
:::

The functor $X^*$ is `toOver X`, and its adjunction with the forgetful functor is `forgetAdjToOver X`. The last two propositions have these names.

- `CategoryTheory.toOverPullbackIsoToOver`: the isomorphism `toOver X ⋙ pullback f ≅ toOver Y`, built with `conjugateIsoEquiv` from the adjunctions and `Over.mapForget f`.
- `CategoryTheory.toOverIteratedSliceForwardIsoPullback`: the isomorphism `toOver (Over.mk f) ⋙ (Over.mk f).iteratedSliceForward ≅ pullback f`, which uses `cartesianMonoidalCategoryOver` as a local instance.

#### Common errors

- `ChosenPullbacksAlong.fst f g` maps to the source of `f`, and the chosen data is along `g`. The order of the arguments is the textbook order of the square, not the order of the data.
- `cartesianMonoidalCategoryOver` is a definition, not an instance. A proof that needs it makes it a local instance, as the source file does.
- `Adhesive.desc_mono_of_mono` is stated for the chosen `pullback a b` and `pushout`. For other squares, use `IsPushout.desc_mono_of_isPullback`.

### Exercises

1. (A) In the category of sets, let $Z = \{1, 2, 3, 4, 5\}$, $A = \{1, 2, 3\}$ and $B = \{2, 3, 4\}$. Compute $A \times_Z B$, the pushout $U$ and the comparison morphism $d$, and check that $d$ is injective.
2. (A) Find two maps $W \to X$ and $W \to Y$ of sets, not injective, whose pushout square is not a pullback. Explain why this shows that the theorem on adhesive pushouts needs a monomorphism.
3. (A) Show that in an adhesive category, a morphism that is both a monomorphism and an epimorphism is an isomorphism. Use the proposition on regular monomorphisms.
4. (B) In an adhesive category, show that the union $U$ of two subobjects $A$ and $B$ of $Z$ is their least upper bound in the ordered set of subobjects of $Z$.
5. (B) Show that in an extensive category, each injection $X_j \to \coprod_{i \in I} X_i$ of a finite coproduct is a monomorphism.
6. (B) Let $f : X \to Y$ and $g : Y \to Z$ have chosen pullbacks. Show that $f^* \circ g^*$ is right adjoint to $\Sigma_{g \circ f}$, and find the definition of Mathlib that gives this choice along $g \circ f$.
7. (B) Describe the terminal object, the product and the associativity isomorphism of the cartesian monoidal structure on the slice of the category of sets over $X$, with the choice of the example on slices of sets.
8. (C) Let $C$ be cartesian monoidal and let $X$ be an object. Show that $X^*$ is isomorphic to the pullback functor along $X \to 1$, and use this to derive the proposition on the pullback of a product from the composition of pullbacks.

### Notes and history

Adhesive categories appear in the work of Lack and Sobociński on graph rewriting. The proposition on unions of subobjects and the proposition on regular monomorphisms are basic results of that theory. The van Kampen condition gets its name from the theorem of van Kampen on the fundamental group of a union of spaces. Extensive categories appear in the work of Carboni, Lack and Walters. The class `ChosenPullbacksAlong` serves the definition of exponentiable morphisms in Section 2, where the pushforward is a right adjoint of the chosen pullback functor.

### Reference

<?reference?>

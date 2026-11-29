---
title: Comonoids, bimonoids, Hopf objects and Markov categories
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.Comon_
  - Mathlib.CategoryTheory.Monoidal.CommComon_
  - Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
  - Mathlib.CategoryTheory.Monoidal.Bimon_
  - Mathlib.CategoryTheory.Monoidal.Hopf_
  - Mathlib.CategoryTheory.MarkovCategory.Basic
  - Mathlib.CategoryTheory.MarkovCategory.Positive
explains:
  E2: [CategoryTheory.ComonObj, CategoryTheory.Comon, CategoryTheory.Comon.Comon_EquivMon_OpOp, CategoryTheory.Functor.mapComon, CategoryTheory.comonEquiv, CategoryTheory.BimonObj, CategoryTheory.Bimon.equivMonComon, CategoryTheory.HopfObj, CategoryTheory.HopfObj.hom_antipode, CategoryTheory.MarkovCategory, CategoryTheory.PositiveCategory, CategoryTheory.MarkovCategory.isTerminalUnit, CategoryTheory.PositiveCategory.copy_comp_natural]
  E1: auto
lower:
  CategoryTheory.MarkovCategory: "a structure of categorical probability from the research literature, a CopyDiscardCategory with the one axiom MarkovCategory.discard_natural; its examples such as Stoch belong to probability"
  CategoryTheory.MarkovCategory.isTerminalUnit: "the first consequence of the axiom MarkovCategory.discard_natural, with a proof of one line"
  CategoryTheory.PositiveCategory: "a refinement of MarkovCategory from the research literature, with the one axiom PositiveCategory.copy_comp_natural"
  CategoryTheory.PositiveCategory.copy_comp_natural: "the defining axiom of the class PositiveCategory, a field of the class and not a theorem with a proof"
families: []
requires: [V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Comonoids, bimonoids, Hopf objects and Markov categories

### Overview

A comonoid object is the dual of a monoid object. It is an object $X$ with a counit $\varepsilon : X \to \mathbb{1}$ and a comultiplication $\Delta : X \to X \otimes X$ that satisfy the unit and associativity laws with all arrows reversed. In the category of modules over a commutative ring, comonoid objects are coalgebras. In a cartesian monoidal category, each object has exactly one comonoid structure, given by the diagonal and the map to the terminal object.

A bimonoid object has a monoid structure and a comonoid structure that are compatible: the comultiplication and the counit are maps of monoid objects. A Hopf object is a bimonoid object with an antipode $S$, a map that is an inverse of the identity in the convolution monoid of Section 12. In modules, these are bialgebras and Hopf algebras.

The last part of the section is about Markov categories. They are copy-discard categories, as in Section 2, in which each map respects the discard maps. The maps of a Markov category model random processes, and the main example in the library is the category `Stoch` of measurable spaces and Markov kernels.

### The library around it

#### Comonoid objects

Let $C$ be a monoidal category. The class `CategoryTheory.ComonObj X` holds the counit `CategoryTheory.ComonObj.counit` and the comultiplication `CategoryTheory.ComonObj.comul`, with the notations $\varepsilon[X]$ and $\Delta[X]$ in the scope ComonObj. The axioms are
$$\Delta \gg (\varepsilon \otimes X) = \lambda_X^{-1}, \qquad \Delta \gg (X \otimes \varepsilon) = \rho_X^{-1}, \qquad \Delta \gg (X \otimes \Delta) = \Delta \gg (\Delta \otimes X) \gg \alpha.$$
The first two are `CategoryTheory.ComonObj.counit_comul` and `CategoryTheory.ComonObj.comul_counit`. A map $f$ of comonoid objects satisfies `CategoryTheory.IsComonHom f`, with the fields `CategoryTheory.IsComonHom.hom_counit` and `CategoryTheory.IsComonHom.hom_comul`. The unit object is a comonoid by `CategoryTheory.ComonObj.instTensorUnit`, which is a definition and not a global instance.

The bundled category is `CategoryTheory.Comon C`, with the faithful forgetful functor `CategoryTheory.Comon.forget` and the trivial comonoid `CategoryTheory.Comon.trivial`. An isomorphism of comonoid objects comes from an isomorphism of the underlying objects that respects the counit and the comultiplication, by `CategoryTheory.Comon.mkIso`.

**Theorem.** There is an equivalence `CategoryTheory.Comon.Comon_EquivMon_OpOp` between `CategoryTheory.Comon C` and the opposite of the category of monoid objects in $C^{\mathrm{op}}$.

*Proof.* A comonoid structure on $X$ in $C$ is a pair of maps $X \to \mathbb{1}$ and $X \to X \otimes X$. In $C^{\mathrm{op}}$ these are maps $\mathbb{1} \to X$ and $X \otimes X \to X$, and the comonoid axioms become the monoid axioms. A map of comonoids $X \to Y$ is a map of monoids $Y \to X$ in $C^{\mathrm{op}}$, so the second opposite fixes the direction. Both composites are the identity on objects. $\square$

When $C$ is braided, the category `CategoryTheory.Comon C` is monoidal, by the instance `CategoryTheory.Comon.monoidal`. The library gets this structure by transport along the equivalence from the monoidal structure on monoid objects in Section 2. The comultiplication of $A \otimes B$ is $\Delta_A \otimes \Delta_B$ followed by the map that exchanges the two middle factors, as `CategoryTheory.Comon.tensorObj_comul` states.

An oplax monoidal functor $F : C \to D$ maps comonoid objects to comonoid objects: the counit of $F(X)$ is $F(\varepsilon)$ followed by the map $F(\mathbb{1}) \to \mathbb{1}$, and the comultiplication is $F(\Delta)$ followed by $F(X \otimes X) \to F(X) \otimes F(X)$. This is the functor `CategoryTheory.Functor.mapComon` from `CategoryTheory.Comon C` to `CategoryTheory.Comon D`. Section 12 has the equivalence for comonoid objects in a functor category.

#### Commutative comonoid objects

Let $C$ be braided. A comonoid object $X$ is commutative when $\Delta \gg \beta_{X,X} = \Delta$; the class is `CategoryTheory.IsCommComonObj`, with the field `CategoryTheory.IsCommComonObj.comul_comm`. The structure `CategoryTheory.CommComon C` bundles an object with the two classes. Its inclusion into `CategoryTheory.Comon C` is `CategoryTheory.CommComon.forget₂Comon`, and the trivial commutative comonoid is `CategoryTheory.CommComon.trivial`. When $C$ is symmetric, the tensor product of two commutative comonoid objects is commutative. The copy-discard categories of Section 2 are the symmetric categories in which each object has a commutative comonoid structure that is compatible with the tensor product.

#### Comonoid objects in cartesian categories

**Theorem.** Let $C$ be cartesian monoidal. Each object $X$ has exactly one comonoid structure: the counit is the map to the terminal object and the comultiplication is the diagonal. The forgetful functor is an equivalence `CategoryTheory.comonEquiv` from `CategoryTheory.Comon C` to $C$.

*Proof.* The unit $\mathbb{1}$ is terminal, so $\varepsilon$ is the unique map $X \to \mathbb{1}$. Write $\Delta = \langle a, b \rangle$. The map $\varepsilon \otimes X$ is the second projection up to the left unitor, so the first counit law says $b = \mathrm{id}$. The second counit law says $a = \mathrm{id}$. So $\Delta$ is the diagonal. Each map $f$ satisfies $f \gg \langle \mathrm{id}, \mathrm{id} \rangle = \langle f, f \rangle = \langle \mathrm{id}, \mathrm{id} \rangle \gg (f \times f)$, so each map is a map of comonoids. $\square$

The two facts are `CategoryTheory.counit_eq_toUnit` and `CategoryTheory.comul_eq_lift`. The inverse of the equivalence is `CategoryTheory.cartesianComon`, and `CategoryTheory.isoCartesianComon` identifies a comonoid object with the diagonal comonoid on its underlying object.

#### Bimonoid objects

Let $C$ be braided. The class `CategoryTheory.BimonObj M` extends `CategoryTheory.MonObj M` and `CategoryTheory.ComonObj M` with four axioms. The first is
$$\mu \gg \Delta = (\Delta \otimes \Delta) \gg \tau \gg (\mu \otimes \mu),$$
where $\tau : (M \otimes M) \otimes (M \otimes M) \to (M \otimes M) \otimes (M \otimes M)$ exchanges the two middle factors with the braiding. This is `CategoryTheory.BimonObj.mul_comul`. The other three are `CategoryTheory.BimonObj.one_comul`, `CategoryTheory.BimonObj.mul_counit` and `CategoryTheory.BimonObj.one_counit`. They say together that $\Delta$ and $\varepsilon$ are maps of monoid objects, or equivalently that $\mu$ and $\eta$ are maps of comonoid objects. A map of bimonoid objects satisfies `CategoryTheory.IsBimonHom`, which extends `CategoryTheory.IsMonHom` and `CategoryTheory.IsComonHom`.

The bundled category `CategoryTheory.Bimon C` is defined as comonoid objects in `CategoryTheory.Mon C`. The symmetric description also holds.

**Theorem.** There is an equivalence `CategoryTheory.Bimon.equivMonComon` between `CategoryTheory.Bimon C` and monoid objects in `CategoryTheory.Comon C`.

Both sides are objects of $C$ with a unit, a multiplication, a counit and a comultiplication, subject to the same axioms, so the unit and counit of the equivalence are identities on the underlying objects. The functors are `CategoryTheory.Bimon.toMonComon` and `CategoryTheory.Bimon.ofMonComon`. The forgetful functors are `CategoryTheory.Bimon.forget`, `CategoryTheory.Bimon.toMon` and `CategoryTheory.Bimon.toComon`, and the trivial bimonoid `CategoryTheory.Bimon.trivial` on the unit object has a map to each bimonoid, `CategoryTheory.Bimon.trivialTo`, and a map from each bimonoid, `CategoryTheory.Bimon.toTrivial`. The large axiom in terms of maps in $C$, with all associators written, is `CategoryTheory.Bimon.compatibility`.

#### Hopf objects

The class `CategoryTheory.HopfObj X` extends `CategoryTheory.BimonObj X` with an antipode `CategoryTheory.HopfObj.antipode`, written $\mathcal{S}$, and the two axioms
$$\Delta \gg (\mathcal{S} \otimes X) \gg \mu = \varepsilon \gg \eta, \qquad \Delta \gg (X \otimes \mathcal{S}) \gg \mu = \varepsilon \gg \eta.$$
These are `CategoryTheory.HopfObj.antipode_left` and `CategoryTheory.HopfObj.antipode_right`. In the convolution monoid `CategoryTheory.Conv X X` of Section 12, they say that $\mathcal{S}$ is a two-sided inverse of the identity. The bundled structure is `CategoryTheory.Hopf C`, with the forgetful map `CategoryTheory.Hopf.toBimon`.

**Theorem.** Let $A$ and $B$ be Hopf objects and $f : A \to B$ a map of bimonoid objects. Then $f \gg \mathcal{S}_B = \mathcal{S}_A \gg f$.

*Proof.* Work in the convolution monoid `CategoryTheory.Conv A B`. Since $f$ respects the comultiplication, $(f \gg \mathcal{S}_B) * f = f \gg \Delta_B \gg (\mathcal{S}_B \otimes B) \gg \mu_B = f \gg \varepsilon_B \gg \eta_B = \varepsilon_A \gg \eta_B$, which is the unit of the monoid. Since $f$ respects the multiplication, $f * (\mathcal{S}_A \gg f) = \Delta_A \gg (A \otimes \mathcal{S}_A) \gg \mu_A \gg f = \varepsilon_A \gg \eta_A \gg f = \varepsilon_A \gg \eta_B$. So $f \gg \mathcal{S}_B$ is a left inverse and $\mathcal{S}_A \gg f$ is a right inverse of $f$, and in a monoid a left inverse and a right inverse are equal. $\square$

This is `CategoryTheory.HopfObj.hom_antipode`. The same argument, with other convolution monoids, gives the other standard facts. The antipode respects the units, by `CategoryTheory.HopfObj.one_antipode` and `CategoryTheory.HopfObj.antipode_counit`. It reverses the multiplication, $\mu \gg \mathcal{S} = (\mathcal{S} \otimes \mathcal{S}) \gg \beta \gg \mu$, by `CategoryTheory.HopfObj.mul_antipode`, and it reverses the comultiplication, by `CategoryTheory.HopfObj.antipode_comul`. When the multiplication is commutative, $\mathcal{S} \gg \mathcal{S} = \mathrm{id}$, by `CategoryTheory.HopfObj.antipode_antipode`, which takes the commutativity as an explicit hypothesis.

The docstring of `Mathlib.CategoryTheory.Monoidal.Hopf_` lists two results that are not in the file: that Hopf objects in a cartesian monoidal category are group objects, as in Section 14, and that Hopf objects in modules over $R$ are Hopf algebras.

#### Markov categories

The class `CategoryTheory.MarkovCategory C` extends `CategoryTheory.CopyDiscardCategory C` with one axiom, `CategoryTheory.MarkovCategory.discard_natural`: for each map $f : X \to Y$,
$$f \gg \varepsilon_Y = \varepsilon_X.$$
In the probabilistic reading, a map is a random process, and the axiom says that a process followed by the discard of its output is the same as the discard of its input. In other words, the maps preserve total probability.

**Proposition.** In a Markov category the unit object is terminal.

*Proof.* Let $f : X \to \mathbb{1}$. The discard map of $\mathbb{1}$ is the identity, so $f = f \gg \varepsilon_{\mathbb{1}} = \varepsilon_X$ by the axiom. So each object has exactly one map to $\mathbb{1}$. $\square$

::: mathlib
`CategoryTheory.MarkovCategory.isTerminalUnit` · `Mathlib.CategoryTheory.MarkovCategory.Basic`

A definition of the data `IsTerminal (𝟙_ C)`, not a proposition, because a terminal structure holds the chosen maps. The proof is the uniqueness of maps to the unit, from the axiom `CategoryTheory.MarkovCategory.discard_natural`.

<?decl CategoryTheory.MarkovCategory.isTerminalUnit?>
:::

The terminal structure is `CategoryTheory.MarkovCategory.isTerminalUnit`, and the instance `CategoryTheory.MarkovCategory.instSubsingletonHomTensorUnit` says that the hom type to the unit has at most one element.

The copy maps are not natural in general: for a random process $f$, running $f$ and copying the result is not the same as copying the input and running $f$ twice, because the two runs are independent. The maps for which the copy is natural are the deterministic maps of Section 2. A positive Markov category satisfies a weak form of naturality: if $f \gg g$ is deterministic, then
$$f \gg \Delta \gg (g \otimes Y) = \Delta \gg ((f \gg g) \otimes f).$$
**Definition (Positive Markov category).** A Markov category $C$ is positive if, for all maps $f : X \to Y$ and $g : Y \to Z$ such that $f \gg g$ is deterministic, the equation above holds. It says that a deterministic result computed from a random intermediate result can be computed independently of that intermediate result, with the same joint distribution.

::: mathlib
`CategoryTheory.PositiveCategory.copy_comp_natural` · `Mathlib.CategoryTheory.MarkovCategory.Positive`

The axiom is a field of the class `CategoryTheory.PositiveCategory`, with the determinism of `f ≫ g` as an instance argument `[Deterministic (f ≫ g)]`. The equation is `f ≫ Δ ≫ (g ⊗ₘ 𝟙 Y) = Δ ≫ (f ≫ g ⊗ₘ f)`.

<?decl CategoryTheory.PositiveCategory.copy_comp_natural?>
:::

The class is `CategoryTheory.PositiveCategory`, and the axiom is `CategoryTheory.PositiveCategory.copy_comp_natural`. In a positive Markov category each isomorphism is deterministic, by the instance `CategoryTheory.PositiveCategory.instDeterministicOfIsIso`: apply the axiom to $f$ and $f^{-1}$, whose composite is the identity.

The category `Stoch` of measurable spaces and Markov kernels is a positive Markov category, by `instPositiveCategoryStoch` in the probability part of the library. The docstring of its file says that the larger category of s-finite kernels is not positive.

#### Common errors

1. `CategoryTheory.Bimon C` and `CategoryTheory.Hopf C` need a braided category, because the axiom `CategoryTheory.BimonObj.mul_comul` uses the braiding to exchange the middle factors. Without a braiding instance Lean cannot state the class.
2. The unit comonoid `CategoryTheory.ComonObj.instTensorUnit` is not a global instance. Add it as a local instance before a statement about the comonoid structure of $\mathbb{1}$.
3. `CategoryTheory.HopfObj.antipode_antipode` takes the commutativity of the multiplication as an argument. For a Hopf object that is not commutative or cocommutative, $\mathcal{S} \gg \mathcal{S}$ need not be the identity.

### Exercises

1. (A) In the category of sets with the cartesian product, show directly that the only comonoid structure on a set is the diagonal with the map to a point.
2. (A) Show that a map of comonoid objects $f$ in a cartesian monoidal category is any map, using `CategoryTheory.comul_eq_lift`.
3. (B) Show that in a cartesian monoidal category a Hopf object is a group object whose inverse is the antipode.
4. (B) Show that a Hopf structure on a bimonoid object is unique when it exists, by the argument of the convolution monoid.
5. (B) Show that a cartesian monoidal category with the diagonal comonoids is a Markov category in which each map is deterministic.
6. (C) Prove `CategoryTheory.HopfObj.mul_antipode` by showing that both sides are inverses of $\mu$ in the convolution monoid `CategoryTheory.Conv (A ⊗ A) A`.

### Reference

<?reference?>

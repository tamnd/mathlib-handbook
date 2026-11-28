---
title: Categories of lattices
kind: api
modules:
  - Mathlib.Order.Category.Lat
  - Mathlib.Order.Category.DistLat
  - Mathlib.Order.Category.BddLat
  - Mathlib.Order.Category.BddDistLat
  - Mathlib.Order.Category.Semilat
  - Mathlib.Order.Category.CompleteLat
  - Mathlib.Order.Category.Frm
  - Mathlib.Order.Category.HeytAlg
  - Mathlib.Order.Category.BoolAlg
  - Mathlib.Order.Category.FinBddDistLat
  - Mathlib.Order.Category.FinBoolAlg
explains:
  E2: [Lat, Lat.dual, Lat.dualEquiv, Lat.Iso.mk, BddLat, latToBddLatForgetAdjunction, BoolAlg, typeToBoolAlgOp, SemilatSupCatEquivSemilatInfCat]
  E1: auto
families: []
requires: [V04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Categories of lattices

### Overview

Section 1 builds the categories `Preord` and `PartOrd` of preorders and partial orders. The folder `Mathlib/Order/Category` has a category for each kind of lattice of Volume 4: lattices, distributive lattices, bounded lattices, semilattices, complete lattices, frames, Heyting algebras and Boolean algebras, and the finite forms of some of them. The files follow one pattern. Once a reader knows the pattern for one of them, the others read at once.

The categories are concrete in the sense of Chapter 2: an object is a type with a structure, and a morphism is a bundled homomorphism of Volume 4. Each category also has a duality functor, which reverses the order, and a forgetful functor to a simpler category. This section explains the common pattern with `Lat` as the main example, and then lists what each other file adds.

### The library around it

#### The pattern of a concrete category of orders

Take the category `Lat` of lattices and lattice homomorphisms. The library writes it in five steps, and each other file of the folder repeats them.

1. *The objects.* `Lat` is a structure with a field `Lat.carrier`, a type, and an instance field `Lat.str` of `Lattice`. The constructor `Lat.of X` takes a type with a lattice instance. A coercion `Lat.instCoeSortType` lets an object stand for its type, and `Lat.coe_of` says that the type of `Lat.of X` is `X`.
2. *The morphisms.* A morphism `X ⟶ Y` is the structure `Lat.Hom`, a wrapper of one field `Lat.Hom.hom` of type `LatticeHom X Y`. The function `Lat.ofHom` wraps a lattice homomorphism into a morphism. The wrapper keeps the composition of the category apart from the composition of functions, so that the simplifier does not confuse them.
3. *The concrete structure.* The instance `Lat.instConcreteCategoryLatticeHomCarrier` makes `Lat` a concrete category, with `LatticeHom` as the type of homomorphisms. The lemmas `Lat.comp_apply`, `Lat.id_apply` and `Lat.ofHom_apply` compute the value of a morphism at a point, and `Lat.hom_ext` says that two morphisms with the same underlying homomorphism are equal.
4. *The isomorphisms.* `Lat.Iso.mk` builds an isomorphism of `Lat` from an order isomorphism `α ≃o β`. An order isomorphism between lattices preserves the lattice operations, so it is enough.
5. *The duality.* `Lat.dual` is the functor that sends a lattice $L$ to its order dual $L^{\mathrm{op}}$, with $\vee$ and $\wedge$ swapped, and a homomorphism $f$ to `LatticeHom.dual f`. The lemma `Lat.dual_map` states this. The dual of the dual is the original lattice, so `Lat.dualEquiv` is an equivalence of `Lat` with itself.

**Proposition.** The functor $L \mapsto L^{\mathrm{op}}$ is an equivalence of categories $\mathbf{Lat} \to \mathbf{Lat}$, and it is its own inverse up to isomorphism.

*Proof.* A lattice homomorphism $f : L \to M$ preserves $\vee$ and $\wedge$, so as a map $L^{\mathrm{op}} \to M^{\mathrm{op}}$ it preserves $\wedge$ and $\vee$, which are the operations of the duals. So the functor is defined, and it preserves identities and composites because it does not change the underlying function. The dual of $L^{\mathrm{op}}$ is $L$ with the same order, so the identity maps give natural isomorphisms $L \cong (L^{\mathrm{op}})^{\mathrm{op}}$, and these are the unit and the counit of the equivalence. $\square$

The forgetful functors come from instances of `CategoryTheory.HasForget₂`. For example `Lat.hasForgetToPartOrd` forgets a lattice to its partial order, and `CategoryTheory.forget₂ Lat PartOrd` is the functor. The lemmas with names such as `Lat_dual_comp_forget_to_partOrd` say that the dualities commute with the forgetful functors: forgetting and then dualizing is the same as dualizing and then forgetting.

#### The other categories of lattices

The table lists the categories of the folder and the homomorphisms that they use. Each has the five steps above, with the same names in its own namespace, such as `BoolAlg.of`, `BoolAlg.ofHom`, `BoolAlg.Hom.hom`, `BoolAlg.Iso.mk`, `BoolAlg.dual` and `BoolAlg.dualEquiv`.

| Lean name | Objects | Morphisms |
|---|---|---|
| `Lat` | lattices | `LatticeHom` |
| `DistLat` | distributive lattices | `LatticeHom` |
| `BddLat` | bounded lattices | `BoundedLatticeHom` |
| `BddDistLat` | bounded distributive lattices | `BoundedLatticeHom` |
| `SemilatSupCat` | join semilattices with a bottom | `SupBotHom` |
| `SemilatInfCat` | meet semilattices with a top | `InfTopHom` |
| `CompleteLat` | complete lattices | `CompleteLatticeHom` |
| `Frm` | frames | `FrameHom` |
| `HeytAlg` | Heyting algebras | `HeytingHom` |
| `BoolAlg` | Boolean algebras | `BoundedLatticeHom` |
| `FinBddDistLat` | finite bounded distributive lattices | `BoundedLatticeHom` |
| `FinBoolAlg` | finite Boolean algebras | `BoundedLatticeHom` |

The names `Lat` and `DistLat` do not require a top or a bottom. In much of the literature, a lattice has both, and the category of such lattices is `BddLat` here. The docstrings of the files say so.

A morphism of Boolean algebras is a bounded lattice homomorphism, with no condition on the complement. This is not a loss: a bounded lattice homomorphism between Boolean algebras preserves complements, because $f(a^c)$ is the unique element $b$ with $f(a) \vee b = \top$ and $f(a) \wedge b = \bot$. The same holds for the finite forms.

#### Forgetful functors and the free bounded lattice

The forgetful functors form a diagram. For instance `BoolAlg.hasForgetToBddDistLat` forgets a Boolean algebra to a bounded distributive lattice, `BoolAlg.hasForgetToHeytAlg` to a Heyting algebra, `HeytAlg.hasForgetToLat` to a bounded distributive lattice, `BddDistLat.hasForgetToBddLat` and `BddDistLat.hasForgetToDistLat` go on, and `BddLat.hasForgetToBddOrd`, `BddLat.hasForgetToSemilatSup` and `BddLat.hasForgetToSemilatInf` forget a part of the structure. The lemmas `BddLat.forget_semilatSup_partOrd_eq_forget_bddOrd_partOrd` and `BddDistLat.forget_bddLat_lat_eq_forget_distLat_lat` say that the squares of this diagram commute.

**Theorem.** The forgetful functor $\mathbf{BddLat} \to \mathbf{Lat}$ has a left adjoint. It adds a new bottom and a new top to a lattice.

The left adjoint is `latToBddLat`, which sends $L$ to `WithTop (WithBot L)`, and the adjunction is `latToBddLatForgetAdjunction`. A lattice homomorphism $f : L \to M$ to a bounded lattice extends to a bounded homomorphism by $\bot \mapsto \bot$ and $\top \mapsto \top$, and the extension is unique because a bounded homomorphism must send the new points there. The isomorphism `latToBddLatCompDualIsoDualCompLatToBddLat` says that this functor commutes with the dualities, because the dual of $L$ with a new bottom and top is $L^{\mathrm{op}}$ with a new top and bottom.

The two categories of semilattices are dual to each other, not to themselves. `SemilatSupCat.dual` goes from join semilattices with a bottom to meet semilattices with a top, and `SemilatSupCatEquivSemilatInfCat` is the equivalence between the two categories.

#### Boolean algebras and sets

**Proposition.** The power set gives a functor $\mathcal{P} : \mathbf{Set} \to \mathbf{BoolAlg}^{\mathrm{op}}$. It sends a set $X$ to the Boolean algebra $\mathcal{P}(X)$, and a map $f : X \to Y$ to the preimage $f^{-1} : \mathcal{P}(Y) \to \mathcal{P}(X)$.

*Proof.* The preimage preserves unions, intersections, $\emptyset$ and the whole set, so it is a morphism of Boolean algebras $\mathcal{P}(Y) \to \mathcal{P}(X)$, that is, a morphism $\mathcal{P}(X) \to \mathcal{P}(Y)$ in the opposite category. The identities $(\mathrm{id})^{-1} = \mathrm{id}$ and $(g \circ f)^{-1} = f^{-1} \circ g^{-1}$ give the functor laws. $\square$

The functor is `typeToBoolAlgOp`, and `typeToBoolAlgOp_obj` says that it sends `X` to the opposite of `Set X`. The finite form `fintypeToFinBoolAlgOp` goes from `FintypeCat` to the opposite of `FinBoolAlg`. This finite form is an equivalence of categories, the finite case of Stone duality: each finite Boolean algebra is the power set of its atoms. The module gives the functor, and the instances `FinBoolAlg.forgetToBoolAlg_full` and `FinBoolAlg.forgetToBoolAlgFaithful` say that `FinBoolAlg` is a full subcategory of `BoolAlg`.

#### Common errors

1. `Lat` is the category of lattices with no top or bottom. A reader who wants bounded lattices, as in many textbooks, needs `BddLat`, whose morphisms must preserve $\top$ and $\bot$.
2. A morphism of `Lat` is not a `LatticeHom`. Use `Lat.Hom.hom f` for the homomorphism, and `Lat.ofHom` to go back. A lemma about `LatticeHom` applies to `Lat.Hom.hom f`, not to `f`.
3. `FinBddDistLat.of'` builds an object from a nonempty finite distributive lattice, with the bounds from finiteness. The constructor without the prime needs a bounded order instance. Mixing the two gives two objects that are equal only up to a proof.

### Exercises

1. (A) Prove that a bounded lattice homomorphism between Boolean algebras preserves complements.
2. (A) Show that the functor `Lat.dual` sends the lattice $\{0 < 1\}$ to a lattice isomorphic to it, and build the isomorphism with `Lat.Iso.mk`.
3. (B) Describe the unit of the adjunction `latToBddLatForgetAdjunction` at the lattice $\mathbb{Z}$, and show that it is not an isomorphism.
4. (B) Prove that the functor `typeToBoolAlgOp` is faithful.
5. (B) Let $L$ be a finite distributive lattice. Explain why it has a top and a bottom, and why it is an object of `FinBddDistLat`.
6. (C) Prove that each finite Boolean algebra is isomorphic to the power set of its atoms, and deduce that `fintypeToFinBoolAlgOp` is essentially surjective.

### Reference

<?reference?>

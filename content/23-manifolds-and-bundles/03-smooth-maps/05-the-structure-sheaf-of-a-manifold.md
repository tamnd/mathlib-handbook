---
title: The structure sheaf of a manifold
kind: theory
modules:
  - Mathlib.Geometry.Manifold.Sheaf.Basic
  - Mathlib.Geometry.Manifold.Sheaf.Smooth
  - Mathlib.Geometry.Manifold.Sheaf.LocallyRingedSpace
explains:
  E3: [smoothSheafCommRing.isUnit_stalk_iff, ChartedSpace.locallyRingedSpace]
  E2: [StructureGroupoid.LocalInvariantProp.localPredicate, smoothSheaf.eval, smoothSheafGroup, smoothSheafCommGroup, smoothSheafCommGroup.compLeft, smoothSheafRing, smoothSheafCommRing.eval, smoothSheafCommRing.eval_surjective, smoothSheafCommRing.forgetStalk]
  E1: auto
lower:
  StructureGroupoid.LocalInvariantProp.localPredicate: "the step of the construction of StructureGroupoid.LocalInvariantProp.sheaf that proves the conditions of restriction and of gluing"
  smoothSheaf.eval: "the API of smoothSheaf: the evaluation of a germ at its point, used to state smoothSheaf.eval_surjective"
  smoothSheafGroup: "the form of smoothSheaf for a Lie group as target, with values in the category of groups"
  smoothSheafCommGroup: "the form of smoothSheafGroup for a commutative Lie group as target"
  smoothSheafCommGroup.compLeft: "the API of smoothSheafCommGroup: the morphism of sheaves that a smooth homomorphism of the targets gives"
  smoothSheafRing: "the form of smoothSheafCommRing for a target ring that is not necessarily commutative"
  smoothSheafCommRing.eval: "the form of smoothSheaf.eval as a ring homomorphism, used to state smoothSheafCommRing.isUnit_stalk_iff"
  smoothSheafCommRing.eval_surjective: "the form of smoothSheaf.eval_surjective for smoothSheafCommRing.eval"
  smoothSheafCommRing.forgetStalk: "a technical step that moves smoothSheaf.eval_surjective from the sheaf of types to the sheaf of rings"
families: []
requires: [V23.C01, V23.C02, V28.C01, V28.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The structure sheaf of a manifold

### Overview

Section 4 lists the declarations of the library on the sheaf of smooth functions. This section gives the mathematics behind them, with proofs. The aim is one theorem and one definition. The theorem says that a germ of a smooth function at a point $x$ is invertible exactly when its value at $x$ is not zero. The definition uses this theorem to make a manifold a locally ringed space, the kind of object that algebraic geometry uses for schemes.

The results fit together in a chain. A local invariant property of Chapter 1 gives a local predicate on functions, and a local predicate gives a sheaf of sets. For smoothness, this is the sheaf $\mathcal{O}$ of smooth functions. Pointwise operations make $\mathcal{O}$ a sheaf of groups or of rings when the target has smooth operations. Evaluation at $x$ maps the stalk $\mathcal{O}_x$ onto the target. For functions with values in the field $\mathbb{K}$, evaluation is a ring homomorphism, its kernel is the set of nonunits, and so $\mathcal{O}_x$ is a local ring.

In this section, "smooth" means $C^\infty$. Let $\mathbb{K}$ be a nontrivially normed field, and let $M$ be a charted space over $H_M$ with a model with corners $I_M$ on $E_M$. As in Section 4, $M$ and the targets are types in one universe with $\mathbb{K}$, because the sheaves take values in categories of that universe.

### Definitions

Let $G$ and $G'$ be structure groupoids on $H$ and $H'$, and let $P$ be a local invariant property for $G$ and $G'$, as in Chapter 1, Section 2. Let $M$ and $M'$ be charted spaces over $H$ and $H'$. An open subset $U$ of $M$ is a charted space with the restricted charts, so the lifted property `ChartedSpace.LiftProp` of $P$ makes sense for maps $U \to M'$.

**Definition (The local predicate of a local invariant property).** For an open set $U \subseteq M$ and a map $f : U \to M'$, the predicate $P_U(f)$ says that $f$ satisfies the lifted property of $P$. The family of these predicates is the local predicate of $P$.

A local predicate in the sense of sheaf theory has two conditions. First, if $P_V(f)$ holds and $U \subseteq V$ is open, then $P_U(f|_U)$ holds. Second, if each point of $V$ has an open neighbourhood $U \subseteq V$ with $P_U(f|_U)$, then $P_V(f)$ holds. The proposition below proves both. The functions with the predicate then form a sheaf of sets: two sections that agree on a cover are equal, and compatible sections glue to a function, which has the predicate by the second condition.

**Definition (The sheaf of smooth functions and its stalks).** Let $N$ be a charted space over $H$ with a model with corners $I$. The sheaf $\mathcal{O}^N$ of smooth maps to $N$ has as sections over an open set $U$ the smooth maps $U \to N$. It is the sheaf of the local predicate of smoothness, from Section 1. A germ at $x \in M$ is a class of pairs $(U, f)$ with $x \in U$ and $f \in \mathcal{O}^N(U)$, where $(U, f)$ and $(V, g)$ are equivalent when $f = g$ on an open neighbourhood $W \subseteq U \cap V$ of $x$. The germs at $x$ form the stalk $\mathcal{O}^N_x$, and $[U, f]$ is the germ of $f$.

**Definition (Evaluation of germs).** The evaluation at $x$ is the map $\mathrm{ev}_x : \mathcal{O}^N_x \to N$ with $\mathrm{ev}_x [U, f] = f(x)$. It is well defined, because equivalent pairs agree on a neighbourhood of $x$, and in particular at $x$.

**Definition (Sheaves of groups).** Let $G$ be a Lie group modelled on $I$. For each open $U$, the smooth maps $U \to G$ form a group under pointwise multiplication, because the product and the inverse of $G$ are smooth. Restriction is a group homomorphism, so $\mathcal{O}^G$ is a presheaf of groups. When $G$ is commutative, it is a presheaf of commutative groups.

The sheaf condition needs no new proof. For groups and for rings, the forgetful functor to sets preserves limits and reflects isomorphisms. So a presheaf of groups or of rings is a sheaf exactly when its underlying presheaf of sets is a sheaf, and the underlying presheaf here is $\mathcal{O}^G$.

**Definition (Composition with a homomorphism).** Let $A$ and $A'$ be commutative Lie groups and $\varphi : A \to A'$ a smooth group homomorphism. The maps $f \mapsto \varphi \circ f$ on the sections over each open set are group homomorphisms. They commute with restriction, so they form a morphism of sheaves of commutative groups $\mathcal{O}^A \to \mathcal{O}^{A'}$.

**Definition (Sheaves of rings).** Let $R$ be a ring with smooth addition and multiplication. The smooth maps $U \to R$ form a ring under pointwise operations, and restriction is a ring homomorphism. This gives the sheaf of rings $\mathcal{O}^R$, and the sheaf of commutative rings when $R$ is commutative. The structure sheaf of $M$ is $\mathcal{O}_M = \mathcal{O}^{\mathbb{K}}$, the sheaf of smooth functions with values in $\mathbb{K}$.

**Definition (The stalk of the sheaf of rings as a set).** The stalk of a sheaf of rings at $x$ is a colimit in the category of commutative rings over the open neighbourhoods of $x$. This colimit is filtered, and the forgetful functor from commutative rings to sets preserves filtered colimits. So the underlying set of the stalk is the stalk of the sheaf of sets, the set of germs above. The ring operations act on representatives: $[U, f] + [V, g] = [U \cap V, f + g]$ and $[U, f] \cdot [V, g] = [U \cap V, f g]$, with the restrictions of $f$ and $g$ to $U \cap V$.

**Definition (Evaluation as a ring homomorphism).** For a commutative ring $R$ with smooth operations, $\mathrm{ev}_x : \mathcal{O}^R_x \to R$ is a ring homomorphism, because the operations on germs are pointwise. Its kernel $m_x$ is the set of germs that vanish at $x$.

**Definition (A manifold as a locally ringed space).** The locally ringed space of $M$ is the pair $(M, \mathcal{O}_M)$. Its stalks are local rings by the corollary below.

::: mathlib
`ChartedSpace.locallyRingedSpace` · `Mathlib.Geometry.Manifold.Sheaf.LocallyRingedSpace`

Mathlib defines `ChartedSpace.locallyRingedSpace IM M` as an object of `AlgebraicGeometry.LocallyRingedSpace`, with the presheaf `smoothPresheafCommRing IM 𝓘(𝕜) M 𝕜`, the sheaf property of `smoothSheafCommRing` and the instance `smoothSheafCommRing.instLocalRing_stalk`. The definition asks for no class `IsManifold`: the charts give the sheaf, whether or not their changes are smooth. The manifold `M` must be in the universe of `𝕜`.

<?decl ChartedSpace.locallyRingedSpace?>
:::

This definition puts manifolds into the language of algebraic geometry. A point of $M$ becomes the maximal ideal $m_x$ of a local ring, and the smooth structure is all in the sheaf. Two first properties follow from the results below. The residue field $\mathcal{O}_{M,x} / m_x$ is $\mathbb{K}$, through $\mathrm{ev}_x$. A smooth map $f : M \to N$ gives a morphism of locally ringed spaces, by composition of functions with $f$ (Section 4). The library does not prove that every morphism between the locally ringed spaces of two manifolds comes from a smooth map.

### Theorems and proofs

**Proposition (Smoothness is a local predicate).** Let $P$ be a local invariant property for $G$ and $G'$. Then the predicates $P_U$ satisfy the two conditions of a local predicate.

*Proof.* Let $U \subseteq V$ be open, $f : V \to M'$ and $x \in U$. The chart of $U$ at $x$ is the restriction of the chart of $V$ at $x$. Because $P$ is local, the lifted property of $f|_U$ at $x$ is equivalent to the lifted property of $f$ at $x$. This equivalence gives the first condition at once. For the second, let $x \in V$ and let $U \ni x$ be open with $P_U(f|_U)$. The equivalence gives the lifted property of $f$ at $x$, for every $x \in V$, so $P_V(f)$ holds. $\square$

**Proposition (Evaluation is surjective).** For a commutative ring $R$ with smooth operations and $x \in M$, the ring homomorphism $\mathrm{ev}_x : \mathcal{O}^R_x \to R$ is surjective.

*Proof.* Let $r \in R$. The constant map $M \to R$ with value $r$ is smooth, so its germ at $x$ is in the stalk, and its value at $x$ is $r$. $\square$

The same proof gives the surjectivity of $\mathrm{ev}_x$ on the stalk of the sheaf of sets $\mathcal{O}^N$, for every target $N$. In particular, a stalk is nontrivial when the target has two distinct points.

**Theorem (Units of the stalk).** Let $x \in M$ and let $\sigma \in \mathcal{O}_{M,x}$ be a germ of a smooth function with values in $\mathbb{K}$. Then $\sigma$ is a unit of the ring $\mathcal{O}_{M,x}$ if and only if $\mathrm{ev}_x(\sigma) \neq 0$.

::: mathlib
`smoothSheafCommRing.isUnit_stalk_iff` · `Mathlib.Geometry.Manifold.Sheaf.LocallyRingedSpace`

Mathlib states that `IsUnit f` holds if and only if `f ∉ RingHom.ker (smoothSheafCommRing.eval IM 𝓘(𝕜) M 𝕜 x)`, for `f` in the stalk of `smoothSheafCommRing IM 𝓘(𝕜) M 𝕜` at `x`. The hypotheses are only the charted space and the model with corners. `smoothSheafCommRing.nonunits_stalk` restates it as an equality of sets.

<?decl smoothSheafCommRing.isUnit_stalk_iff?>
:::

*Proof.* First let $\sigma$ be a unit, with inverse $\tau$. The map $\mathrm{ev}_x$ is a ring homomorphism, so $\mathrm{ev}_x(\sigma) \cdot \mathrm{ev}_x(\tau) = \mathrm{ev}_x(1) = 1$. So $\mathrm{ev}_x(\sigma) \neq 0$.

Now let $\mathrm{ev}_x(\sigma) \neq 0$. Choose a representative $(U, f)$ of $\sigma$, with $U$ an open neighbourhood of $x$ and $f : U \to \mathbb{K}$ smooth. Then $f(x) = \mathrm{ev}_x(\sigma) \neq 0$. The map $f$ is continuous, so the set $V = \{ y \in U : f(y) \neq 0 \}$ is open in $U$, and so open in $M$. It contains $x$. On $V$, put $g(y) = f(y)^{-1}$. The map $t \mapsto t^{-1}$ is $C^\infty$ on the open set $\mathbb{K} \setminus \{0\}$ of $\mathbb{K}$, by the rules of Volume 17. The restriction $f|_V$ is smooth and takes values in $\mathbb{K} \setminus \{0\}$. So $g$ is the composition of two smooth maps, and $g$ is smooth by the composition rule of Section 1. Then $g \in \mathcal{O}_M(V)$, and $f|_V \cdot g = 1$ on $V$. With the operations on germs, $\sigma \cdot [V, g] = [U \cap V, f|_V \cdot g] = [V, 1] = 1$. The ring is commutative, so $[V, g] \cdot \sigma = 1$ too, and $\sigma$ is a unit. $\square$

The proof shows why germs are needed. The function $f$ can have zeros far from $x$, and then $f$ has no inverse in $\mathcal{O}_M(U)$. The passage to the stalk forgets these zeros.

**Corollary (The stalks are local rings).** For each $x \in M$, the ring $\mathcal{O}_{M,x}$ is a local ring. Its unique maximal ideal is $m_x = \ker \mathrm{ev}_x$, and $\mathrm{ev}_x$ induces an isomorphism $\mathcal{O}_{M,x} / m_x \cong \mathbb{K}$.

*Proof.* The ring $\mathcal{O}_{M,x}$ is nontrivial, because $\mathrm{ev}_x$ is surjective onto $\mathbb{K}$ and $0 \neq 1$ in $\mathbb{K}$. By the theorem, the set of nonunits is $m_x$. This is an ideal, so a sum of two nonunits is a nonunit. In a nontrivial commutative ring with this property, the nonunits form a proper ideal that contains every proper ideal, so it is the unique maximal ideal. This is a standard fact of commutative algebra, outside the subject of this volume. The isomorphism with $\mathbb{K}$ comes from the surjectivity of $\mathrm{ev}_x$ and the first isomorphism theorem. $\square$

### Examples

**Example (Units at a point of the line).** Let $M = \mathbb{R}$ and $x = 0$. The germ of $f(t) = t - 1$ has the value $-1 \neq 0$, so it is a unit of $\mathcal{O}_{\mathbb{R}, 0}$. Its inverse is the germ of $t \mapsto 1/(t - 1)$ on $V = (-\infty, 1)$, the set where $f$ does not vanish. But $f$ is not a unit of the ring $\mathcal{O}_{\mathbb{R}}(\mathbb{R})$ of global smooth functions, because $f(1) = 0$. The germ of $t \mapsto t$ vanishes at $0$, so it is in $m_0$ and is not a unit. The germ of $t \mapsto t^2 + 1$ is a unit, and its inverse $1/(t^2 + 1)$ is defined on all of $\mathbb{R}$.

**Counterexample (The global sections do not form a local ring).** In $\mathcal{O}_{\mathbb{R}}(\mathbb{R})$, the functions $t$ and $1 - t$ are not units, because they vanish at $0$ and at $1$. Their sum is the unit $1$. So the ring of global smooth functions is not a local ring, and the locally ringed structure lives only on the stalks.

**Example (The field as a manifold).** Let $M = \mathbb{K}$, with the model `modelWithCornersSelf` of $\mathbb{K}$ over itself and the chart `chartedSpaceSelf`. Then $\mathcal{O}_M(U)$ is the ring of $C^\infty$ functions $U \to \mathbb{K}$ in the sense of Volume 17. For $\mathbb{K} = \mathbb{R}$ this is the usual ring of smooth functions on an open set of the line. For $\mathbb{K} = \mathbb{C}$, a $C^\infty$ function in the complex sense on an open set is holomorphic, and each holomorphic function is $C^\infty$ in this sense, by a standard theorem of complex analysis. So `ChartedSpace.locallyRingedSpace` gives the complex plane with the sheaf of holomorphic functions, the model of a complex analytic space.

**Example (An open subset).** Let $U$ be an open subset of $M$. Then $U$ is a charted space with the restricted charts, and it has its own locally ringed space. The inclusion $U \to M$ is smooth, so it gives a morphism of locally ringed spaces, and this morphism is an open immersion. The isomorphism `ChartedSpace.restrictLocallyRingedSpaceIso` identifies the locally ringed space of $U$ with the restriction of the locally ringed space of $M$ to $U$. For $M = \mathbb{R}^n$ and $U$ the open unit ball, the stalks are the same rings as for $\mathbb{R}^n$ at the same points.

### The library around it

The declarations of this section are in three modules, as Section 4 describes. The names that this section treats are as follows.

- `StructureGroupoid.LocalInvariantProp.localPredicate`: the `TopCat.LocalPredicate` on maps from open subsets of `M` to `M'` given by `ChartedSpace.LiftProp P`, with the proposition above as its fields. Its proof uses `StructureGroupoid.LocalInvariantProp.liftPropAt_iff_comp_inclusion`.
- `smoothSheaf.eval`: the map from the stalk of `smoothSheaf IM I M N` at `x` to `N`, defined with `TopCat.stalkToFiber`, with the value `f ⟨x, hx⟩` on a germ by `smoothSheaf.eval_germ`.
- `smoothSheafGroup`: the sheaf of smooth maps to a Lie group `G` with values in `GrpCat`, under the class `LieGroup I ∞ G`.
- `smoothSheafCommGroup`: the same sheaf with values in `CommGrpCat`, for a commutative Lie group.
- `smoothSheafCommGroup.compLeft`: for `φ : A →* A'` with smooth `φ`, the morphism `smoothSheafCommGroup IM I M A ⟶ smoothSheafCommGroup IM I' M A'` built from `ContMDiffMap.compLeftMonoidHom`.
- `smoothSheafRing`: the sheaf of smooth maps to a ring `R` with values in `RingCat`, under the class `ContMDiffRing I ∞ R`.
- `smoothSheafCommRing.forgetStalk`: the isomorphism between the underlying type of the stalk of `smoothSheafCommRing IM I M R` at `x` and the stalk of `smoothSheaf IM I M R` at `x`.
- `smoothSheafCommRing.eval`: the ring homomorphism from the stalk of `smoothSheafCommRing IM I M R` at `x` to `R`, with the lemma `smoothSheafCommRing.eval_germ`.
- `smoothSheafCommRing.eval_surjective`: the surjectivity of `smoothSheafCommRing.eval IM I M R x`, proved from `smoothSheaf.eval_surjective` through `smoothSheafCommRing.forgetStalk`.

In each sheaf of groups or rings, the sheaf property comes from `CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget` and the sheaf property of `smoothSheaf`. In the proof of the theorem, the step from a germ to a representative is `TopCat.Presheaf.exists_germ_eq`, and the smoothness of $t \mapsto t^{-1}$ is `contDiffAt_inv`. The local ring structure is the instance `smoothSheafCommRing.instLocalRing_stalk`, proved by `IsLocalRing.of_nonunits_add`.

### Exercises

1. (A) Let $M = \mathbb{R}$. Show that the germ of $t \mapsto t^2 + 1$ at every point is a unit of the stalk, and give its inverse.
2. (A) Use the proposition on the surjectivity of evaluation to show that $m_x$ is a maximal ideal of $\mathcal{O}_{M,x}$, without the theorem on units.
3. (B) Show that the ring $\mathcal{O}_{\mathbb{R}}((0, 1))$ of smooth functions on $(0, 1)$ is not a local ring. Then find a smooth function $f$ on $(0, 1)$ that is not a unit of this ring, but whose germ at $1/2$ is a unit of the stalk.
4. (B) Let $M = \mathbb{R}^n$ with $n \geq 1$. Show that the stalk $\mathcal{O}_{M,0}$ is not a field, with the germ of a coordinate function.
5. (B) Let $A = A' = \mathbb{R}$ under addition, and let $\varphi(t) = 2t$. Describe the morphism of sheaves that `smoothSheafAddCommGroup.compLeft` gives for $\varphi$, and show that it is an isomorphism of sheaves.
6. (A) Let $f : M \to N$ be a smooth map and $x \in M$. Show that composition with $f$ sends a germ at $f(x)$ that is a unit to a germ at $x$ that is a unit. Use the theorem on units.
7. (C) Let $\mathbb{K} = \mathbb{C}$ and $M = \mathbb{C}$. Use the example of the field as a manifold to show that $\mathcal{O}_{M,0}$ is a discrete valuation ring, with $m_0$ generated by the germ of $z \mapsto z$. You can use the power series expansion of holomorphic functions.

### Notes and history

The view of a manifold as a space with a sheaf of functions is the standard view of the textbooks on sheaf theory and on complex analytic spaces. In it, a smooth manifold is a locally ringed space that is locally isomorphic to an open subset of $\mathbb{R}^n$ with its sheaf of smooth functions. The theorem on units is the reason that the stalks are local rings, and the same argument works for continuous, smooth, analytic and holomorphic functions.

The Mathlib construction goes through a general sheaf of a local invariant property, so the same steps give the sheaf of $C^n$ functions for any $n$. The universe condition comes from the category theory of the library and not from the mathematics. The source file lists as future work the converse of the functoriality: that each morphism of locally ringed spaces between two manifolds comes from a smooth map.

### Reference

<?reference?>

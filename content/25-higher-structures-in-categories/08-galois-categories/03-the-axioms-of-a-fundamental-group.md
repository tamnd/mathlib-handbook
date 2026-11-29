---
title: The axioms of a fundamental group
kind: theory
modules:
  - Mathlib.CategoryTheory.Galois.IsFundamentalgroup
explains:
  E2: [CategoryTheory.PreGaloisCategory.IsNaturalSMul.naturality, CategoryTheory.PreGaloisCategory.IsFundamentalGroup.transitive_of_isGalois, CategoryTheory.PreGaloisCategory.IsFundamentalGroup.continuous_smul, CategoryTheory.PreGaloisCategory.IsFundamentalGroup.non_trivial']
  E1: auto
lower:
  CategoryTheory.PreGaloisCategory.IsNaturalSMul.naturality: "the naturality axiom of an action on the fibers, a field of a class that Section 2 treats"
  CategoryTheory.PreGaloisCategory.IsFundamentalGroup.transitive_of_isGalois: "the transitivity axiom of a fundamental group, a field of a class that Section 2 treats"
  CategoryTheory.PreGaloisCategory.IsFundamentalGroup.continuous_smul: "the continuity axiom of a fundamental group, a field of a class that Section 2 treats"
  CategoryTheory.PreGaloisCategory.IsFundamentalGroup.non_trivial': "the faithfulness axiom of a fundamental group, a field of a class that Section 2 treats"
families: []
requires: [V05, V13, V14, V24.C02, V24.C03, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The axioms of a fundamental group

### Overview

Section 2 of this chapter proves that the automorphism group $\mathrm{Aut}(F)$ of a fiber functor is a profinite group, and that $F$ gives an equivalence of the Galois category with the finite sets with a continuous action of $\mathrm{Aut}(F)$. It ends with a universal property. A compact topological group $G$ with an action on each fiber is canonically isomorphic to $\mathrm{Aut}(F)$ if it satisfies four conditions: the action is natural, it is transitive on the fibers of Galois objects, it is continuous, and only $1$ acts trivially.

In practice the group $G$ is known first. For a field, it is the absolute Galois group, and for a space, it is a completion of the topological fundamental group. The four conditions are then what a user must check. This section studies them one at a time. For each condition it says what the condition gives for the map $\rho : G \to \mathrm{Aut}(F)$, and examples show why the conditions (N) and (T) and the compactness of $G$ are needed.

The section uses the notation of Sections 1 and 2. The category $C$ is a Galois category, $F : C \to \mathbf{FinSet}$ is a fiber functor, and $\mathrm{Aut}(F)$ has the topology of Section 2. Group actions are in Volume 5, and topological groups are in Volume 14.

### Definitions

**Definition (Natural action on the fibers).** Let $G$ be a group with an action on each finite set $F(X)$. The action is natural if
$$F(f)(g \cdot x) = g \cdot F(f)(x)$$
for each morphism $f : X \to Y$ of $C$, each $g \in G$ and each $x \in F(X)$.

The condition says that $G$ acts on the functor $F$ and not only on each set $F(X)$. Without it, the actions on the fibers of different objects have no relation, and $g$ does not give an automorphism of $F$.

**Definition (The map to the automorphism group).** For a natural action, let $\rho(g)$ be the family of the maps $\rho(g)_X : F(X) \to F(X)$, $x \mapsto g \cdot x$.

**Definition (Fundamental group).** Let $G$ be a compact topological group with a natural action on the fibers of $F$. Then $G$ is a fundamental group of $F$ if these three conditions hold.

- (T) For each Galois object $X$, the group $G$ acts transitively on $F(X)$.
- (C) For each object $X$, the action of $G$ on $F(X)$ is continuous for the discrete topology on $F(X)$.
- (N) If $g \in G$ acts as the identity on $F(X)$ for each $X$, then $g = 1$.

By Section 2, condition (C) holds if and only if the stabilizer of each point of each fiber is an open subgroup of $G$. Condition (N) is a faithfulness condition: $G$ acts faithfully on the family of all fibers. Condition (T) asks for transitivity only on Galois objects, because these are the objects that Section 1 uses to represent the points of the fibers.

### Theorems and proofs

The first result says that a natural action is the same as a group homomorphism to $\mathrm{Aut}(F)$.

**Lemma (The map is a homomorphism).** For a natural action, each $\rho(g)$ is an automorphism of $F$, and $\rho : G \to \mathrm{Aut}(F)$ is a group homomorphism.

*Proof.* The map $x \mapsto g \cdot x$ is a bijection of $F(X)$, with the inverse $x \mapsto g^{-1} \cdot x$. The naturality condition says that the family $\rho(g)$ is a natural transformation $F \to F$. Its inverse is $\rho(g^{-1})$, so $\rho(g) \in \mathrm{Aut}(F)$. The equations $(gh) \cdot x = g \cdot (h \cdot x)$ and $1 \cdot x = x$ give $\rho(gh) = \rho(g) \circ \rho(h)$ and $\rho(1) = 1$. $\square$

**Proposition (Faithfulness).** The map $\rho$ is injective if and only if condition (N) holds.

*Proof.* The kernel of $\rho$ is the set of the $g$ with $\rho(g) = 1$, that is, the set of the $g$ that act as the identity on each fiber. Condition (N) says that this kernel is $\{1\}$. A group homomorphism is injective if and only if its kernel is $\{1\}$. $\square$

**Proposition (Continuity).** If condition (C) holds, then $\rho$ is continuous.

*Proof.* By the definition of the topology in Section 2, it is enough to show that each coordinate $G \to \mathrm{Aut}(F(X))$, $g \mapsto \rho(g)_X$, is continuous for the discrete topology on the finite group $\mathrm{Aut}(F(X))$. The preimage of a permutation $\sigma$ is the set of the $g$ with $g \cdot x = \sigma(x)$ for each $x \in F(X)$. For one $x$, this set is empty or a coset $h \cdot \mathrm{Stab}_G(x)$, and it is open by (C). The fiber $F(X)$ is finite, so the preimage is a finite intersection of open sets, and it is open. $\square$

The next lemma is the key step for surjectivity. It uses naturality and the transitivity of $\mathrm{Aut}(X)$ on the fiber of a Galois object.

**Lemma (One point is enough).** Let the action be natural, let $X$ be a Galois object and let $t$ be an endomorphism of $F$. If $g \cdot x = t_X(x)$ for one point $x \in F(X)$, then $g \cdot y = t_X(y)$ for each $y \in F(X)$.

*Proof.* Because $X$ is Galois, $\mathrm{Aut}(X)$ acts transitively on $F(X)$ by Section 1. So $y = F(\varphi)(x)$ for some $\varphi \in \mathrm{Aut}(X)$. By the naturality of the action and the naturality of $t$,
$$g \cdot y = g \cdot F(\varphi)(x) = F(\varphi)(g \cdot x) = F(\varphi)(t_X(x)) = t_X(F(\varphi)(x)) = t_X(y).$$
This proves the lemma. $\square$

**Proposition (Transitivity and surjectivity).** Let $G$ be compact with a natural and continuous action. Then $\rho$ is surjective if and only if condition (T) holds. If $\rho$ is surjective, then $G$ acts transitively on $F(X)$ for each connected object $X$.

*Proof.* Suppose that (T) holds, and let $t \in \mathrm{Aut}(F)$. For each pointed Galois object $(A, a)$, condition (T) gives $g \in G$ with $g \cdot a = t_A(a)$, and by the lemma such a $g$ agrees with $t$ on all of $F(A)$. The compactness argument in the proof of the universal property of Section 2 then gives one $g$ that agrees with $t$ on every Galois object, and Section 1 shows that $\rho(g) = t$. Conversely, suppose that $\rho$ is surjective, and let $X$ be connected. By the theorem on transitivity of Section 2, $\mathrm{Aut}(F)$ acts transitively on $F(X)$. Each element of $\mathrm{Aut}(F)$ is $\rho(g)$ for some $g$, and $\rho(g)_X(x) = g \cdot x$, so $G$ acts transitively on $F(X)$. Each Galois object is connected, so (T) follows. $\square$

**Corollary (Transitivity on connected objects).** A fundamental group of $F$ acts transitively on $F(X)$ for each connected object $X$, and not only for each Galois object.

*Proof.* By the proposition, condition (T) makes $\rho$ surjective, and then $G$ acts transitively on the fiber of each connected object. $\square$

The three propositions together give the universal property of Section 2: under (N), (C) and (T), the map $\rho$ is a continuous bijection from a compact space to the Hausdorff space $\mathrm{Aut}(F)$, so it is a homeomorphism and an isomorphism of groups.

### Examples

Each example uses a category of finite $G$-sets from Section 1, with the forgetful functor as the fiber functor.

**Example (Finite groups).** Let $G$ be a finite group with the discrete topology. Its action on each finite $G$-set is natural, because a morphism of $G$-sets commutes with the action. It is continuous, because $G$ is discrete. A Galois $G$-set is connected, so $G$ acts on it transitively. The set $G$ with the action by left multiplication is a finite $G$-set, and only $1$ fixes the point $1$. So $G$ is a fundamental group, and $\rho$ is an isomorphism.

**Counterexample (Condition (N) fails).** Let $C$ be the category of finite $\mathbb{Z}/2$-sets. Let $G = \mathbb{Z}/2 \times \mathbb{Z}/2$, with the discrete topology, act on each finite $\mathbb{Z}/2$-set through the first factor. The action is natural and continuous, and it is transitive on each Galois object, because the first factor alone acts transitively there. The element $(0, 1)$ acts as the identity on each fiber, but it is not the neutral element. So (N) fails. The map $\rho$ is surjective onto $\mathrm{Aut}(F) \cong \mathbb{Z}/2$, but its kernel has two elements.

**Counterexample (Condition (T) fails).** In the same category, let the trivial group $G = \{1\}$ act trivially on each fiber. The action is natural and continuous, and (N) holds. The object $\mathbb{Z}/2$ with the action by translation is Galois, and its fiber has two points, so $G$ does not act transitively on it. The map $\rho$ is not surjective, because $\mathrm{Aut}(F)$ has two elements.

**Counterexample (Compactness fails).** Let $C$ be the category of finite sets with a continuous action of the profinite group $\widehat{\mathbb{Z}}$. Section 2 shows that this category is a Galois category and that $\widehat{\mathbb{Z}}$ is a fundamental group of the forgetful functor, so $\mathrm{Aut}(F) \cong \widehat{\mathbb{Z}}$. Let the group $\mathbb{Z}$ with the discrete topology act through the map $\mathbb{Z} \to \widehat{\mathbb{Z}}$. The action is natural and continuous. Each continuous action of $\widehat{\mathbb{Z}}$ on a finite set factors through a finite quotient $\mathbb{Z}/n$, and $\mathbb{Z}$ maps onto $\mathbb{Z}/n$, so the orbits of $\mathbb{Z}$ and of $\widehat{\mathbb{Z}}$ are the same, and (T) holds. Only $0$ acts trivially on all the sets $\mathbb{Z}/n$, so (N) holds. But $\rho$ is the map $\mathbb{Z} \to \widehat{\mathbb{Z}}$, which is injective and not surjective. The proof of surjectivity needs the compactness of $G$, and $\mathbb{Z}$ is not compact.

### The library around it

Mathlib states the conditions as two classes. The class `IsNaturalSMul F G` has one field, and the class `IsFundamentalGroup F G` extends it with three fields.

::: mathlib
`CategoryTheory.PreGaloisCategory.IsNaturalSMul.naturality` · `Mathlib.CategoryTheory.Galois.IsFundamentalgroup`

The naturality condition: `F.map f (g • x) = g • F.map f x` for `g : G`, `f : X ⟶ Y` and `x : F.obj X`. The actions are instances `[∀ X, MulAction G (F.obj X)]`, so the statement uses the notation `•` of Mathlib for an action.

<?decl CategoryTheory.PreGaloisCategory.IsNaturalSMul.naturality?>
:::

The map $\rho$ is `toAut F G : G →* Aut F`, and `toAut_hom_app_apply` says that it acts on `F.obj X` by `g • x`.

- `CategoryTheory.PreGaloisCategory.IsFundamentalGroup.transitive_of_isGalois`: condition (T), as an instance of `MulAction.IsPretransitive G (F.obj X)` for each `X` with `[IsGalois X]`.
- `CategoryTheory.PreGaloisCategory.IsFundamentalGroup.continuous_smul`: condition (C), as an instance of `ContinuousSMul G (F.obj X)` for each `X`, where `F.obj X` has the discrete topology.
- `CategoryTheory.PreGaloisCategory.IsFundamentalGroup.non_trivial'`: condition (N), the statement that `g = 1` if `g • x = x` for each `X` and each `x : F.obj X`; the lemma `IsFundamentalGroup.non_trivial` restates it with explicit arguments.

The propositions of this section are the lemmas from which Mathlib proves the universal property. The proposition on faithfulness is `toAut_injective_of_non_trivial`, the proposition on continuity is `toAut_continuous`, and the lemma on one point is `action_ext_of_isGalois`. The two directions of the proposition on transitivity are `toAut_surjective_of_isPretransitive` and `isPretransitive_of_surjective`. Mathlib gives the corollary on connected objects as an instance for each `X` with `[IsConnected X]`.

#### Common errors

- The class `IsFundamentalGroup F G` needs `[TopologicalSpace G]`, `[IsTopologicalGroup G]` and `[CompactSpace G]` as parameters. Compactness is a hypothesis of the class, not a consequence of the conditions.
- The fields `transitive_of_isGalois` and `continuous_smul` are instances. A proof can use the transitivity of `G` on a Galois fiber without naming the field.
- The field `non_trivial'` has an apostrophe. The lemma `IsFundamentalGroup.non_trivial` without the apostrophe is the form for use in proofs.

### Exercises

1. (A) Let $C$ be the category of finite sets and $F$ the identity functor. Check the four conditions for the trivial group, and conclude that $\mathrm{Aut}(F)$ is trivial.
2. (A) Show that for a natural action, $\rho(g)_X$ is a bijection with the inverse $\rho(g^{-1})_X$.
3. (A) Let a topological group $G$ act on a finite set $S$. Show that the action is continuous for the discrete topology on $S$ if and only if each stabilizer is open.
4. (B) In the counterexample where (N) fails, find the kernel $K$ of $\rho$, and show that $\rho$ induces an isomorphism $G/K \cong \mathrm{Aut}(F)$.
5. (B) Let $G$ be compact with a natural and continuous action that satisfies (T). Show that $G/K \cong \mathrm{Aut}(F)$ as topological groups, where $K$ is the kernel of $\rho$.
6. (B) Let $G$ be a finite group. Prove the lemma on one point directly for the Galois object $G$ with the action by left multiplication.
7. (C) Let a group $G$ without a topology have a natural action that satisfies (T). Show that the image of $\rho$ is dense in $\mathrm{Aut}(F)$. Use the lemma on one point and the Galois representatives of Section 1. Deduce that the image of $\mathbb{Z}$ is dense in $\widehat{\mathbb{Z}}$ in the counterexample where compactness fails.

### Notes and history

The conditions of this section come from the theory of Grothendieck in SGA 1, where the fundamental group of a Galois category is the automorphism group of a fiber functor. A textbook identifies the absolute Galois group of a field, or the profinite completion of the fundamental group of a space, with $\mathrm{Aut}(F)$. In a formal library this identification is not free. The source file of Mathlib states the classes `IsNaturalSMul` and `IsFundamentalGroup` so that a user can work with a known group $G$ in the places where $\mathrm{Aut}(F)$ appears.

### Reference

<?reference?>

---
title: Scalar actions from the integers, from ring maps and on submodules
kind: theory
modules:
  - Mathlib.Algebra.Module.NatInt
  - Mathlib.Algebra.Module.RingHom
  - Mathlib.Algebra.Module.Bimodule
  - Mathlib.Algebra.Module.Submodule.Pointwise
explains:
  E2: [AddCommMonoid.toNatModule, AddCommGroup.toIntModule, AddCommMonoid.uniqueNatModule, RingHom.toModule, ringHomEquivModuleIsScalarTower, Subbimodule.smul_mem, Subbimodule.smul_mem', Subbimodule.toSubmodule, Subbimodule.toSubmodule', Submodule.pointwiseDistribMulAction]
  E1: auto
lower:
  AddCommMonoid.toNatModule: "a standard instance of Module: the action of the natural numbers by repeated addition"
  AddCommGroup.toIntModule: "a standard instance of Module: the action of the integers by repeated addition and negation"
  AddCommMonoid.uniqueNatModule: "the form of AddCommGroup.uniqueIntModule for the natural numbers acting on a monoid"
  RingHom.toModule: "a special case of Module.compHom for the ring S as a module over itself"
  ringHomEquivModuleIsScalarTower: "the converse of RingHom.toModule, a technical bijection between ring maps and scalar towers"
  Subbimodule.smul_mem: "a closure property of the API of Subbimodule.mk, the left half of its hypotheses"
  Subbimodule.smul_mem': "a closure property of the API of Subbimodule.mk, the right half of its hypotheses"
  Subbimodule.toSubmodule: "a forgetful map of the API of Subbimodule.mk to the submodules over the left ring"
  Subbimodule.toSubmodule': "a forgetful map of the API of Subbimodule.mk to the submodules over the right ring"
  Submodule.pointwiseDistribMulAction: "the action of a monoid on submodules by images, a special case of Submodule.map for the maps x to a x"
families: []
requires: [V05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Scalar actions from the integers, from ring maps and on submodules

### Overview

A module is an additive group with an action of a ring. Section 4 lists the actions that Mathlib puts on the standard types. This section proves the facts behind four of them. Each fact says where an action comes from, or why two actions agree.

The first fact is that each abelian group is a module over $\mathbb{Z}$, in exactly one way. So group theory for abelian groups is a part of module theory, and each additive map is $\mathbb{Z}$-linear. The same holds for commutative monoids and $\mathbb{N}$. The second fact is that a ring map $f : R \to S$ makes $S$ an $R$-module, and that each $R$-module structure on $S$ of the right kind comes from exactly one ring map. This is how an algebra over a ring is a module. The third fact describes bimodules: a module with two commuting actions is a module over a tensor product, and its submodules are closed under both actions. The fourth fact is that a monoid that acts on $M$ also acts on the submodules of $M$, by images.

None of these facts is deep. Each one is needed so that a proof can move between two descriptions of the same object, and the proofs below say exactly which axiom does the work.

### Definitions

**Definition (Action of the natural numbers).** Let $M$ be a commutative additive monoid. For $n \in \mathbb{N}$ and $x \in M$, put $n \cdot x = x + \dots + x$, with $n$ terms, and $0 \cdot x = 0$. This makes $M$ a module over $\mathbb{N}$.

The axioms are the rules of repeated addition: $(m + n) x = m x + n x$, $(m n) x = m (n x)$ and $n (x + y) = n x + n y$. The last rule needs the commutativity of $M$.

**Definition (Action of the integers).** Let $M$ be an abelian group. For $n \ge 0$ put $n \cdot x$ as above, and put $(-n) \cdot x = -(n \cdot x)$. This makes $M$ a module over $\mathbb{Z}$.

So each abelian group is a $\mathbb{Z}$-module, and its subgroups are its $\mathbb{Z}$-submodules. The structure theorem of Chapter 7 for finitely generated abelian groups uses this view.

**Definition (Module along a ring map).** Let $f : R \to S$ be a ring map. Then $S$ is an $R$-module with the action $r \cdot s = f(r) s$.

This is the restriction of scalars of Section 4, applied to $S$ as a module over itself. It is the module structure of an algebra: the field $\mathbb{C}$ is a real vector space through the inclusion $\mathbb{R} \to \mathbb{C}$, and $\mathbb{Z}/n$ is a $\mathbb{Z}$-module through the quotient map.

**Definition (Subbimodule).** Let $R$ be a commutative ring and let $A$ and $B$ be $R$-algebras. Let $M$ be a module over $A$ and over $B$, with the two actions compatible with $R$ and commuting: $a (b m) = b (a m)$. Then $M$ is a module over the tensor product $A \otimes_R B$, with $(a \otimes b) m = a (b m)$. A subbimodule of $M$ is a submodule of $M$ over $A \otimes_R B$.

A right action of $B$ is a left action of the opposite ring of $B$, so this definition covers the bimodules of the textbooks. The proposition below shows that a subbimodule is a subgroup closed under the action of $A$ and under the action of $B$. Forget one of the two actions, and a subbimodule becomes an $A$-submodule or a $B$-submodule of $M$.

**Definition (Action on submodules).** Let $\alpha$ be a monoid that acts on $M$ by additive maps that commute with the action of $R$: $a (r x) = r (a x)$. For $a \in \alpha$ and a submodule $S$ of $M$, put $a \cdot S = \{a x : x \in S\}$.

The map $x \mapsto a x$ is $R$-linear because the two actions commute. So $a \cdot S$ is the image of $S$ under a linear map, and it is a submodule by Section 12. The main case is $\alpha = R$ for a commutative ring $R$: then $a \cdot S$ is the set of the multiples $a x$ with $x \in S$.

### Theorems and proofs

**Proposition (Uniqueness of the action of the natural numbers).** Let $M$ be a commutative additive monoid. There is exactly one $\mathbb{N}$-module structure on $M$. For an abelian group, there is exactly one $\mathbb{Z}$-module structure.

*Proof.* Let $\star$ be an $\mathbb{N}$-module structure on $M$. The module axioms give $0 \star x = 0$ and $1 \star x = x$, and $(n + 1) \star x = n \star x + 1 \star x = n \star x + x$. By induction on $n$, $n \star x$ is the sum of $n$ copies of $x$. So $\star$ is the action of the definition. Section 4 proves the case of $\mathbb{Z}$ in the same way, with $(-n) \star x = -(n \star x)$ from $(-n) \star x + n \star x = 0 \star x = 0$. $\square$

**Corollary.** Each additive map $f : M \to N$ between commutative monoids is $\mathbb{N}$-linear, and each additive map between abelian groups is $\mathbb{Z}$-linear.

*Proof.* By induction, $f(x + \dots + x) = f(x) + \dots + f(x)$, so $f(n x) = n f(x)$ for $n \in \mathbb{N}$. For groups, also $f(-(n x)) = -f(n x) = -(n f(x))$. $\square$

**Proposition (Ring maps and scalar towers).** Let $R$ and $S$ be rings. The map that sends a ring map $f : R \to S$ to the action $r \cdot s = f(r) s$ is a bijection from the ring maps $R \to S$ to the $R$-module structures on $S$ that satisfy $(r \cdot s) t = r \cdot (s t)$ for all $r \in R$ and $s, t \in S$. The inverse sends an action to the map $r \mapsto r \cdot 1$.

*Proof.* The action $r \cdot s = f(r) s$ satisfies the axioms of a module, because $f$ preserves sums, products and $1$. It satisfies the condition, since $(f(r) s) t = f(r)(s t)$. Conversely, take an action with the condition, and put $g(r) = r \cdot 1$. The condition with $s = 1$ gives $r \cdot t = (r \cdot 1) t = g(r) t$. So the action is the action of $g$. The map $g$ is a ring map: $g(1) = 1$, $g(r + r') = g(r) + g(r')$ by the module axioms, and $g(r r') = r \cdot (r' \cdot 1) = r \cdot (1 \cdot g(r')) = (r \cdot 1) g(r') = g(r) g(r')$. Last, the map of the action of $f$ is $r \mapsto f(r) 1 = f(r)$. So the two constructions are inverse. $\square$

The condition $(r \cdot s) t = r \cdot (s t)$ is the scalar tower $R \to S \to S$. Without it, an $R$-module structure on $S$ need not come from a ring map: the action can ignore the product of $S$.

**Proposition (Closure of a subbimodule).** Let $p$ be a subbimodule of $M$. Then $a m \in p$ and $b m \in p$ for each $m \in p$, $a \in A$ and $b \in B$. Conversely, an additive submonoid of $M$ that is closed under the actions of $A$ and of $B$ is a subbimodule.

*Proof.* The element $a \otimes 1$ of $A \otimes_R B$ acts by $(a \otimes 1) m = a (1 \cdot m) = a m$, and $p$ is closed under the action of $A \otimes_R B$. In the same way $(1 \otimes b) m = b m$. For the converse, each element of $A \otimes_R B$ is a finite sum $\sum_k a_k \otimes b_k$, and it acts by $m \mapsto \sum_k a_k (b_k m)$. A submonoid closed under both actions is closed under these sums. $\square$

**Proposition (Action on submodules).** In the setting of the definition of the action on submodules, the rule $(a, S) \mapsto a \cdot S$ is an action of the monoid $\alpha$ on the submodules of $M$ that respects the sum: $1 \cdot S = S$, $(a b) \cdot S = a \cdot (b \cdot S)$, $a \cdot (S + T) = a \cdot S + a \cdot T$ and $a \cdot 0 = 0$.

*Proof.* Write $\mu_a$ for the linear map $x \mapsto a x$. Then $a \cdot S = \mu_a(S)$. The map $\mu_1$ is the identity, and $\mu_{ab} = \mu_a \circ \mu_b$ by the axiom $(ab) x = a (b x)$. The image along a composition is the image of the image, by Section 12. The image of a sum of submodules is the sum of the images, and the image of $0$ is $0$, by the Galois connection of Section 12. $\square$

### Examples

**Example (The group $\mathbb{Z}/6$ as a $\mathbb{Z}$-module).** In $\mathbb{Z}/6$, the action of the integers gives $4 \cdot \bar{5} = \bar{5} + \bar{5} + \bar{5} + \bar{5} = \overline{20} = \bar{2}$ and $(-4) \cdot \bar{5} = -\bar{2} = \bar{4}$. The quotient map $\mathbb{Z} \to \mathbb{Z}/6$ is a ring map, so it also makes $\mathbb{Z}/6$ a $\mathbb{Z}$-module, with $4 \cdot \bar{5} = \bar{4} \cdot \bar{5} = \overline{20} = \bar{2}$. The proposition on uniqueness says that the two structures agree, as this computation shows.

**Example (The complex numbers as a real vector space).** The inclusion $\mathbb{R} \to \mathbb{C}$ is a ring map. It makes $\mathbb{C}$ a real vector space with $r \cdot z = r z$, the structure of Chapter 2, Section 6. The map back is $r \mapsto r \cdot 1 = r$, the inclusion again. The complex conjugation $c : \mathbb{C} \to \mathbb{C}$ is also a ring map. As a ring map from $\mathbb{C}$ to $\mathbb{C}$, it gives the action $w \cdot z = \bar{w} z$ of $\mathbb{C}$ on itself. This is a second $\mathbb{C}$-module structure on $\mathbb{C}$, and it satisfies the scalar tower condition, as the proposition predicts.

**Example (Ideals of a polynomial ring as subbimodules).** Let $R = \mathbb{Q}$, $A = \mathbb{Q}[x]$, $B = \mathbb{Q}[y]$ and $M = \mathbb{Q}[x, y]$. The ring $A$ acts on $M$ by the product with polynomials in $x$, and $B$ by the product with polynomials in $y$. The two actions commute. A subbimodule of $M$ is a subgroup closed under the product by $x$ and by $y$, and by the rationals. Such a subgroup is closed under the product by each polynomial in $x$ and $y$, so it is an ideal of $\mathbb{Q}[x, y]$. For example, the ideal $(x, y)$ of the polynomials with constant term $0$ is a subbimodule. Seen as an $A$-submodule only, it is a $\mathbb{Q}[x]$-submodule of $\mathbb{Q}[x, y]$, and many more subspaces are $\mathbb{Q}[x]$-submodules, such as $x\mathbb{Q}[x]$.

**Example (Multiples of a submodule).** Let $R = \mathbb{Z}$ act on $M = \mathbb{Z}^2$, and let $S = \mathbb{Z}(1, 1) + \mathbb{Z}(0, 2)$. For $a = 3$, $3 \cdot S = \mathbb{Z}(3, 3) + \mathbb{Z}(0, 6)$, the image of $S$ under the map $x \mapsto 3x$. For $a = -1$, $(-1) \cdot S = S$, since $-1$ is a unit and $S$ is a subgroup. In general $a \cdot S = S$ for each unit $a$, because $a^{-1} \cdot (a \cdot S) = S$ gives $S \subseteq a \cdot S$ and $a \cdot S \subseteq S$.

### The library around it

Section 4 describes these structures as a part of the library. The proposition of uniqueness over $\mathbb{Z}$ is `AddCommGroup.uniqueIntModule`, and the general restriction of scalars is `Module.compHom`. The lemmas `Nat.cast_smul_eq_nsmul` and `Int.cast_smul_eq_zsmul` compare the action of a ring with the action of $\mathbb{N}$ and $\mathbb{Z}$.

- `AddCommMonoid.toNatModule`: the instance `Module ℕ M` for each `AddCommMonoid M`. The action is `nsmul`, the repeated sum. Each additive map becomes an `ℕ`-linear map by `AddMonoidHom.toNatLinearMap`.
- `AddCommGroup.toIntModule`: the instance `Module ℤ M` for each `AddCommGroup M`, with the action `zsmul`. The map `AddMonoidHom.toIntLinearMap` turns an additive map into a `ℤ`-linear map.
- `AddCommMonoid.uniqueNatModule`: a term of `Unique (Module ℕ M)`, the proposition on uniqueness. It is a definition, since `Unique` holds data.
- `RingHom.toModule`: the structure `Module R S` of a ring map `f : R →+* S`, with `RingHom.toModule_smul : x • y = f x * y`. It is an `abbrev` and not an instance, so a proof calls it with `letI`.
- `ringHomEquivModuleIsScalarTower`: the equivalence between `R →+* S` and the subtype of the structures `Module R S` that satisfy `IsScalarTower R S S`. The map back is `RingHom.smulOneHom`, and the key step of the proof is `smul_one_mul`.
- `Subbimodule.smul_mem` and `Subbimodule.smul_mem'`: for a submodule `p` of `M` over `TensorProduct R A B`, the closure of `p` under the actions of `A` and of `B`. The action of the tensor product is `TensorProduct.Algebra.module`, and `Subbimodule.mk` builds a subbimodule from the two closure properties.
- `Subbimodule.toSubmodule` and `Subbimodule.toSubmodule'`: the maps that forget a subbimodule to a `Submodule A M` and to a `Submodule B M`.
- `Submodule.pointwiseDistribMulAction`: the action `DistribMulAction α (Submodule R M)`, under the hypothesis `SMulCommClass α R M`. It is a definition, opened by `open Pointwise`. The lemma `Submodule.pointwise_smul_def` states that `a • S` is the image of `S`, and `Submodule.smul_eq_self_of_isUnit` states the fact of the last example.

### Exercises

1. (A) Compute $(-7) \cdot \bar{3}$ in the $\mathbb{Z}$-module $\mathbb{Z}/10$, and check the result with the ring map $\mathbb{Z} \to \mathbb{Z}/10$.
2. (A) Show that the ring map $\mathbb{Z} \to \mathbb{Q}$ gives the $\mathbb{Z}$-module structure of $\mathbb{Q}$ as an abelian group.
3. (B) Show that there is no ring map $\mathbb{Z}/2 \to \mathbb{Z}/3$, and deduce that $\mathbb{Z}/3$ has no $\mathbb{Z}/2$-module structure with the scalar tower condition. Then show that $\mathbb{Z}/3$ has no $\mathbb{Z}/2$-module structure at all. Hint: $2 \cdot x = (1 + 1) \cdot x$.
4. (C) Let $R = S = \mathbb{Q} \times \mathbb{Q}$, and let $\tau(a, b) = (a + b, b)$, an additive bijection of $S$ that is not a ring map. Show that $r \cdot s = \tau^{-1}(r \, \tau(s))$ is an $R$-module structure on $S$, and that it does not satisfy $(r \cdot s) t = r \cdot (s t)$. Hint: take $r = (1, 0)$, $s = (0, 1)$ and $t = (1, 0)$.
5. (B) Let $M = \mathbb{Q}^2$ with the action of the matrices $g \in M_2(\mathbb{Q})$ by $x \mapsto g x$. Show that this action commutes with the scalars of $\mathbb{Q}$, and compute $g \cdot L$ for $g = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and each of the lines $L = \mathbb{Q}(1, 0)$ and $L = \mathbb{Q}(1, 1)$.
6. (C) Let $A$ and $B$ be $R$-algebras and $M$ a bimodule as in the definition. Show that the subbimodules of $M$ form a complete lattice, and that the subbimodule generated by $m \in M$ is the set of the sums $\sum_k a_k (b_k m)$.

### Notes and history

The view of an abelian group as a $\mathbb{Z}$-module is the reason why the theory of modules over a principal ideal domain contains the theory of finitely generated abelian groups. The view of a bimodule as a module over a tensor product is standard in the theory of rings, where an $(A, B)$-bimodule is a left module over $A \otimes B^{\mathrm{op}}$.

In Mathlib, the actions of $\mathbb{N}$ and $\mathbb{Z}$ are built into the classes `AddMonoid` and `SubNegMonoid`, as the fields `nsmul` and `zsmul`. This choice lets a type such as `ℕ` or `ℤ` act on itself without two different instances. The pointwise action on submodules is not an instance by default, because it would conflict with other actions on sets.

### Reference

<?reference?>

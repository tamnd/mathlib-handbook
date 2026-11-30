---
title: Isotypic components and simple Artinian rings
kind: theory
modules:
  - Mathlib.RingTheory.SimpleModule.Isotypic
  - Mathlib.RingTheory.SimpleModule.WedderburnArtin
  - Mathlib.RingTheory.SimpleModule.IsAlgClosed
explains:
  E3: [IsSemisimpleModule.endAlgEquiv, isSimpleRing_isArtinianRing_iff, IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed]
  E2: [fullyInvariantSubmodule, isFullyInvariant_iff_isTwoSided, IsIsotypicOfType.linearEquiv_finsupp, iSupIndep.ringEquiv, iSupIndep.algEquiv, IsSimpleRing.tfae, IsSemisimpleRing.exists_algEquiv_pi_matrix_end_mulOpposite, IsSimpleRing.exists_algEquiv_matrix_end_mulOpposite, IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite, IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite, IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed]
  E1: auto
lower:
  fullyInvariantSubmodule: "the lattice of the fully invariant submodules, a tool for the E3 result IsSemisimpleModule.endAlgEquiv"
  isFullyInvariant_iff_isTwoSided: "the translation between fully invariant left ideals and two-sided ideals, a step of the proof of the E3 theorem isSimpleRing_isArtinianRing_iff"
  IsIsotypicOfType.linearEquiv_finsupp: "a consequence of the lemmas on semisimple modules of Section 5 for a module with one type of simple submodule"
  iSupIndep.ringEquiv: "the general form, for any direct sum of fully invariant submodules, of the E3 result IsSemisimpleModule.endAlgEquiv"
  iSupIndep.algEquiv: "the form of iSupIndep.ringEquiv with an algebra structure over a commutative ring"
  IsSimpleRing.tfae: "a variant of the E3 theorem isSimpleRing_isArtinianRing_iff that lists three equivalent conditions for a simple ring"
  IsSemisimpleRing.exists_algEquiv_pi_matrix_end_mulOpposite: "the form of the E3 theorem IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing of Section 5 that names the division rings as opposite endomorphism rings"
  IsSimpleRing.exists_algEquiv_matrix_end_mulOpposite: "the form of the E3 theorem IsSimpleRing.exists_algEquiv_matrix_divisionRing of Section 5 that names the division ring as an opposite endomorphism ring"
  IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite: "the form of the E3 theorem IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing of Section 5 for an algebra that is a finite module"
  IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite: "the form of the E3 theorem IsSimpleRing.exists_algEquiv_matrix_divisionRing of Section 5 for an algebra that is a finite module"
  IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed: "the case of one factor of the E3 theorem IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed"
families: []
requires: [V06.C02, V07.C01, V09.C01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Isotypic components and simple Artinian rings

### Overview

Section 5 writes a semisimple ring as a product of matrix rings. Its proof groups the simple summands of the ring by isomorphism type. This section makes that grouping a tool for every semisimple module. The simple submodules of one type add up to the isotypic component of that type, and a semisimple module is the direct sum of its isotypic components. An endomorphism maps each isotypic component into itself. So the endomorphism ring of a semisimple module is the product of the endomorphism rings of its isotypic components.

Two applications follow. The first characterizes the simple Artinian rings among the semisimple rings: they are the semisimple rings with one type of simple module. The second is the form of the theorem of Wedderburn and Artin over an algebraically closed field $F$: a finite-dimensional semisimple $F$-algebra is a product of full matrix rings over $F$. The section also gives the variants of the theorem of Section 5 that the library states.

In this section $R$ is a ring with $1$, not necessarily commutative, and modules are left modules. The notation of Section 5 is used: $\operatorname{End}_R(M)$ is the ring of $R$-linear maps $M \to M$, $M_d(E)$ is the ring of $d \times d$ matrices over $E$, and $E^{\mathrm{op}}$ is the opposite ring.

### Definitions

**Definition (Isotypic modules).** Let $S$ be a simple module. A module $M$ is isotypic of type $S$ if each simple submodule of $M$ is isomorphic to $S$. A module is isotypic if all its simple submodules are isomorphic to each other.

**Definition (Isotypic component).** Let $S$ be a simple module. The isotypic component $M_S$ of $M$ of type $S$ is the sum of all submodules of $M$ that are isomorphic to $S$.

The module $M_S$ depends only on the isomorphism class of $S$. It is a sum of simple submodules, so it is semisimple by the lemma on sums of simple modules in Section 5.

**Definition (Fully invariant submodule).** A submodule $N$ of $M$ is fully invariant if $\varphi(N) \subseteq N$ for each $\varphi \in \operatorname{End}_R(M)$.

The sum and the intersection of any family of fully invariant submodules are fully invariant, since $\varphi(\sum_i N_i) = \sum_i \varphi(N_i)$ and $\varphi(\bigcap_i N_i) \subseteq \bigcap_i \varphi(N_i)$. So the fully invariant submodules form a complete lattice inside the lattice of all submodules, with the same suprema and infima. The isotypic components are fully invariant: if $L \cong S$ and $\varphi \in \operatorname{End}_R(M)$, then $\varphi(L)$ is $0$ or isomorphic to $S$ by Schur's lemma, so $\varphi(L) \subseteq M_S$.

::: mathlib
`fullyInvariantSubmodule` · `Mathlib.RingTheory.SimpleModule.Isotypic`

The fully invariant submodules of `M`, as a `CompleteSublattice (Submodule R M)`. Membership is `Submodule.IsFullyInvariant`. The isotypic component is `isotypicComponent R M S`, the set of all isotypic components of simple type is `isotypicComponents R M`, and the two predicates are `IsIsotypicOfType R M S` and `IsIsotypic R M`.

<?decl fullyInvariantSubmodule?>
:::

### Theorems and proofs

#### Fully invariant submodules

**Lemma (Fully invariant ideals).** A left ideal $I$ of $R$ is fully invariant in the module $R$ if and only if $I$ is a two-sided ideal.

*Proof.* By the lemma on the ring as a module over itself in Section 5, the endomorphisms of $R$ are the right multiplications $x \mapsto x a$ with $a \in R$. So $I$ is fully invariant exactly when $I a \subseteq I$ for each $a \in R$, that is, when $I$ is a two-sided ideal. $\square$

In the library this is `isFullyInvariant_iff_isTwoSided`, with `I.IsTwoSided` for a two-sided ideal.

**Proposition (Endomorphisms of a direct sum of fully invariant submodules).** Let $M = \bigoplus_{i \in I} N_i$ be an internal direct sum of fully invariant submodules. Then the map $\varphi \mapsto (\varphi|_{N_i})_i$ is a ring isomorphism
$$\operatorname{End}_R(M) \cong \prod_{i \in I} \operatorname{End}_R(N_i).$$
If $R$ is an algebra over a commutative ring $R_0$, it is an isomorphism of $R_0$-algebras.

*Proof.* Each $\varphi$ maps $N_i$ into $N_i$, so the restriction $\varphi|_{N_i}$ is an endomorphism of $N_i$. The map respects sums and composition. It is injective, since $M$ is the sum of the $N_i$. For the inverse, let $\varphi_i \in \operatorname{End}_R(N_i)$. Each $x \in M$ is a finite sum $x = \sum_i x_i$ with unique $x_i \in N_i$. Put $\varphi(x) = \sum_i \varphi_i(x_i)$. This is $R$-linear and restricts to $\varphi_i$ on $N_i$. The action of $R_0$ commutes with the restrictions. $\square$

In the library this is `iSupIndep.ringEquiv`, with the hypotheses `iSupIndep N` for the independence, the equation that the supremum of the `N i` is `⊤` for the sum, and `IsFullyInvariant` for each `N i`. The form for algebras is `iSupIndep.algEquiv`.

#### Isotypic modules and isotypic components

**Proposition (Isotypic semisimple modules).** Let $M$ be a semisimple module that is isotypic of type $S$. Then $M$ is isomorphic to a direct sum $S^{(J)}$ of copies of $S$, for some index set $J$.

*Proof.* By the lemmas of Section 5, $M = \bigoplus_{j \in J} L_j$ for simple submodules $L_j$. Each $L_j$ is isomorphic to $S$, since $M$ is isotypic of type $S$. If $M = 0$, take $J = \emptyset$. $\square$

In the library this is `IsIsotypicOfType.linearEquiv_finsupp`, with the direct sum written as the module `ι →₀ S` of finitely supported functions.

The next theorem is the main result on isotypic components. It reduces the study of the endomorphisms of a semisimple module to the isotypic case.

**Theorem (Decomposition into isotypic components).** Let $M$ be a semisimple module, and let $\mathcal{T}$ be a set of simple modules that contains exactly one module of each isomorphism type that occurs as a submodule of $M$. Then:

1. $M = \bigoplus_{T \in \mathcal{T}} M_T$, an internal direct sum of the isotypic components.
2. Each $M_T$ is fully invariant.
3. Restriction gives a ring isomorphism $\operatorname{End}_R(M) \cong \prod_{T \in \mathcal{T}} \operatorname{End}_R(M_T)$, and an isomorphism of $R_0$-algebras if $R$ is an $R_0$-algebra.

*Proof.* (2) This is the remark after the definition of a fully invariant submodule.

(1) By Section 5, $M$ is the sum of its simple submodules. Each simple submodule lies in the component $M_T$ of its type, so $M = \sum_T M_T$. The sum is direct if $M_T \cap P = 0$ for each $T$, where $P = \sum_{T' \ne T} M_{T'}$. Assume that $M_T \cap P \ne 0$. It is a submodule of the semisimple module $M$, so it is semisimple by Section 5 and contains a simple submodule $L$.

By the lemma on sums of simple modules in Section 5, $M_T$ is a direct sum of submodules isomorphic to $T$. Since $L \ne 0$, the projection of $L$ to one of these summands is not zero. By Schur's lemma it is an isomorphism, so $L \cong T$. In the same way $P$ is a direct sum of simple submodules, each of a type $T' \ne T$, and the projection of $L$ to one of them is an isomorphism. So $L \cong T'$ with $T' \ne T$. The two types of $L$ are different, which is impossible. So $M_T \cap P = 0$.

(3) Apply the proposition on direct sums of fully invariant submodules to (1) and (2). $\square$

So an endomorphism of a semisimple module is a family of endomorphisms of its isotypic components. For a finite direct sum $M \cong S_1^{d_1} \oplus \cdots \oplus S_k^{d_k}$ the component of type $S_i$ is $S_i^{d_i}$, and the theorem with the lemma on endomorphisms of a direct sum in Section 5 gives $\operatorname{End}_R(M) \cong \prod_i M_{d_i}(\operatorname{End}_R(S_i))$.

::: mathlib
`IsSemisimpleModule.endAlgEquiv` · `Mathlib.RingTheory.SimpleModule.Isotypic`

Part 3 of the theorem. For `[IsSemisimpleModule R M]` and an `R₀`-module structure on `M` compatible with `R`, it is an isomorphism of `R₀`-algebras from `Module.End R M` to the product of the rings `Module.End R c` over the components `c` in `isotypicComponents R M`. It comes from `iSupIndep.algEquiv`.

<?decl IsSemisimpleModule.endAlgEquiv?>
:::

#### Simple Artinian rings

A simple ring has only two two-sided ideals, but it can have many left ideals. The theorem of Section 5 shows that a simple Artinian ring is a matrix ring over a division ring. The next theorem says which semisimple rings arise in this way.

**Theorem (Simple Artinian rings are the isotypic semisimple rings).** For a ring $R$ the following are equivalent:

1. $R$ is simple and satisfies the descending chain condition on left ideals.
2. $R$ is nonzero, semisimple, and isotypic as a module over itself.

*Proof.* (1) implies (2). A simple ring is nonzero. Step 1 and Step 2 of the proof of the theorem on simple Artinian rings in Section 5 give a simple left ideal $L$ with $R = \sum_{r \in R} L r$, where each $L r$ is $0$ or isomorphic to $L$. By the lemma on sums of simple modules, $R$ is semisimple and is a direct sum $\bigoplus_{j} L_j$ with each $L_j \cong L$. Let $L'$ be any simple left ideal. Its projection to some $L_j$ is not zero, so $L' \cong L_j \cong L$ by Schur's lemma. So $R$ is isotypic of type $L$.

(2) implies (1). Step 1 of the proof of the theorem of Wedderburn and Artin in Section 5 shows that $R$ is a finite direct sum $L_1 \oplus \cdots \oplus L_n$ of simple left ideals. By Step 1 of the proof of the theorem of Hopkins and Levitzki in Section 3, a finite direct sum of simple modules is Artinian. So $R$ satisfies the descending chain condition on left ideals.

Let $I \ne 0$ be a two-sided ideal. It is a submodule of the semisimple module $R$, so it contains a simple left ideal $L$, and $R = L \oplus C$ for a left ideal $C$. Let $L'$ be any simple left ideal. Since $R$ is isotypic, there is an isomorphism $\alpha : L \to L'$. Define $\varphi \in \operatorname{End}_R(R)$ by $\varphi = \alpha$ on $L$ and $\varphi = 0$ on $C$. By the lemma on fully invariant ideals, $I$ is fully invariant, so $L' = \varphi(L) \subseteq \varphi(I) \subseteq I$. So $I$ contains every simple left ideal. Their sum is $R$ by Section 5, so $I = R$. Since $R \ne 0$, the ring $R$ is simple. $\square$

::: mathlib
`isSimpleRing_isArtinianRing_iff` · `Mathlib.RingTheory.SimpleModule.WedderburnArtin`

The theorem, in the form `IsSimpleRing R ∧ IsArtinianRing R ↔ IsSemisimpleRing R ∧ IsIsotypic R R ∧ Nontrivial R`. The class `IsArtinianRing R` is the descending chain condition on left ideals, and `Nontrivial R` says that $R \ne 0$.

<?decl isSimpleRing_isArtinianRing_iff?>
:::

For a ring that is already known to be simple, the conditions become shorter.

**Corollary (Three conditions on a simple ring).** Let $R$ be a simple ring. Then the following are equivalent: $R$ is semisimple; $R$ satisfies the descending chain condition on left ideals; $R$ has a minimal nonzero left ideal.

*Proof.* The descending chain condition gives a minimal nonzero left ideal, as in Step 1 of the proof in Section 5. A minimal nonzero left ideal $L$ is a simple module, and Steps 2 and 3 of that proof show that $R = \sum_r L r$ is semisimple. A semisimple ring is a finite direct sum of simple left ideals, as in the proof of the theorem, so it satisfies the descending chain condition. $\square$

In the library this is `IsSimpleRing.tfae`, with `∃ I, IsAtom I` for the existence of a minimal nonzero left ideal.

#### Variants of the theorem of Wedderburn and Artin

The proof of the theorem of Wedderburn and Artin in Section 5 gives more than the statement. Its Step 2 names the division rings: they are the opposite rings of the endomorphism rings of the simple left ideals.

**Corollary (The division rings of the theorem).** Let $R$ be a semisimple $R_0$-algebra. Then there are simple left ideals $S_1, \dots, S_k$ of $R$ and integers $d_i \ge 1$ with an isomorphism of $R_0$-algebras
$$R \cong \prod_{i = 1}^k M_{d_i}\bigl(\operatorname{End}_R(S_i)^{\mathrm{op}}\bigr).$$
If $R$ is simple and Artinian, then $k = 1$.

*Proof.* Step 1 of the proof in Section 5 writes $R$ as a finite direct sum of simple left ideals, grouped into types $S_1, \dots, S_k$. Step 2 and the lemma on opposite matrix rings give $R \cong \prod_i M_{d_i}(E_i)^{\mathrm{op}} \cong \prod_i M_{d_i}(E_i^{\mathrm{op}})$ with $E_i = \operatorname{End}_R(S_i)$. If $R$ is simple and Artinian, it is isotypic by the theorem above, so $k = 1$. $\square$

In the library these are `IsSemisimpleRing.exists_algEquiv_pi_matrix_end_mulOpposite` and, for a simple Artinian ring, `IsSimpleRing.exists_algEquiv_matrix_end_mulOpposite`.

**Corollary (Finite algebras).** Let $R$ be a semisimple $R_0$-algebra that is finitely generated as an $R_0$-module. Then the division rings $D_i$ in the theorem of Wedderburn and Artin can be chosen finitely generated as $R_0$-modules.

*Proof.* Each factor $M_{d_i}(D_i)$ is the image of $R$ under a projection of $R_0$-algebras, so it is a finitely generated $R_0$-module. The map that sends a matrix to its entry at the place $(1, 1)$ is a surjective $R_0$-linear map $M_{d_i}(D_i) \to D_i$. So $D_i$ is finitely generated. $\square$

In the library these are `IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite` and `IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite`, with the hypothesis `[Module.Finite R₀ R]`.

Over an algebraically closed field the division rings disappear. A field $F$ is algebraically closed if each polynomial of positive degree in $F[X]$ has a root in $F$. Then each irreducible polynomial over $F$ has degree $1$.

**Lemma (Division algebras over an algebraically closed field).** Let $F$ be an algebraically closed field and $D$ a division ring that is an $F$-algebra of finite dimension. Then the map $F \to D$ is bijective.

*Proof.* The image of $F$ is in the center of $D$, so it is enough to show that each $x \in D$ is in this image. The elements $1, x, x^2, \dots$ are linearly dependent over $F$, since $\dim_F D$ is finite. So there is a monic polynomial $p \in F[X]$ of least degree with $p(x) = 0$. If $p = g h$ with $g, h$ of positive degree, then $g(x) h(x) = 0$, because the coefficients are central. Since $D$ has no zero divisors, $g(x) = 0$ or $h(x) = 0$, against the minimality of the degree. So $p$ is irreducible, and $p = X - a$ for some $a \in F$. So $x = a$. $\square$

**Theorem (Wedderburn and Artin over an algebraically closed field).** Let $F$ be an algebraically closed field and $R$ a semisimple $F$-algebra of finite dimension. Then there are integers $k \ge 0$ and $d_1, \dots, d_k \ge 1$ with an isomorphism of $F$-algebras
$$R \cong M_{d_1}(F) \times \cdots \times M_{d_k}(F).$$
In particular $\dim_F R = d_1^2 + \cdots + d_k^2$.

*Proof.* By the corollary on finite algebras, $R \cong \prod_i M_{d_i}(D_i)$ as $F$-algebras, with division rings $D_i$ that are $F$-algebras of finite dimension. By the lemma, the map $F \to D_i$ is an isomorphism of $F$-algebras. It induces an isomorphism $M_{d_i}(F) \cong M_{d_i}(D_i)$. The dimension of $M_d(F)$ over $F$ is $d^2$. $\square$

If $R$ is also simple, then $k = 1$ and $R \cong M_d(F)$, by the theorem on simple Artinian rings. A finite-dimensional algebra is Artinian by Section 2, so this applies to each finite-dimensional simple $F$-algebra.

::: mathlib
`IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed` · `Mathlib.RingTheory.SimpleModule.IsAlgClosed`

The theorem, for `[Field F] [IsAlgClosed F] [Algebra F R] [IsSemisimpleRing R] [FiniteDimensional F R]`. It gives `n` and sizes `d i` with `NeZero (d i)`, and an `F`-algebra isomorphism from `R` to `(i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) F`. The case of a simple ring is `IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed`.

<?decl IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed?>
:::

### Examples

**Example (Two types).** Let $k$ be a field and $R = k \times k$. The simple modules are $S_1 = k \times 0$ and $S_2 = 0 \times k$, and they are not isomorphic, since $(1, 0)$ kills $S_2$ and not $S_1$. Let $M = S_1^2 \oplus S_2$. Its isotypic components are $S_1^2$ and $S_2$, and the theorem on isotypic components gives $\operatorname{End}_R(M) \cong M_2(k) \times k$. The ring $R$ itself is semisimple and not isotypic, and indeed it is not simple: $k \times 0$ is a two-sided ideal.

**Example (A line is not fully invariant).** Let $k$ be a field, $R = k$ and $M = k^2$. The module $M$ is isotypic of type $k$, so its only isotypic component is $M$. The line $k \times 0$ is a submodule, but it is not fully invariant: the swap $(x, y) \mapsto (y, x)$ moves it. The fully invariant submodules of $M$ are only $0$ and $M$.

**Example (A complex group algebra).** Let $R = \mathbb{C}[X]/(X^3 - 1)$. The polynomial $X^3 - 1$ has the three distinct roots $1, \omega, \omega^2$ with $\omega = e^{2 \pi i / 3}$, so the Chinese remainder theorem of Chapter 1 gives $R \cong \mathbb{C} \times \mathbb{C} \times \mathbb{C}$. This is the theorem over the algebraically closed field $\mathbb{C}$ with $k = 3$ and $d_1 = d_2 = d_3 = 1$, and $\dim_{\mathbb{C}} R = 3 = 1 + 1 + 1$. Over $\mathbb{R}$ the same construction gives $\mathbb{R} \times \mathbb{C}$ by Section 5, and the division ring $\mathbb{C}$ appears because $\mathbb{R}$ is not algebraically closed.

**Counterexample (Algebraic closure is needed).** The real quaternions $\mathbb{H}$ form a division ring of dimension $4$ over $\mathbb{R}$. So $\mathbb{H}$ is a simple semisimple $\mathbb{R}$-algebra. A product of rings $M_{d_i}(\mathbb{R})$ is $\mathbb{R}$ or has zero divisors, and $\mathbb{H}$ is neither.

### The library around it

The variants of the theorem of Wedderburn and Artin are in `Mathlib.RingTheory.SimpleModule.WedderburnArtin` and `Mathlib.RingTheory.SimpleModule.IsAlgClosed`.

- `IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed`: a finite-dimensional simple algebra over an algebraically closed field `F` is isomorphic to `Matrix (Fin n) (Fin n) F` as an `F`-algebra.
- `IsSimpleRing.exists_algEquiv_matrix_end_mulOpposite`: a simple Artinian ring is a matrix ring over the opposite of the endomorphism ring of a simple left ideal.

Common errors of a learner:

- `IsIsotypicOfType R M S` does not ask that `S` is simple, or that `M` has a simple submodule. The zero module is isotypic of every type.
- `IsSemisimpleModule.endAlgEquiv` needs a `DecidableEq` instance on the set `isotypicComponents R M`. Use `Classical.decEq` when no other instance is present.

### Exercises

1. (A) Let $R = k \times k \times k$ for a field $k$, and $M = R^2$. Find the isotypic components of $M$ and the ring $\operatorname{End}_R(M)$.
2. (A) Show that the isotypic component $M_S$ is $0$ if $M$ has no submodule isomorphic to $S$.
3. (A) Let $R = M_2(k)$ for a field $k$. Show that $R$ is isotypic as a module over itself, of the type of the column space $k^2$.
4. (B) Let $M$ be a semisimple module and $N$ a submodule. Show that $N$ is fully invariant if and only if $N$ is a sum of isotypic components of $M$.
5. (B) Let $F$ be algebraically closed and $R$ a commutative semisimple $F$-algebra of finite dimension $n$. Show that $R \cong F^n$.
6. (B) Find all $F$-algebras of dimension $5$ over an algebraically closed field $F$ that are semisimple, up to isomorphism.
7. (C) Let $R$ be semisimple with $R \cong \prod_i M_{d_i}(D_i)$. Show that the two-sided ideals of $R$ are the products of the factors over the subsets of the index set, and that they are the isotypic components of $R$ and their sums.

### Notes and history

The decomposition into isotypic components is the module form of the grouping of irreducible representations by type. In the representation theory of a finite group $G$ over $\mathbb{C}$, the group algebra is semisimple, and the theorem over an algebraically closed field writes it as a product of matrix rings $M_{d_i}(\mathbb{C})$, one for each irreducible representation, with $|G| = \sum_i d_i^2$. The proofs here follow Lang, *Algebra*, Chapter XVII.

### Reference

<?reference?>

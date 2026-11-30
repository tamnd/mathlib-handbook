---
title: The structure theorem for finitely generated abelian groups
kind: theory
modules:
  - Mathlib.GroupTheory.FiniteAbelian.Basic
  - Mathlib.Algebra.FreeAbelianGroup.Finsupp
explains:
  E3: [AddCommGroup.equiv_free_prod_directSum_zmod, FreeAddCommGroup.equivFinsupp]
  E1: auto
families: []
requires: [V02.C02, V02.C03, V05.C04, V05.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The structure theorem for finitely generated abelian groups

### Overview

A finitely generated commutative group is a product of copies of $\mathbb{Z}$ and of cyclic groups of prime power order. So the groups $\mathbb{Z}$ and $\mathbb{Z}/p^e$ are the building blocks of all such groups, and two numbers describe a factor: the prime and the exponent. Section 2 of this chapter states this theorem and its library. This section proves it.

The idea of the proof is linear algebra over $\mathbb{Z}$. A group $G$ with $m$ generators is a quotient $\mathbb{Z}^m / K$. The main lemma chooses a basis $f_1, \dots, f_m$ of $\mathbb{Z}^m$ and integers $d_1, \dots, d_r \ge 1$ such that $d_1 f_1, \dots, d_r f_r$ is a basis of $K$. Then $G \cong \mathbb{Z}/d_1 \times \dots \times \mathbb{Z}/d_r \times \mathbb{Z}^{m - r}$, and the Chinese remainder theorem splits each $\mathbb{Z}/d_i$ into prime powers. The main lemma is the theorem on the Smith normal form of an integer matrix, in the language of subgroups.

In this section groups are additive and commutative. For $x_1, \dots, x_k \in A$, the elements are a basis of $A$ if each $a \in A$ is $a = c_1 x_1 + \dots + c_k x_k$ for exactly one family $(c_i) \in \mathbb{Z}^k$. Then $c \mapsto \sum c_i x_i$ is an isomorphism $\mathbb{Z}^k \to A$. The standard basis of $\mathbb{Z}^m$ is $e_1, \dots, e_m$.

The groups $\mathbb{Z}^m$ enter as free abelian groups. The last theorem of this section proves that the free abelian group on a set $X$ is the group of finitely supported functions $X \to \mathbb{Z}$, so the free abelian group on $m$ generators is $\mathbb{Z}^m$. This is why each commutative group with $m$ generators is a quotient of $\mathbb{Z}^m$.

### Definitions

**Definition (Finitely generated group).** A group $G$ is finitely generated if there are $g_1, \dots, g_m \in G$ such that each element of $G$ is $c_1 g_1 + \dots + c_m g_m$ for some $c_i \in \mathbb{Z}$.

The library form is the class `AddGroup.FG`, which says that the top subgroup is the closure of a finite set; Chapter 4, Section 5 treats it. For a commutative group, the closure of $\{g_1, \dots, g_m\}$ is the set of the sums $\sum c_i g_i$. The groups $\mathbb{Z}^n$, the finite groups and their products are finitely generated. The group $\mathbb{Q}$ is not, by the counterexample below.

**Definition (Finitely supported functions).** For a set $X$, the group $X \to_0 \mathbb{Z}$ consists of the functions $f : X \to \mathbb{Z}$ that are $0$ outside a finite set, with pointwise addition. For $x \in X$, $\delta_x$ is the function with value $1$ at $x$ and $0$ elsewhere.

A finitely supported function is the list of coefficients of a formal sum $\sum_x n_x\, x$. For a finite set $X$ with $m$ elements, each function $X \to \mathbb{Z}$ is finitely supported, and $X \to_0 \mathbb{Z}$ is $\mathbb{Z}^m$ with the standard basis $(\delta_x)$. The free abelian group on $X$ of Section 2 has the generators $\operatorname{of}(x)$ and the universal property: each map from $X$ to a commutative group $B$ extends to exactly one homomorphism to $B$. The library type is `X →₀ ℤ`, and $\delta_x$ is `Finsupp.single x 1`.

### Theorems and proofs

**Lemma 1 (Rank of $\mathbb{Z}^n$).** If $\mathbb{Z}^a \cong \mathbb{Z}^b$, then $a = b$.

*Proof.* An isomorphism $\theta : \mathbb{Z}^a \to \mathbb{Z}^b$ maps $2 \mathbb{Z}^a$ onto $2 \mathbb{Z}^b$, so it induces an isomorphism $\mathbb{Z}^a / 2 \mathbb{Z}^a \cong \mathbb{Z}^b / 2 \mathbb{Z}^b$. The first group is $(\mathbb{Z}/2)^a$ with $2^a$ elements, and the second has $2^b$ elements. So $a = b$. $\square$

**Lemma 2 (Subgroups of $\mathbb{Z}^n$).** Each subgroup $K \le \mathbb{Z}^n$ has a basis of at most $n$ elements.

*Proof.* Use induction on $n$. For $n = 0$ the group is $0$ and the empty family is a basis. Let $n \ge 1$, and let $\pi : \mathbb{Z}^n \to \mathbb{Z}$ be the last coordinate. Its kernel is $\mathbb{Z}^{n-1} \times 0$, and $K_0 = K \cap \ker \pi$ has a basis $x_1, \dots, x_s$ with $s \le n - 1$, by induction. The image $\pi(K)$ is a subgroup of $\mathbb{Z}$, so $\pi(K) = d \mathbb{Z}$ for some $d \ge 0$. If $d = 0$, then $K = K_0$. Otherwise choose $k_0 \in K$ with $\pi(k_0) = d$. For $k \in K$, write $\pi(k) = c d$. Then $k - c k_0 \in K_0$, so $k = c k_0 + \sum c_i x_i$. The coefficient $c$ is unique, since $\pi(k) = c d$ and $d \ne 0$, and then the $c_i$ are unique. So $k_0, x_1, \dots, x_s$ is a basis of $K$ with $s + 1 \le n$ elements. $\square$

**Lemma 3 (Stacked bases).** Let $K \le \mathbb{Z}^m$. There are a basis $f_1, \dots, f_m$ of $\mathbb{Z}^m$, a number $r \le m$ and integers $d_1, \dots, d_r \ge 1$ such that $d_1 f_1, \dots, d_r f_r$ is a basis of $K$.

*Proof.* Use induction on $m$. If $K = 0$, take the standard basis and $r = 0$. This covers $m = 0$. Let $K \ne 0$. For each homomorphism $\varphi : \mathbb{Z}^m \to \mathbb{Z}$, the image $\varphi(K)$ is $d_\varphi \mathbb{Z}$ with $d_\varphi \ge 0$. Some coordinate function is not $0$ on $K$, so some $d_\varphi$ is positive. Choose $\varphi$ with the least positive $d = d_\varphi$, and choose $k \in K$ with $\varphi(k) = d$.

Step 1: $d$ divides $\psi(k)$ for each homomorphism $\psi : \mathbb{Z}^m \to \mathbb{Z}$. Let $g = \gcd(d, \psi(k))$. By the theorem of Bézout of Volume 2, Chapter 2, Section 1, $g = u d + v \psi(k)$ for some $u, v \in \mathbb{Z}$. The homomorphism $\chi = u \varphi + v \psi$ has $\chi(k) = g > 0$, so $0 < d_\chi \le g \le d$. By the choice of $d$, $d_\chi = d$, so $g = d$ and $d \mid \psi(k)$.

Step 2: the splitting. By Step 1 with the coordinate functions, each coordinate of $k$ is a multiple of $d$, so $k = d f$ for some $f \in \mathbb{Z}^m$. Then $d \varphi(f) = d$, so $\varphi(f) = 1$. Each $x \in \mathbb{Z}^m$ is $x = \varphi(x) f + (x - \varphi(x) f)$ with $x - \varphi(x) f \in \ker \varphi$, and this decomposition into $\mathbb{Z} f$ and $\ker \varphi$ is unique, since $\varphi(c f) = c$. In the same way each $x \in K$ has $\varphi(x) = c d$ for some $c$, and $x = c k + (x - c k)$ with $x - c k \in K' = K \cap \ker \varphi$.

Step 3: the induction. By Lemma 2, $\ker \varphi$ has a basis of some $s$ elements. With $f$ it gives a basis of $\mathbb{Z}^m$ with $s + 1$ elements, so $s = m - 1$ by Lemma 1, and $\ker \varphi \cong \mathbb{Z}^{m-1}$. By induction there are a basis $f_2, \dots, f_m$ of $\ker \varphi$ and $d_2, \dots, d_r \ge 1$ such that $d_2 f_2, \dots, d_r f_r$ is a basis of $K'$. Put $f_1 = f$ and $d_1 = d$. By Step 2, $f_1, \dots, f_m$ is a basis of $\mathbb{Z}^m$ and $d_1 f_1 = k, d_2 f_2, \dots, d_r f_r$ is a basis of $K$. $\square$

**Theorem (Structure of finitely generated abelian groups).** Let $G$ be a finitely generated commutative group. There are $n \ge 0$, finitely many primes $p_1, \dots, p_s$ and exponents $e_1, \dots, e_s \ge 1$ with
$$G \cong \mathbb{Z}^n \times \mathbb{Z}/p_1^{e_1} \times \dots \times \mathbb{Z}/p_s^{e_s}.$$

::: mathlib
`AddCommGroup.equiv_free_prod_directSum_zmod` · `Mathlib.GroupTheory.FiniteAbelian.Basic`

For `[AddCommGroup G] [AddGroup.FG G]`, it gives `n`, a finite type `ι`, primes `p i` and exponents `e i` with `Nonempty (G ≃+ (Fin n →₀ ℤ) × ⨁ i, ZMod (p i ^ e i))`. Here `Fin n →₀ ℤ` is $\mathbb{Z}^n$, and the theorem gives no condition $e_i \ge 1$: a factor `ZMod 1` is trivial. Mathlib proves it from the structure of finitely generated modules over a principal ideal domain, `Module.equiv_free_prod_directSum`.

<?decl AddCommGroup.equiv_free_prod_directSum_zmod?>
:::

*Proof.* Let $g_1, \dots, g_m$ generate $G$. The homomorphism $\rho : \mathbb{Z}^m \to G$, $c \mapsto \sum c_i g_i$, is onto. Let $K = \ker \rho$. By the first isomorphism theorem of Chapter 5, Section 1, $G \cong \mathbb{Z}^m / K$. Choose $f_i$ and $d_i$ by Lemma 3. The basis $f_1, \dots, f_m$ gives an isomorphism $\mathbb{Z}^m \to \mathbb{Z}^m$ that sends $\sum c_i f_i$ to $(c_1, \dots, c_m)$, and it maps $K$ onto $d_1 \mathbb{Z} \times \dots \times d_r \mathbb{Z} \times 0$. So
$$G \cong \mathbb{Z}/d_1 \times \dots \times \mathbb{Z}/d_r \times \mathbb{Z}^{m - r}.$$
The last step splits each factor. If $a, b \ge 1$ are coprime, the map $\mathbb{Z}/ab \to \mathbb{Z}/a \times \mathbb{Z}/b$, $x \mapsto (x \bmod a, x \bmod b)$, is a homomorphism. It is onto by the Chinese remainder theorem of Volume 2, Chapter 3, Section 2, and both groups have $a b$ elements, so it is an isomorphism. Write $d_i = q_1^{a_1} \cdots q_t^{a_t}$ with distinct primes $q_j$, by the fundamental theorem of arithmetic of Volume 2, Chapter 2, Section 2. Induction on $t$ gives $\mathbb{Z}/d_i \cong \mathbb{Z}/q_1^{a_1} \times \dots \times \mathbb{Z}/q_t^{a_t}$. For $d_i = 1$ the factor is $0$ and drops out. Put $n = m - r$ and collect the prime powers. $\square$

The numbers in the theorem are unique: $n$ and the family of the $p_i^{e_i}$, up to order. The proof of uniqueness counts the elements $x$ with $p^k x = 0$; Exercise 6 asks for it. The library form of the theorem does not state the uniqueness.

The last theorem identifies the free abelian group of Section 2 with the group of finitely supported functions. It gives two descriptions of the same group: the universal property defines maps out of it, and the coefficients compute in it.

**Theorem (Free abelian groups are groups of finitely supported functions).** Let $X$ be a type. There is an isomorphism of additive groups $\varphi$ from the free abelian group on $X$ to $X \to_0 \mathbb{Z}$ with $\varphi(\operatorname{of} x) = \delta_x$ for each $x \in X$. Its inverse $\psi$ sends a finitely supported function $f$ to $\sum_{x} f(x) \cdot \operatorname{of}(x)$, a sum over the finite set where $f(x) \ne 0$.

*Proof.* The group $X \to_0 \mathbb{Z}$ is commutative. The universal property of the free abelian group, from Section 2 of this chapter, applied to $x \mapsto \delta_x$ gives a homomorphism $\varphi$ with $\varphi(\operatorname{of} x) = \delta_x$.

The map $\psi$ is a homomorphism. Let $f, g$ be finitely supported, and let $S$ be a finite set that contains the points where $f$ or $g$ is not $0$. Then $\psi(f) = \sum_{x \in S} f(x) \cdot \operatorname{of}(x)$, because the added terms are $0$, and the same holds for $g$ and $f + g$. So $\psi(f + g) = \sum_{x \in S} (f(x) + g(x)) \cdot \operatorname{of}(x) = \psi(f) + \psi(g)$.

The composite $\psi \circ \varphi$ is a homomorphism from the free abelian group to itself. It sends $\operatorname{of} x$ to $\psi(\delta_x) = 1 \cdot \operatorname{of}(x) = \operatorname{of}(x)$. The identity also does this, so $\psi \circ \varphi$ is the identity by the uniqueness part of the universal property.

The composite $\varphi \circ \psi$ is a homomorphism from $X \to_0 \mathbb{Z}$ to itself. For $n \in \mathbb{Z}$ and $x \in X$, it sends $n \delta_x$ to $\varphi(n \cdot \operatorname{of}(x)) = n \delta_x$. Each finitely supported function is a finite sum $f = \sum_{x \in S} f(x) \delta_x$ of such functions, so $\varphi \circ \psi$ fixes each $f$. Thus $\varphi$ and $\psi$ are inverse isomorphisms. $\square$

The theorem gives the free abelian group two descriptions. The universal property is the easy way to define maps out of it. The finitely supported functions are the easy way to compute in it: two elements are equal if and only if they have the same coefficients.

::: mathlib
`FreeAddCommGroup.equivFinsupp` · `Mathlib.Algebra.FreeAbelianGroup.Finsupp`

The additive equivalence `FreeAddCommGroup.equivFinsupp X : FreeAddCommGroup X ≃+ (X →₀ ℤ)`. Its forward map is `FreeAddCommGroup.toFinsupp`, by `FreeAddCommGroup.equivFinsupp_apply`, with `FreeAddCommGroup.toFinsupp_of` for a generator. Its inverse is `Finsupp.toFreeAddCommGroup`, by `FreeAddCommGroup.equivFinsupp_symm_apply`, with `Finsupp.toFreeAddCommGroup_single`: the function with value $n$ at $x$ and $0$ elsewhere goes to $n \cdot \operatorname{of}(x)$. The two composites are `Finsupp.toFreeAddCommGroup_toFinsupp` and `FreeAddCommGroup.toFinsupp_toFreeAddCommGroup`.

<?decl FreeAddCommGroup.equivFinsupp?>
:::

### Examples

**Example (A quotient of $\mathbb{Z}^2$).** Let $K \le \mathbb{Z}^2$ be generated by $(2, 4)$ and $(4, 2)$, and let $G = \mathbb{Z}^2 / K$. Follow the proof of Lemma 3. The first coordinate $\varphi(x, y) = x$ has $\varphi(K) = 2 \mathbb{Z}$, and no homomorphism gives an image $\mathbb{Z}$ or $d \mathbb{Z}$ with $0 < d < 2$: each homomorphism $\psi(x, y) = \alpha x + \beta y$ sends both generators to even numbers. So $d = 2$, $k = (2, 4)$ and $f_1 = (1, 2)$. The kernel of $\varphi$ has the basis $f_2 = (0, 1)$. An element $u (2, 4) + v (4, 2)$ of $K$ lies in $\ker \varphi$ exactly when $u = -2 v$, and then it is $v (0, -6)$. So $K \cap \ker \varphi = 6 \mathbb{Z} f_2$ and $d_2 = 6$. The basis of $K$ is $2 f_1 = (2, 4)$ and $6 f_2 = (0, 6)$; indeed $(4, 2) = 2 (2, 4) - (0, 6)$. So $G \cong \mathbb{Z}/2 \times \mathbb{Z}/6 \cong \mathbb{Z}/2 \times \mathbb{Z}/2 \times \mathbb{Z}/3$, a group of order $12$. This is the absolute value of the determinant $2 \cdot 2 - 4 \cdot 4 = -12$ of the matrix of the generators.

**Example (Commutative groups of order $12$).** A commutative group $G$ of order $12$ is finite, so $n = 0$ in the theorem, and the product of the $p_i^{e_i}$ is $12 = 2^2 \cdot 3$. The family of prime powers is $\{4, 3\}$ or $\{2, 2, 3\}$. So $G \cong \mathbb{Z}/4 \times \mathbb{Z}/3 \cong \mathbb{Z}/12$ or $G \cong \mathbb{Z}/2 \times \mathbb{Z}/2 \times \mathbb{Z}/3 \cong \mathbb{Z}/2 \times \mathbb{Z}/6$. The two groups are not isomorphic: the first has an element of order $4$, and in the second $2 x$ has order dividing $3$ for each $x$, so no element has order $4$.

**Counterexample (Finite generation is needed).** The group $\mathbb{Q}$ is not finitely generated. If $a_1/b, \dots, a_m/b$ with a common denominator $b \ge 1$ generate it, then each element of $\mathbb{Q}$ is a fraction with the denominator $b$, but $1/(2b)$ is not. The group $\mathbb{Q}$ is also not of the form $\mathbb{Z}^n \times F$ with $F$ finite. It has no element of finite order except $0$, so $F = 0$. And $\mathbb{Q}$ is divisible, while $\mathbb{Z}^n$ with $n \ge 1$ is not: $e_1 \ne 2 x$ for each $x \in \mathbb{Z}^n$.

**Example (Two generators).** Let $X = \{a, b\}$. The element $3 \operatorname{of}(a) - 2 \operatorname{of}(b)$ goes to the function with $a \mapsto 3$ and $b \mapsto -2$. So the free abelian group on two generators is $\mathbb{Z}^2$, and the generators go to the standard basis vectors $(1, 0)$ and $(0, 1)$.

**Example (Distinct generators).** For $a \ne b$, the functions $\delta_a$ and $\delta_b$ differ at $a$. So $\operatorname{of}(a) \ne \operatorname{of}(b)$, and more generally $\operatorname{of}(a)$ is not an integer multiple of $\operatorname{of}(b)$. The universal property alone does not show this at once: a proof needs a target group where the images differ, and $X \to_0 \mathbb{Z}$ is such a target.

### The library around it

Section 2 of this chapter lists the forms of the theorem. For a finite group the free part is $0$, and `AddCommGroup.equiv_directSum_zmod_of_finite` gives the form with prime powers only, while `AddCommGroup.equiv_directSum_zmod_of_finite'` gives cyclic factors of order more than $1$. The multiplicative form is `CommGroup.equiv_free_prod_prod_multiplicative_zmod`. A finitely generated torsion group is finite, by `AddCommGroup.finite_of_fg_isAddTorsion`.

The proof in Mathlib goes through modules. A commutative group is a $\mathbb{Z}$-module, and `AddGroup.FG` makes it a finitely generated module. The theorem `Module.equiv_free_prod_directSum` is the structure theorem over a principal ideal domain. Lemma 2 and Lemma 3 are its main steps: `Submodule.basisOfPid` gives a basis of a submodule of a free module of finite rank, and `Submodule.smithNormalForm` gives the stacked bases. The isomorphism of the Chinese remainder theorem is `ZMod.chineseRemainder`.

For the free abelian group, the forward map of `FreeAddCommGroup.equivFinsupp` is `FreeAddCommGroup.toFinsupp` and the inverse is `Finsupp.toFreeAddCommGroup`. Section 2 of this chapter gives the coefficient `FreeAddCommGroup.coeff` and the support `FreeAddCommGroup.support` that the isomorphism defines.

### Exercises

1. (A) Show that $\mathbb{Z}^2 / \langle (1, 1) \rangle \cong \mathbb{Z}$, with the basis $f_1 = (1, 1)$, $f_2 = (0, 1)$.
2. (A) List the commutative groups of order $36$ up to isomorphism.
3. (B) Compute the structure of $\mathbb{Z}^3 / K$, where $K$ is generated by $(2, 0, 0)$, $(0, 4, 0)$ and $(2, 2, 2)$.
4. (B) Show that a finitely generated commutative group with no element of finite order except $0$ is isomorphic to $\mathbb{Z}^n$ for some $n$.
5. (B) Let $G \cong \mathbb{Z}^n \times F$ with $F$ finite. Show that $F$ is the subgroup of elements of finite order, and that $n$ is determined by $G$, with Lemma 1 applied to $G / F$.
6. (C) Let $F = \mathbb{Z}/p_1^{e_1} \times \dots \times \mathbb{Z}/p_s^{e_s}$. For a prime $p$ and $k \ge 0$, count the elements $x$ with $p^k x = 0$. Deduce that $F$ determines the family of the $p_i^{e_i}$ up to order.
7. (B) Let $X$ be a finite set with $n$ elements. Use `FreeAddCommGroup.equivFinsupp` to show that the free abelian group on $X$ is isomorphic to $\mathbb{Z}^n$, and compute the coefficients of $\operatorname{of}(x) - 3 \operatorname{of}(y)$ for $x \ne y$. Deduce with Lemma 1 that the free abelian groups on two finite sets are isomorphic only if the sets have the same number of elements.

### Notes and history

Textbooks call the theorem the fundamental theorem of finitely generated abelian groups. The factors $\mathbb{Z}/p_i^{e_i}$ are the elementary divisors of $G$. A second normal form uses the invariant factors: one can choose the $d_i$ of Lemma 3 with $d_1 \mid d_2 \mid \dots \mid d_r$, by the theorem on the Smith normal form, named after Smith.

### Reference

<?reference?>

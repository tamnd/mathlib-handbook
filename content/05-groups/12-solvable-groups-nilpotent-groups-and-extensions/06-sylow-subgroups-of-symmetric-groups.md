---
title: Sylow subgroups of symmetric groups
kind: theory
modules:
  - Mathlib.GroupTheory.RegularWreathProduct
explains:
  E3: [Sylow.mulEquivIteratedWreathProduct]
  E1: auto
families: []
requires: [V05.C04, V05.C06, V05.C07, V05.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Sylow subgroups of symmetric groups

### Overview

The Sylow theorems of Chapter 8 say that a finite group has Sylow $p$-subgroups and that they are conjugate. They do not say what a Sylow subgroup looks like. For the symmetric group on $p^n$ points there is a complete answer: a Sylow $p$-subgroup is the $n$-fold iterated wreath product of a cyclic group of order $p$. This section proves this theorem.

The idea is to build a $p$-group that acts faithfully on a set of $p^n$ points, and to count. The regular wreath product $D \wr Q$ of Section 3 of this chapter acts on $\Lambda \times Q$ when $D$ acts on $\Lambda$. Iterate the construction $n$ times with a group $C$ of order $p$. The result $W_n$ acts faithfully on $C^n$, a set of $p^n$ points, so it is a subgroup of the symmetric group. Its order is $p^{1 + p + \dots + p^{n-1}}$. The power of $p$ in $(p^n)!$ has the same exponent, so $W_n$ is a Sylow $p$-subgroup, and each other Sylow $p$-subgroup is conjugate to it.

In this section $p$ is a prime, $C$ is a group of order $p$, and for a finite set $X$, $\operatorname{Sym}(X)$ is the group of permutations of $X$. The order of a finite group $G$ is $|G|$.

### Definitions

**Definition (Regular wreath product).** For groups $D$ and $Q$, the regular wreath product $D \wr Q$ is the set of pairs $(f, q)$ with $f : Q \to D$ and $q \in Q$, with the product
$$(f_1, q_1)(f_2, q_2) = (x \mapsto f_1(x)\, f_2(q_1^{-1} x),\ q_1 q_2).$$

This is the semidirect product of $D^Q$ by $Q$, where $Q$ acts on the functions by translation of the argument. The identity is $(1, 1)$, and the inverse of $(f, q)$ is $(x \mapsto f(q x)^{-1}, q^{-1})$. Section 3 of this chapter describes the library: the type `RegularWreathProduct D Q`, written `D ≀ᵣ Q`, with the projection `RegularWreathProduct.rightHom` to $Q$.

**Definition (Action on $\Lambda \times Q$).** Let $D$ act on a set $\Lambda$. Then $D \wr Q$ acts on $\Lambda \times Q$ by
$$(f, q) \cdot (\lambda, x) = (f(q x) \cdot \lambda,\ q x).$$

The set $\Lambda \times Q$ is $|Q|$ copies of $\Lambda$, one for each $x \in Q$. The element $(f, q)$ moves the copies by left multiplication with $q$, and it acts on the copy with the new label $y = q x$ by $f(y)$. To check the action rule, compute both sides on $(\lambda, x)$. The product $(f_1, q_1)(f_2, q_2)$ sends $(\lambda, x)$ to $(f_1(q_1 q_2 x) f_2(q_2 x) \cdot \lambda,\ q_1 q_2 x)$, and so does $(f_1, q_1)$ applied after $(f_2, q_2)$. The library form is `RegularWreathProduct.smul_def`, and the homomorphism to the permutations is `RegularWreathProduct.toPerm`.

**Definition (Iterated wreath product).** The iterated wreath products of a group $C$ are the groups $W_0 = 1$ and $W_{n+1} = W_n \wr C$. The group $W_n$ acts on $C^n$: $W_0$ acts trivially on the one point of $C^0$, and $W_{n+1}$ acts on $C^n \times C = C^{n+1}$ by the action above.

For $n = 1$, $W_1 = 1 \wr C$ is $C$ acting on itself by left multiplication. For $n = 2$, $W_2 = C \wr C$ acts on $C \times C$, a square of $p \times p$ points: it permutes the $p$ columns by $C$, and it acts in each column by its own element of $C$. The library type is `IteratedWreathProduct C n`, with `IteratedWreathProduct_zero` and `IteratedWreathProduct_succ` as the recursion.

### Theorems and proofs

The proof of the theorem has three lemmas: the action is faithful, the order of $W_n$, and the power of $p$ in $(p^n)!$.

**Lemma 1 (Faithful action).** If $D$ acts faithfully on a nonempty set $\Lambda$, then $D \wr Q$ acts faithfully on $\Lambda \times Q$. So $W_n$ acts faithfully on $C^n$ for each $n$.

*Proof.* Let $(f, q)$ act as the identity. Pick $\lambda \in \Lambda$. The second coordinate of $(f, q) \cdot (\lambda, 1)$ is $q$, and it must be $1$, so $q = 1$. Then $(f, 1) \cdot (\mu, x) = (f(x) \cdot \mu, x)$ for all $\mu$ and $x$. So $f(x)$ acts as the identity on $\Lambda$, and $f(x) = 1$ because the action of $D$ is faithful. So $(f, q) = (1, 1)$. For the second claim, use induction on $n$. The group $W_0$ is trivial, so its action on the one point is faithful. If $W_n$ acts faithfully on $C^n$, which is not empty, then $W_{n+1} = W_n \wr C$ acts faithfully on $C^n \times C$ by the first claim. $\square$

**Lemma 2 (Order of the iterated wreath product).** $|D \wr Q| = |D|^{|Q|} \, |Q|$ for finite $D$ and $Q$. So $|W_n| = p^{1 + p + \dots + p^{n-1}}$.

*Proof.* The set $D \wr Q$ is the set of pairs $(f, q)$, and there are $|D|^{|Q|}$ functions $f : Q \to D$. For $W_n$, use induction on $n$. For $n = 0$ the order is $1 = p^0$. If $|W_n| = p^{s_n}$ with $s_n = 1 + p + \dots + p^{n-1}$, then $|W_{n+1}| = |W_n|^p \cdot p = p^{p s_n + 1}$, and $p s_n + 1 = 1 + p + \dots + p^n = s_{n+1}$. $\square$

**Lemma 3 (The power of $p$ in $(p^n)!$).** The largest power of $p$ that divides $(p^n)!$ is $p^{1 + p + \dots + p^{n-1}}$.

*Proof.* The exponent of $p$ in $(p^n)! = 1 \cdot 2 \cdots p^n$ is the sum over $m = 1, \dots, p^n$ of the exponent $v(m)$ of $p$ in $m$. Write $v(m) = \sum_{k \ge 1} [p^k \mid m]$, where the bracket is $1$ if $p^k$ divides $m$ and $0$ otherwise. Exchange the two sums. For $1 \le k \le n$, exactly $p^{n-k}$ of the numbers $1, \dots, p^n$ are multiples of $p^k$, and for $k > n$ none is. So the exponent is $\sum_{k=1}^{n} p^{n-k} = 1 + p + \dots + p^{n-1}$. $\square$

**Theorem (Sylow subgroups of symmetric groups).** Let $X$ be a finite set with $p^n$ elements, and let $C$ be a group of order $p$. Then each Sylow $p$-subgroup of $\operatorname{Sym}(X)$ is isomorphic to the iterated wreath product $W_n$ of $C$.

*Proof.* The set $C^n$ has $p^n$ elements, so there is a bijection $e : X \to C^n$. The action of $W_n$ on $C^n$ gives a homomorphism $W_n \to \operatorname{Sym}(C^n)$, and conjugation by $e$ turns it into a homomorphism $\rho : W_n \to \operatorname{Sym}(X)$. By Lemma 1, $\rho$ is injective, so its image $P'$ is a subgroup of $\operatorname{Sym}(X)$ isomorphic to $W_n$. By Lemma 2, $|P'| = p^{s}$ with $s = 1 + p + \dots + p^{n-1}$. The order of $\operatorname{Sym}(X)$ is $(p^n)!$, and by Lemma 3, $p^s$ is the largest power of $p$ that divides it. So $P'$ is a Sylow $p$-subgroup, by the corollary on the two definitions of Sylow subgroups in Chapter 8, Section 1. Let $P$ be any Sylow $p$-subgroup. By the second Sylow theorem in Chapter 8, Section 2, the Sylow $p$-subgroups are conjugate, so $P = \sigma P' \sigma^{-1}$ for some $\sigma \in \operatorname{Sym}(X)$, and conjugation by $\sigma$ is an isomorphism $P' \to P$. So $P \cong P' \cong W_n$. $\square$

::: mathlib
`Sylow.mulEquivIteratedWreathProduct` · `Mathlib.GroupTheory.RegularWreathProduct`

The definition `Sylow.mulEquivIteratedWreathProduct p n α hα G hG P` gives the isomorphism `P ≃* IteratedWreathProduct G n` for a Sylow subgroup `P : Sylow p (Equiv.Perm α)`, from the hypotheses `Nat.card α = p ^ n` and `Nat.card G = p`. It is a definition, not a theorem: it builds the isomorphism with the injective homomorphism `iteratedWreathToPermHom G n` into `Equiv.Perm (Fin n → G)` and with `Sylow.equiv` between two Sylow subgroups. The count of Lemma 3 is `Nat.Prime.multiplicity_factorial_pow`.

<?decl Sylow.mulEquivIteratedWreathProduct?>
:::

The hypothesis that $|X|$ is a power of $p$ is needed for the statement. For other sizes, a Sylow $p$-subgroup of $\operatorname{Sym}(X)$ is a product of iterated wreath products, one for each digit of $|X|$ in base $p$, and Exercise 5 treats one case.

### Examples

**Example ($n = 1$).** For $|X| = p$, the theorem gives $W_1 = 1 \wr C$, which is $C$ acting on itself by left multiplication. So a Sylow $p$-subgroup of $\operatorname{Sym}(X)$ is cyclic of order $p$. This agrees with a direct count: $p!$ is divisible by $p$ and not by $p^2$, and a group of order $p$ is cyclic. A generator is a $p$-cycle.

**Example ($S_4$ and $p = 2$).** Let $C = \{0, 1\}$ be the group of order $2$, written additively, and label the points of $C \times C$ as $1 = (0, 0)$, $2 = (1, 0)$, $3 = (0, 1)$ and $4 = (1, 1)$, where the second coordinate is the column. The element $(f, 0)$ with $f(0) = 1$ and $f(1) = 0$ acts as the transposition $(1\,2)$ in the first column. In the same way $(3\,4)$ is in $W_2$. The element $(f, 1)$ with $f$ constant equal to $0$ exchanges the two columns, and it acts as $(1\,3)(2\,4)$. These three permutations generate the image of $W_2$, a group of order $2^2 \cdot 2 = 8$. The order of $S_4$ is $24 = 8 \cdot 3$, so this is a Sylow $2$-subgroup. It contains the $4$-cycle $(1\,4\,2\,3)$, the product of $(1\,2)$ followed by $(1\,3)(2\,4)$. It is the dihedral group of order $8$, the group of symmetries of a square with the vertices $1, 4, 2, 3$ in this order.

**Example ($S_9$ and $p = 3$).** The order of $S_9$ is $9! = 362880 = 2^7 \cdot 3^4 \cdot 5 \cdot 7$. Lemma 3 gives the exponent $1 + 3 = 4$ of $3$, as the factorization shows. The group $W_2 = C \wr C$ with $|C| = 3$ has order $3^3 \cdot 3 = 81 = 3^4$. So a Sylow $3$-subgroup of $S_9$ has order $81$, and it is $C \wr C$, acting on a $3 \times 3$ square of points.

**Counterexample (A number of points that is not a power of $p$).** Let $|X| = 6$ and $p = 2$. The order of $S_6$ is $720 = 2^4 \cdot 45$, so a Sylow $2$-subgroup has order $16$. The groups $W_n$ for $|C| = 2$ have the orders $1, 2, 8, 128, \dots$, and none of them is $16$. So no $W_n$ is a Sylow $2$-subgroup of $S_6$, and the hypothesis $|X| = p^n$ cannot be removed.

### The library around it

- `RegularWreathProduct.toPermInj`: the first claim of Lemma 1, for a faithful action of `D` on a nonempty `Λ`.
- `iteratedWreathToPermHom` and `iteratedWreathToPermHomInj`: the homomorphism from `IteratedWreathProduct G n` to `Equiv.Perm (Fin n → G)` and its injectivity, the second claim of Lemma 1.
- `RegularWreathProduct.card` and `IteratedWreathProduct.card`: Lemma 2, with the exponent written as the sum of the $|G|^i$ for $i < n$.
- `Nat.Prime.multiplicity_factorial_pow`: Lemma 3, as the multiplicity of $p$ in `(p ^ n).factorial`.
- `Nat.card_perm`: the order of `Equiv.Perm α` is the factorial of `Nat.card α`.
- `Sylow.ofCard`: a subgroup with the order of the full power of $p$ is a Sylow subgroup.
- `Sylow.equiv`: an isomorphism between two Sylow subgroups, from the conjugacy.

Section 3 of this chapter describes the rest of the library of regular wreath products: the projections, the inclusion `RegularWreathProduct.inl` of the acting group, and the order.

### Exercises

1. (A) Use Lemma 3 to compute the order of a Sylow $2$-subgroup of $S_8$, and check that it is the order of $W_3$ for $|C| = 2$.
2. (A) Show that $W_2$ is not commutative for each prime $p$. Find two elements of $C \wr C$ that do not commute.
3. (B) Show that the elements $(f, 1)$ of $D \wr Q$ form a normal subgroup isomorphic to $D^Q$, with quotient isomorphic to $Q$.
4. (B) Show that the center of $W_n$ is not trivial for $n \ge 1$, from Lemma 2 and the fact that a nontrivial finite $p$-group has a nontrivial center.
5. (B) Show that a Sylow $2$-subgroup of $S_6$ is isomorphic to $W_2 \times W_1$ for $|C| = 2$. Hint: split the six points into a set of four points and a set of two points.
6. (C) Let $m = a_0 + a_1 p + \dots + a_k p^k$ with digits $0 \le a_i < p$. Show that a Sylow $p$-subgroup of $S_m$ is isomorphic to the product of $a_i$ copies of $W_i$ over all $i$.

### Notes and history

Some textbooks name the theorem of this section after Kaloujnine. The wreath product is the standard tool to build groups of permutations that preserve a partition of a set into blocks of equal size, and $W_n$ is the group of symmetries of a rooted tree in which each vertex above the leaves has $p$ children.

### Reference

<?reference?>

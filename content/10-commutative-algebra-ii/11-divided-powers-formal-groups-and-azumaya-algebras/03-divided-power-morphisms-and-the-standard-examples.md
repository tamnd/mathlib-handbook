---
title: Divided power morphisms and the standard examples
kind: theory
modules:
  - Mathlib.RingTheory.DividedPowers.DPMorphism
  - Mathlib.RingTheory.DividedPowers.RatAlgebra
  - Mathlib.RingTheory.DividedPowerAlgebra.Init
explains:
  E3: [DividedPowers.IsDPMorphism]
  E2: [DividedPowers.DPMorphism, DividedPowers.ideal_from_ringHom, DividedPowers.DPMorphism.fromGens, DividedPowers.dpow_eq_from_gens, DividedPowers.RatAlgebra.dividedPowers, DividedPowers.OfInvertibleFactorial.dpow, DividedPowers.OfInvertibleFactorial.dividedPowers, DividedPowers.CharP.dividedPowers, DividedPowerAlgebra.Rel, DividedPowerAlgebra.map]
  E1: auto
lower:
  DividedPowers.DPMorphism: "the bundled form of DividedPowers.IsDPMorphism, a ring map together with the proof that it is a divided power morphism"
  DividedPowers.ideal_from_ringHom: "a technical step of the proof of DividedPowers.DPMorphism.fromGens: the ideal on which a ring map commutes with the divided powers"
  DividedPowers.DPMorphism.fromGens: "the bundled form of DividedPowers.IsDPMorphism.on_span: it is enough to check a divided power morphism on generators"
  DividedPowers.dpow_eq_from_gens: "the case of DividedPowers.DPMorphism.fromGens for the identity map: two structures that agree on generators are equal"
  DividedPowers.RatAlgebra.dividedPowers: "the standard example of DividedPowers over a rational algebra; its uniqueness is DividedPowers.RatAlgebra.dividedPowers_unique of Section 1"
  DividedPowers.OfInvertibleFactorial.dpow: "the family of functions x to x^n/n! that DividedPowers.OfInvertibleFactorial.dividedPowers turns into a structure"
  DividedPowers.OfInvertibleFactorial.dividedPowers: "the nilpotent form of DividedPowers.RatAlgebra.dividedPowers, for an ideal with a vanishing power and enough invertible factorials"
  DividedPowers.CharP.dividedPowers: "the case of DividedPowers.OfInvertibleFactorial.dividedPowers for a ring of prime characteristic p and an ideal with vanishing p-th power"
  DividedPowerAlgebra.Rel: "the relations that define the quotient DividedPowerAlgebra; a step of the construction, not a result"
  DividedPowerAlgebra.map: "the functoriality of DividedPowerAlgebra in the module, a consequence of the construction by relations"
families: []
requires: [V09, V08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Divided power morphisms and the standard examples

### Overview

Section 1 of this chapter surveys the library of divided powers. This section proves the results about the maps between divided power ideals, and it proves that the standard formula $x^n/n!$ gives a divided power structure in the cases where it makes sense.

A divided power morphism is a ring map that commutes with the divided powers. It is the notion of a map in the category of divided power rings, which is the base of crystalline cohomology. The main fact about it is a test on generators: if a ring map commutes with the divided powers on a set of generators of the ideal, then it commutes with them on the whole ideal. The proof shows that the set where the map commutes with the divided powers is an ideal. The same test, applied to the identity map, says that a divided power structure is determined by its values on generators.

The examples come next. Over a $\mathbb{Q}$-algebra the formula $x^{[n]} = x^n/n!$ works on every ideal. Without $\mathbb{Q}$, it works on an ideal $I$ with $I^n = 0$ when $(n-1)!$ is a unit. In characteristic $p$ this applies to each ideal with $I^p = 0$. The last part treats the relations that define the divided power algebra $\Gamma_R(M)$ of a module, and the map $\Gamma_R(M) \to \Gamma_R(N)$ that a linear map $M \to N$ gives.

Throughout, $A$ and $B$ are commutative rings, $I \subseteq A$ and $J \subseteq B$ are ideals with divided power structures $\gamma$ and $\delta$, and $x^{[n]}$ is $\gamma_n(x)$ when the structure is clear.

### Definitions

**Definition (Divided power morphism).** Let $(I, \gamma)$ and $(J, \delta)$ be divided power ideals of $A$ and $B$. A ring map $f : A \to B$ is a divided power morphism from $(I, \gamma)$ to $(J, \delta)$ if $f(I) \subseteq J$ and
$$f(\gamma_n(x)) = \delta_n(f(x)) \quad \text{for all } x \in I \text{ and all } n \ge 0.$$

A divided power structure is extra data on an ideal. A ring map between two such ideals must respect this data, as a group homomorphism respects the group law. The first condition makes the right side defined, since $\delta_n$ is only meaningful on $J$. The first properties follow at once from the definition. The identity of $A$ is a divided power morphism from $(I, \gamma)$ to itself. If $f$ is a divided power morphism from $(I, \gamma)$ to $(J, \delta)$ and $g$ is one from $(J, \delta)$ to $(K, \varepsilon)$, then $g \circ f$ maps $I$ into $K$ and $g(f(\gamma_n(x))) = g(\delta_n(f(x))) = \varepsilon_n(g(f(x)))$, so $g \circ f$ is a divided power morphism. A divided power morphism maps $\gamma_n(x)$ into $J$ for $n \ge 1$, since $\delta_n(f(x)) \in J$.

::: mathlib
`DividedPowers.IsDPMorphism` · `Mathlib.RingTheory.DividedPowers.DPMorphism`

`hI.IsDPMorphism hJ f` is a proposition about a ring map `f : A →+* B` and two structures `hI : DividedPowers I` and `hJ : DividedPowers J`. Its fields are `DividedPowers.IsDPMorphism.ideal_comp`, the inclusion `Ideal.map f I ≤ J`, and `DividedPowers.IsDPMorphism.dpow_comp`, the equation for $a \in I$. Composition is `DividedPowers.IsDPMorphism.comp`. The rings are commutative semirings, as in the rest of the library.

<?decl DividedPowers.IsDPMorphism?>
:::

**Definition (Bundled morphism).** A bundled divided power morphism is a ring map $f : A \to B$ together with the two conditions of the previous definition. It is the form that suits a category of divided power rings: it has an identity `DividedPowers.DPMorphism.id` and a composition `DividedPowers.DPMorphism.comp`.

**Definition (Ideal of compatibility).** Let $f : A \to B$ be a ring map with $f(I) \subseteq J$. The ideal of compatibility of $f$ is
$$K_f = \{x \in I : f(\gamma_n(x)) = \delta_n(f(x)) \text{ for all } n \ge 0\}.$$
It measures how far $f$ is from a divided power morphism: $f$ is one if and only if $K_f = I$. Lemma 1 below shows that $K_f$ is an ideal of $A$.

**Definition (The function $x^n/n!$).** Let $I$ be an ideal of $A$. For $n \ge 0$ and $x \in A$, put $e_n(x) = u_n x^n$ for $x \in I$ and $e_n(x) = 0$ for $x \notin I$, where $u_n$ is the inverse of $n!$ in $A$ if $n!$ is a unit, and $u_n = 0$ otherwise. When $n!$ is a unit, $e_n(x)$ is the element $x^n/n!$. The function is the candidate for a divided power structure in each of the examples of this section.

**Definition (Relations of the divided power algebra).** Let $R$ be a commutative ring and $M$ an $R$-module. In the polynomial ring $R[X_{n,m} : n \in \mathbb{N}, m \in M]$, the relations of the divided power algebra are
$$X_{0,m} = 1, \quad X_{n,rm} = r^nX_{n,m}, \quad X_{p,m}X_{q,m} = \binom{p+q}{p}X_{p+q,m}, \quad X_{n,m+m'} = \sum_{i+j=n} X_{i,m}X_{j,m'}.$$
The divided power algebra $\Gamma_R(M)$ is the quotient by the ideal that these relations generate, and $\mathrm{dp}_n(m)$ is the class of $X_{n,m}$. The relations are the divided power axioms written for the variables. They make $\mathrm{dp}_n(m)$ behave like $m^n/n!$.

### Theorems and proofs

**Lemma.** Let $f : A \to B$ be a ring map with $f(I) \subseteq J$. Then the set $K_f$ is an ideal of $A$.

*Proof.* The set contains $0$: $\gamma_0(0) = 1 = \delta_0(0)$ and $\gamma_n(0) = 0 = \delta_n(0)$ for $n \ge 1$, by the axiom $\gamma_n(ax) = a^n\gamma_n(x)$ with $a = 0$. Let $x, y \in K_f$. By the sum axiom and $f(I) \subseteq J$,
$$f(\gamma_n(x+y)) = \sum_{i+j=n} f(\gamma_i(x))f(\gamma_j(y)) = \sum_{i+j=n} \delta_i(f(x))\delta_j(f(y)) = \delta_n(f(x) + f(y)),$$
so $x + y \in K_f$. Let $a \in A$ and $x \in K_f$. Then $f(\gamma_n(ax)) = f(a^n\gamma_n(x)) = f(a)^n\delta_n(f(x)) = \delta_n(f(a)f(x))$, so $ax \in K_f$. $\square$

**Proposition (Test on generators).** Let $S$ be a set of generators of $I$, and let $f : A \to B$ be a ring map with $f(I) \subseteq J$ and $f(\gamma_n(s)) = \delta_n(f(s))$ for all $s \in S$ and $n \ge 0$. Then $f$ is a divided power morphism.

*Proof.* The hypothesis says $S \subseteq K_f$. By the lemma, $K_f$ is an ideal, so it contains the ideal generated by $S$, which is $I$. So $K_f = I$. $\square$

**Corollary (Uniqueness from generators).** Let $\gamma$ and $\gamma'$ be two divided power structures on $I$, and let $S$ generate $I$. If $\gamma_n(s) = \gamma'_n(s)$ for all $s \in S$ and $n$, then $\gamma = \gamma'$.

*Proof.* Apply the proposition to the identity of $A$, from $(I, \gamma)$ to $(I, \gamma')$. It gives $\gamma_n(x) = \gamma'_n(x)$ for $x \in I$. Outside $I$ both functions are $0$ by convention. $\square$

**Proposition (Rational algebras).** Let $A$ be a $\mathbb{Q}$-algebra and $I$ an ideal of $A$. Then the functions $e_n$, with $e_n(x) = x^n/n!$ on $I$, form a divided power structure on $I$.

*Proof.* Each $n!$ is a unit, so $e_n(x) = x^n/n!$ for $x \in I$. Then $e_0(x) = 1$, $e_1(x) = x$, and $e_n(x) \in I$ for $n \ge 1$ since $x^n \in I$. The axiom for scalars is $(ax)^n/n! = a^n x^n/n!$. For products, $e_p(x)e_q(x) = x^{p+q}/(p!\,q!) = \binom{p+q}{p}x^{p+q}/(p+q)!$. For sums, the binomial theorem gives $(x+y)^n/n! = \sum_{i+j=n} \frac{n!}{i!\,j!}\,x^iy^j/n! = \sum_{i+j=n} e_i(x)e_j(y)$. For composition with $q \ge 1$, $e_p(e_q(x)) = x^{pq}/(p!\,(q!)^p) = \frac{(pq)!}{p!\,(q!)^p}\,e_{pq}(x)$, and the coefficient is the integer of the axiom. $\square$

**Proposition (Nilpotent ideals).** Let $n \ge 1$, let $I$ be an ideal of $A$ with $I^n = 0$, and assume that $(n-1)!$ is a unit of $A$. Then the functions $e_k$ form a divided power structure on $I$.

*Proof.* For $k \le n - 1$, the integer $k!$ divides $(n-1)!$, so $k!$ is a unit and $e_k(x) = x^k/k!$. For $k \ge n$ and $x \in I$, $x^k \in I^n = 0$, so $e_k(x) = 0$. Each axiom is an equation between sums of terms $c\,x^iy^j$ with $x, y \in I$. If the total degree $i + j$ is at least $n$, every term lies in $I^n = 0$, and both sides vanish. For example, in the sum axiom with $m \ge n$, $e_m(x + y) = 0$ and each $e_i(x)e_j(y)$ with $i + j = m$ is a multiple of $x^iy^j \in I^m = 0$. If the total degree is at most $n - 1$, all the factorials that occur are units, and the computation of the previous proof applies word for word. In the composition axiom, $e_p(e_q(x))$ has degree $pq$ in $x$, and the same split applies. $\square$

**Corollary (Prime characteristic).** Let $A$ have prime characteristic $p$ and let $I$ be an ideal with $I^p = 0$. Then the functions $e_k$ form a divided power structure on $I$, with $e_k = 0$ on $I$ for $k \ge p$.

*Proof.* The integers $1, \dots, p - 1$ are units modulo $p$, so their images in $A$ are units, and $(p-1)!$ is a unit of $A$. Apply the proposition with $n = p$. $\square$

**Proposition (Functoriality of $\Gamma$).** Let $f : M \to N$ be a linear map of $R$-modules. There is a unique $R$-algebra map $\Gamma(f) : \Gamma_R(M) \to \Gamma_R(N)$ with $\Gamma(f)(\mathrm{dp}_n(m)) = \mathrm{dp}_n(f(m))$. Also $\Gamma(\mathrm{id}) = \mathrm{id}$ and $\Gamma(g \circ f) = \Gamma(g) \circ \Gamma(f)$.

*Proof.* Let $\varphi : R[X_{n,m}] \to \Gamma_R(N)$ be the algebra map with $\varphi(X_{n,m}) = \mathrm{dp}_n(f(m))$. It sends each relation to a true equation in $\Gamma_R(N)$: $\mathrm{dp}_0(f(m)) = 1$, $\mathrm{dp}_n(f(rm)) = \mathrm{dp}_n(rf(m)) = r^n\mathrm{dp}_n(f(m))$, the product relation holds for $f(m)$, and $\mathrm{dp}_n(f(m + m')) = \mathrm{dp}_n(f(m) + f(m'))$ expands by the sum relation. So $\varphi$ vanishes on the ideal of relations and factors through $\Gamma_R(M)$. The elements $\mathrm{dp}_n(m)$ generate $\Gamma_R(M)$, so the map is unique. The two laws hold on these generators, so they hold everywhere. $\square$

### Examples

**Example (Maps of rational algebras).** Let $A$ and $B$ be $\mathbb{Q}$-algebras with ideals $I$ and $J$, both with the structure $x \mapsto x^n/n!$ of the proposition on rational algebras. Let $f : A \to B$ be a ring map with $f(I) \subseteq J$. A ring map sends the inverse of $n!$ to the inverse of $n!$, so $f(x^n/n!) = f(x)^n/n!$ for $x \in I$. So $f$ is a divided power morphism. By the uniqueness theorem of Section 1, these structures are the only ones, so over $\mathbb{Q}$ the condition on the divided powers is automatic.

**Example (Reduction modulo $p$).** Let $A = \mathbb{Z}_p$ with $I = p\mathbb{Z}_p$ and the structure $\gamma_n(x) = x^n/n!$ of Section 1. Let $B = \mathbb{F}_p$ with $J = 0$ and its only structure: $\delta_0(0) = 1$ and $\delta_n(0) = 0$ for $n \ge 1$. The reduction map $f : \mathbb{Z}_p \to \mathbb{F}_p$ sends $I$ to $0$. For $n \ge 1$ and $x \in I$, $\gamma_n(x) \in I$, so $f(\gamma_n(x)) = 0 = \delta_n(f(x))$. For $n = 0$, $f(\gamma_0(x)) = f(1) = 1 = \delta_0(0)$. So $f$ is a divided power morphism. For $p = 2$ and $x = 2$: $\gamma_2(2) = 2$, $\gamma_3(2) = 8/6 = 4/3$, and both reduce to $0$ in $\mathbb{F}_2$.

**Example (A computation in $\mathbb{Z}/27$).** Let $A = \mathbb{Z}/27$ and $I = (3)$. Then $I^3 = 0$ and $2! = 2$ is a unit, with inverse $14$. The proposition on nilpotent ideals with $n = 3$ gives a structure. For $x = 3a$: $e_2(x) = 14 \cdot 9a^2 = 126a^2 = 18a^2$, and $e_k(x) = 0$ for $k \ge 3$. Check the product axiom $e_1(x)e_1(x) = 2e_2(x)$: the left side is $9a^2$ and the right side is $36a^2 = 9a^2$. Check the composition axiom for $p = q = 2$: $e_2(e_2(x)) = 14 \cdot 324a^4 = 0$, since $27$ divides $324$, and the right side is $3e_4(x) = 0$.

**Example (The divided power algebra of $\mathbb{Z}$).** Let $t$ be a variable and give the ideal $(t)$ of $\mathbb{Q}[t]$ the structure $x \mapsto x^n/n!$. The universal property of Section 1 applied to $g : \mathbb{Z} \to \mathbb{Q}[t]$, $g(m) = mt$, gives a ring map $\Gamma_{\mathbb{Z}}(\mathbb{Z}) \to \mathbb{Q}[t]$ with $\mathrm{dp}_n(m) \mapsto m^nt^n/n!$. The relation $\mathrm{dp}_n(m) = m^n\mathrm{dp}_n(1)$ shows that the elements $\mathrm{dp}_n(1)$ span $\Gamma_{\mathbb{Z}}(\mathbb{Z})$ over $\mathbb{Z}$. So the image is the $\mathbb{Z}$-span of the elements $t^n/n!$. The product relation becomes $\frac{t^p}{p!}\cdot\frac{t^q}{q!} = \binom{p+q}{p}\frac{t^{p+q}}{(p+q)!}$.

### The library around it

The module `Mathlib.RingTheory.DividedPowers.DPMorphism` holds the morphisms, and `Mathlib.RingTheory.DividedPowers.RatAlgebra` holds the examples.

- `DividedPowers.DPMorphism`: the structure of a ring map with the fields `DividedPowers.DPMorphism.ideal_comp` and `DividedPowers.DPMorphism.dpow_comp`; `DividedPowers.DPMorphism.isDPMorphism` returns the unbundled form, and `DividedPowers.DPMorphism.mk'` builds the bundled form from it.
- `DividedPowers.ideal_from_ringHom`: for `f : A →+* B` with `Ideal.map f I ≤ J`, the ideal of compatibility $K_f$ of the lemma.
- `DividedPowers.DPMorphism.fromGens`: the bundled morphism of the test on generators, from `I = Ideal.span S`, the inclusion of ideals and the equations on `S`; its unbundled form is `DividedPowers.IsDPMorphism.on_span`.
- `DividedPowers.dpow_eq_from_gens`: two structures `hI` and `hI'` on `I = Ideal.span S` that agree on `S` are equal, the corollary on uniqueness.
- `DividedPowers.RatAlgebra.dividedPowers`: the structure $x^n/n!$ on any ideal of a ring with `Algebra ℚ R`; its values are `DividedPowers.RatAlgebra.dpow_apply`.
- `DividedPowers.OfInvertibleFactorial.dpow`: the function $e_n$, equal to `Ring.inverse` of $n!$ times $x^n$ on `I` and to $0$ outside, `DividedPowers.OfInvertibleFactorial.dpow_eq_of_mem`.
- `DividedPowers.OfInvertibleFactorial.dividedPowers`: the structure of the proposition on nilpotent ideals, from `IsUnit` of $(n-1)!$ and `I ^ n = 0`.
- `DividedPowers.CharP.dividedPowers`: the structure of the corollary, from `CharP A p`, a prime `p` and `I ^ p = 0`.
- `DividedPowerAlgebra.Rel`: the inductive relation with the constructors `DividedPowerAlgebra.Rel.zero`, `DividedPowerAlgebra.Rel.smul`, `DividedPowerAlgebra.Rel.mul` and `DividedPowerAlgebra.Rel.add`, and a technical constructor `DividedPowerAlgebra.Rel.rfl_zero`.
- `DividedPowerAlgebra.map`: the algebra map of the functoriality proposition, with the laws `DividedPowerAlgebra.map_id` and `DividedPowerAlgebra.map_comp`. Mathlib allows a change of base ring: the target is the algebra of an `S`-module `N`.

### Exercises

1. (A) Show that the identity of $A$ is a divided power morphism from $(I, \gamma)$ to itself, and that a composition of divided power morphisms is a divided power morphism.
2. (A) In $\mathbb{Z}/27$ with $I = (3)$ and the structure of the example, compute $e_2(6)$ and check the sum axiom $e_2(3 + 3) = e_2(3) + 3 \cdot 3 + e_2(3)$.
3. (B) Let $A$ be a $\mathbb{Q}$-algebra, $(J, \delta)$ a divided power ideal of a ring $B$, and $f : A \to B$ a ring map with $f(I) \subseteq J$. Show that $B$ is a $\mathbb{Q}$-algebra and that $f$ is a divided power morphism for the structure $x^n/n!$ on $I$.
4. (B) Let $p$ be a prime and $A = \mathbb{F}_p[x]/(x^p)$. Give the structure of the corollary on the ideal $(x)$, and compute $x^{[k]}$ for all $k \ge 0$.
5. (B) Let $f : A \to B$ be a ring map with $f(I) \subseteq J$. Show that $K_f$ contains $\gamma_n(x)$ for each $x \in K_f$ and $n \ge 1$. Hint: use the composition axiom.
6. (C) Show that the $\mathbb{Z}$-span of the elements $t^n/n!$ for $n \ge 0$ is a subring of $\mathbb{Q}[t]$, and that the map $\Gamma_{\mathbb{Z}}(\mathbb{Z}) \to \mathbb{Q}[t]$ of the example sends $\mathrm{dp}_1(1)^n$ to $t^n$.

### Notes and history

Divided power structures come from the study of the homology of Eilenberg and MacLane spaces by Cartan, where the homology rings carry operations that act like $x^n/n!$. Roby studied the divided power algebra $\Gamma_R(M)$ and its universal property. Divided power morphisms are the maps of the crystalline site of Grothendieck and Berthelot, and the test on generators is a lemma of Roby. The Mathlib files follow the books of Berthelot and of Berthelot and Ogus.

### Reference

<?reference?>

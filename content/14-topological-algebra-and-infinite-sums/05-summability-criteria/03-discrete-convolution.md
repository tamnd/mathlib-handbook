---
title: Discrete convolution
kind: theory
modules:
  - Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
explains:
  E3: []
  E2: [DiscreteConvolution.single_convolution, DiscreteConvolution.convolution_single, DiscreteConvolution.single_ringConvolution, DiscreteConvolution.ringConvolution_single, DiscreteConvolution.ConvolutionExists.distrib_add, DiscreteConvolution.ConvolutionExists.add_distrib, DiscreteConvolution.ringConvolution_add, DiscreteConvolution.add_ringConvolution, DiscreteConvolution.ConvolutionExistsAt.smul_convolution, DiscreteConvolution.ConvolutionExistsAt.convolution_smul, DiscreteConvolution.smul_ringConvolution, DiscreteConvolution.ringConvolution_smul, DiscreteConvolution.convolution_comm, DiscreteConvolution.ringConvolution_comm, DiscreteConvolution.convolution_eq_sum_mulAntidiagonal]
  E1: auto
lower:
  DiscreteConvolution.single_convolution: "an algebraic law of DiscreteConvolution.convolution: the left unit, a direct consequence of tsum_eq_single"
  DiscreteConvolution.convolution_single: "the right form of DiscreteConvolution.single_convolution"
  DiscreteConvolution.single_ringConvolution: "the case of DiscreteConvolution.single_convolution for the multiplication of a ring"
  DiscreteConvolution.ringConvolution_single: "the case of DiscreteConvolution.convolution_single for the multiplication of a ring"
  DiscreteConvolution.ConvolutionExists.distrib_add: "an algebraic law of DiscreteConvolution.convolution: additivity in the second argument, from Summable.tsum_add and the bilinearity of L"
  DiscreteConvolution.ConvolutionExists.add_distrib: "the form of DiscreteConvolution.ConvolutionExists.distrib_add in the first argument"
  DiscreteConvolution.ringConvolution_add: "the case of DiscreteConvolution.ConvolutionExists.distrib_add for the multiplication of a ring"
  DiscreteConvolution.add_ringConvolution: "the case of DiscreteConvolution.ConvolutionExists.add_distrib for the multiplication of a ring"
  DiscreteConvolution.ConvolutionExistsAt.smul_convolution: "an algebraic law of DiscreteConvolution.convolution: a scalar in the first argument, from Summable.tsum_const_smul"
  DiscreteConvolution.ConvolutionExistsAt.convolution_smul: "the form of DiscreteConvolution.ConvolutionExistsAt.smul_convolution in the second argument"
  DiscreteConvolution.smul_ringConvolution: "the case of DiscreteConvolution.ConvolutionExistsAt.smul_convolution for the multiplication of a ring"
  DiscreteConvolution.ringConvolution_smul: "the case of DiscreteConvolution.ConvolutionExistsAt.convolution_smul for the multiplication of a ring"
  DiscreteConvolution.convolution_comm: "an algebraic law of DiscreteConvolution.convolution over a commutative monoid, proved by the swap of each fiber"
  DiscreteConvolution.ringConvolution_comm: "the case of DiscreteConvolution.convolution_comm for the multiplication of a commutative ring"
  DiscreteConvolution.convolution_eq_sum_mulAntidiagonal: "the finite form of DiscreteConvolution.convolution when the fibers are finite sets"
families: []
requires: [V07, V14.C01, V14.C02, V14.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Discrete convolution

### Overview

The Cauchy product of Section 2 multiplies two sequences by the rule $c_n = \sum_{k + l = n} a_k b_l$. The same rule makes sense on each monoid $M$ in place of $\mathbb{N}$: the value of the product at $x$ is the sum over all pairs $(a, b)$ with $ab = x$. This product is the discrete convolution. On $\mathbb{N}$ it multiplies polynomials and power series. On the monoid of positive integers under multiplication it is the Dirichlet convolution of number theory. On a group $G$ it is the product of the group algebra $R[G]$.

A fiber $\{(a, b) : ab = x\}$ can be infinite, as in the group $\mathbb{Z}$. Then the value at $x$ is an unconditional sum in the sense of Chapter 4, and it exists only when the family of terms is summable. This section defines the convolution and proves its algebraic laws: the unit, the two distributive laws, the rules for scalars and the commutative law. Each law except the unit and the commutative law needs the sums to exist, because Mathlib gives a sum that does not exist the value $0$. When the fibers are finite, as on $\mathbb{N}$, the convolution is a finite sum and all the laws hold without conditions.

### Definitions

Let $M$ be a monoid, $S$ a commutative semiring, and $E$, $E'$ and $F$ modules over $S$. Let $F$ have a topology. Let $L : E \times E' \to F$ be an $S$-bilinear map.

**Definition (Fiber of multiplication).** For $x \in M$ the fiber of multiplication at $x$ is the set $\{(a, b) \in M \times M : ab = x\}$.

The fiber is the index set of the sum that defines the convolution at $x$. In Mathlib it is `DiscreteConvolution.mulFiber x`, and its additive form is `DiscreteConvolution.addFiber x`.

**Definition (Discrete convolution).** For $f : M \to E$ and $g : M \to E'$, the convolution of $f$ and $g$ for $L$ is the function
$$(f *_L g)(x) = \sum_{(a, b) : ab = x} L(f(a), g(b)),$$
where the sum is the unconditional sum of Chapter 4 over the fiber at $x$. The convolution exists at $x$ if the family $(a, b) \mapsto L(f(a), g(b))$ on the fiber at $x$ is summable. It exists if it exists at each $x \in M$.

The bilinear map $L$ lets one definition cover several products: the product of a ring, the action of a ring on a module, and the composition of linear maps. In Mathlib the convolution is `DiscreteConvolution.convolution L f g`, with the notation `f ⋆[L] g`. The conditions of existence are `DiscreteConvolution.ConvolutionExistsAt` and `DiscreteConvolution.ConvolutionExists`. The definition does not ask for existence: if the family is not summable, the value is $0$.

**Definition (Ring convolution).** Let $R$ be a semiring with a topology. For $f, g : M \to R$, the ring convolution $f * g$ is the convolution for the multiplication $L(r, s) = rs$, so $(f * g)(x) = \sum_{ab = x} f(a) g(b)$.

The ring convolution is the product of the monoid algebra of $M$ over $R$, extended to functions with infinite support. In Mathlib it is `DiscreteConvolution.ringConvolution`, and the form for an additive monoid is `DiscreteConvolution.addRingConvolution`, which Section 2 relates to the Cauchy product.

For $a \in M$ and $e \in E$, write $\delta_a e$ for the function equal to $e$ at $a$ and to $0$ elsewhere. In Mathlib it is `Pi.single a e`.

### Theorems and proofs

**Proposition (Unit).** Let $e \in E$. If $L(e, y) = y$ for each $y$, then $\delta_1 e *_L f = f$ for each $f : M \to F$. If $L(y, e) = y$ for each $y$, then $f *_L \delta_1 e = f$.

*Proof.* Consider the first claim at $x \in M$. The term at $(a, b)$ in the fiber is $L(\delta_1 e(a), f(b))$. It is $0$ unless $a = 1$, since $L(0, y) = 0$. The pair with $a = 1$ is $(1, x)$, and its term is $L(e, f(x)) = f(x)$. A family with at most one nonzero term is summable, and its sum is that term (Chapter 4, Section 1). So $(\delta_1 e *_L f)(x) = f(x)$. The second claim has the same proof with the pair $(x, 1)$. $\square$

**Corollary (Unit of the ring convolution).** Let $R$ be a semiring with a unit. Then $\delta_1 1 * f = f$ and $f * \delta_1 1 = f$ for each $f : M \to R$.

*Proof.* Apply the proposition to the multiplication of $R$, with $e = 1$: $1 \cdot y = y$ and $y \cdot 1 = y$. $\square$

**Proposition (Distributive laws).** Let $F$ be Hausdorff with continuous addition. If $f *_L g$ and $f *_L g'$ exist, then $f *_L (g + g') = f *_L g + f *_L g'$. If $f *_L g$ and $f' *_L g$ exist, then $(f + f') *_L g = f *_L g + f' *_L g$.

*Proof.* Fix $x$. By bilinearity, the term of $f *_L (g + g')$ at $(a, b)$ is $L(f(a), g(b)) + L(f(a), g'(b))$, the sum of the terms of $f *_L g$ and of $f *_L g'$. The sum of two summable families is summable, and its sum is the sum of the two sums (Chapter 4, Section 2). This rule needs the continuity of addition, and the Hausdorff condition makes the sum unique. The second claim has the same proof in the first argument. $\square$

**Corollary (Distributive laws of the ring convolution).** Let $R$ be a Hausdorff semiring with continuous addition and $f, g, h : M \to R$. If $f * g$ and $f * h$ exist, then $f * (g + h) = f * g + f * h$. If $f * h$ and $g * h$ exist, then $(f + g) * h = f * h + g * h$.

*Proof.* Apply the proposition to the multiplication of $R$, which is bilinear over $\mathbb{N}$. $\square$

**Proposition (Scalars).** Let $F$ be Hausdorff, and let each map $y \mapsto cy$ on $F$ be continuous. Let $c \in S$ and $x \in M$, and suppose that $f *_L g$ exists at $x$. Then $((cf) *_L g)(x) = c (f *_L g)(x)$. Also $(f *_L (cg))(x) = c (f *_L g)(x)$.

*Proof.* By bilinearity, $L(cf(a), g(b)) = cL(f(a), g(b))$, so each term of the left side is $c$ times a term of the summable family that defines $(f *_L g)(x)$. A continuous additive map sends a summable family to a summable family and its sum to the image of the sum (Chapter 4, Section 2). Apply this to $y \mapsto cy$. The second claim uses $L(f(a), cg(b)) = cL(f(a), g(b))$. $\square$

**Corollary (Scalars and the ring convolution).** Let $R$ be a Hausdorff semiring, let $S$ act on $R$ by continuous maps $y \mapsto cy$, and suppose that $f * g$ exists. If $(cr)s = c(rs)$ for all $r, s \in R$, then $(cf) * g = c(f * g)$. If $r(cs) = c(rs)$ for all $r, s \in R$, then $f * (cg) = c(f * g)$.

*Proof.* The two conditions are what the proof of the proposition uses for the multiplication of $R$: $(cf(a))g(b) = c(f(a)g(b))$ and $f(a)(cg(b)) = c(f(a)g(b))$. Then the proof applies at each $x$. $\square$

**Proposition (Commutative law).** Let $M$ be commutative, and let $L : E \times E \to E$ be symmetric: $L(y, z) = L(z, y)$. Then $f *_L g = g *_L f$ for all $f, g : M \to E$.

*Proof.* Fix $x$. The swap $(a, b) \mapsto (b, a)$ maps the fiber at $x$ onto itself, because $ba = ab = x$, and it is its own inverse. It sends the term $L(f(a), g(b))$ of $f *_L g$ to the term $L(g(b), f(a))$ of $g *_L f$, and these are equal by symmetry. A bijection of the index set does not change summability or the sum (Chapter 4, Section 1). This holds also for a family that is not summable, since both sides are then $0$. $\square$

**Corollary (Commutative law of the ring convolution).** If $M$ is commutative and $R$ is a commutative semiring, then $f * g = g * f$ for all $f, g : M \to R$.

*Proof.* The multiplication of $R$ is a symmetric bilinear map. $\square$

**Proposition (Finite fibers).** Suppose that each fiber of $M$ is a finite set, given with its list of elements. Then $(f *_L g)(x) = \sum_{ab = x} L(f(a), g(b))$ is a finite sum for each $x$, and the convolution exists.

*Proof.* A family on a finite set is summable, and its unconditional sum is its finite sum (Chapter 4, Section 1). $\square$

In Mathlib, the list of elements is the class `Finset.HasMulAntidiagonal M`, which $\mathbb{N}$ and the products $\mathbb{N}^k$ have in additive form. The existence result is `DiscreteConvolution.convolutionExists_of_hasMulAntidiagonal`, and the ring form of the finite sum is `DiscreteConvolution.ringConvolution_eq_sum_mulAntidiagonal`.

### Examples

**Example (The Cauchy product).** Let $M = (\mathbb{N}, +)$ and $R = \mathbb{R}$. The fiber at $n$ is $\{(k, n - k) : 0 \le k \le n\}$, with $n + 1$ elements. So $(f * g)(n) = \sum_{k=0}^{n} f(k) g(n - k)$, the Cauchy product of Section 2. If $f$ and $g$ are the coefficients of two polynomials, $f * g$ gives the coefficients of their product. For $f(n) = g(n) = x^n$ the result is $(f * g)(n) = (n + 1) x^n$. The fibers are finite, so all the laws of the section hold with no condition, and the ring convolution on $\mathbb{N}$ is commutative.

**Example (Dirichlet convolution).** Let $M = (\mathbb{N}, \cdot)$, the natural numbers under multiplication, and $R = \mathbb{R}$. For $n \ge 1$ the fiber at $n$ is $\{(d, n/d) : d \mid n\}$, which is finite. So $(f * g)(n) = \sum_{d \mid n} f(d) g(n/d)$. Let $u$ be the constant function $1$. Then $(u * u)(n)$ is the number $\tau(n)$ of divisors of $n$, for example $\tau(12) = 6$. The fiber at $0$ is $\{(0, b)\} \cup \{(a, 0)\}$, which is infinite. For $f = g = u$ the family at $0$ is constant $1$ on an infinite set, so it is not summable, and the convolution does not exist at $0$. Mathlib gives the value $(u * u)(0) = 0$. A proof in number theory usually works on the positive integers to avoid this point.

**Example (The group $\mathbb{Z}$).** Let $M = (\mathbb{Z}, +)$. The fiber at $n$ is $\{(k, n - k) : k \in \mathbb{Z}\}$, which is infinite. Let $f(k) = g(k) = 2^{-|k|}$. The terms $2^{-|k|} 2^{-|n - k|}$ are nonnegative, and their sum over $k \in \mathbb{Z}$ is at most $\sum_k 2^{-|k|} = 3$, so the convolution exists at each $n$ (Section 1). For the constant function $u = 1$ on $\mathbb{Z}$, the convolution $u * u$ exists at no point.

**Counterexample (A monoid that is not commutative).** Let $M$ be the monoid of words in two letters $a$ and $b$, with concatenation as product. The fiber at a word $w$ is the set of the splittings $w = uv$, so it is finite. Then $\delta_a 1 * \delta_b 1 = \delta_{ab} 1$, but $\delta_b 1 * \delta_a 1 = \delta_{ba} 1$. These are different, since $ab \ne ba$. So the commutative law needs a commutative monoid, even over $R = \mathbb{R}$. The ring convolution on $M$ is the product of polynomials in two variables that do not commute.

### The library around it

The algebraic laws of the section:

- `DiscreteConvolution.single_convolution`: if `L e y = y` for each `y`, then `Pi.single 1 e ⋆[L] f = f`.
- `DiscreteConvolution.convolution_single`: if `L y e = y` for each `y`, then `f ⋆[L] Pi.single 1 e = f`.
- `DiscreteConvolution.single_ringConvolution`: the function `Pi.single 1 1` is a left unit of the ring convolution.
- `DiscreteConvolution.ringConvolution_single`: the function `Pi.single 1 1` is a right unit of the ring convolution.
- `DiscreteConvolution.ConvolutionExists.distrib_add`: if the convolutions of $f$ with $g$ and with $g'$ exist, the convolution with $g + g'$ is the sum.
- `DiscreteConvolution.ConvolutionExists.add_distrib`: if the convolutions of $f$ and of $f'$ with $g$ exist, the convolution of $f + f'$ with $g$ is the sum.
- `DiscreteConvolution.ringConvolution_add`: the left distributive law of the ring convolution, under two existence hypotheses.
- `DiscreteConvolution.add_ringConvolution`: the right distributive law of the ring convolution, under two existence hypotheses.
- `DiscreteConvolution.ConvolutionExistsAt.smul_convolution`: if the convolution exists at $x$, a scalar in the first argument comes out at $x$.
- `DiscreteConvolution.ConvolutionExistsAt.convolution_smul`: if the convolution exists at $x$, a scalar in the second argument comes out at $x$.
- `DiscreteConvolution.smul_ringConvolution`: under `IsScalarTower S R R`, a scalar in the first argument comes out when the convolution exists.
- `DiscreteConvolution.ringConvolution_smul`: under `SMulCommClass S R R`, a scalar in the second argument comes out when the convolution exists.
- `DiscreteConvolution.convolution_comm`: over a commutative monoid and for a symmetric `L`, `f ⋆[L] g = g ⋆[L] f`.
- `DiscreteConvolution.ringConvolution_comm`: over a commutative monoid and a commutative semiring, the ring convolution is commutative.
- `DiscreteConvolution.convolution_eq_sum_mulAntidiagonal`: under `Finset.HasMulAntidiagonal M`, the convolution at $x$ is a finite sum over the fiber.

The proofs in Mathlib follow the proofs above: `tsum_eq_single` for the unit, `Summable.tsum_add` for the distributive laws and `Summable.tsum_const_smul` for the scalars. Each law has an additive form for an additive monoid, made by the additive translation of Mathlib, such as `DiscreteConvolution.addConvolution_comm` and `DiscreteConvolution.single_addRingConvolution`. The zero function is absorbing: `DiscreteConvolution.zero_convolution`. The convolution of functions on a measured group, `MeasureTheory.convolution`, has the same design with a bilinear map, and an integral in place of the sum.

### Exercises

1. (A) On $(\mathbb{N}, +)$, compute $f * g$ for $f(n) = x^n$ and $g(n) = y^n$, with $x \ne y$.
2. (A) On $(\mathbb{N}, \cdot)$, compute $(u * g)(n)$ for the constant function $u = 1$ and $g(n) = n$ and $n \ge 1$, and give its value for $n = 6$.
3. (A) Show that $\delta_a 1 * \delta_b 1 = \delta_{ab} 1$ for $a, b$ in a monoid $M$ and a semiring $R$ with a unit.
4. (B) Show that if $f$ and $g$ are zero outside finite sets, then $f *_L g$ exists and is zero outside a finite set.
5. (B) Let $M$ have finite fibers, and let $R$ be a semiring with the discrete topology. Prove that the ring convolution is associative.
6. (B) Give a function $f$ on $(\mathbb{Z}, +)$ such that $f * f$ exists at each point, but $f$ is not summable.
7. (C) Let $f, g : \mathbb{Z} \to \mathbb{R}$ be summable. Show that $f * g$ exists, that it is summable, and that its sum is $\left(\sum f\right)\left(\sum g\right)$. *Hint:* use the theorem on the product of two sums of Section 2.

### Notes and history

The Cauchy product of series and the product of polynomials are the oldest cases of the convolution. Dirichlet convolution is the product of the ring of arithmetic functions, and the inversion formula for the sums over divisors is a statement about its units. The product of a group algebra $R[G]$ is the convolution of functions with finite support on $G$. The convolution of integrable functions on $\mathbb{R}$, of harmonic analysis, is the continuous form with an integral.

### Reference

<?reference?>

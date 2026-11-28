---
title: Interval arithmetic and dyadic_interval
kind: api
modules:
  - Mathlib.Tactic.Inclusion.Extension.Interval.Basic
  - Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
  - Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
  - Mathlib.Tactic.Inclusion.Extension.IntervalInt.BinarySplit
  - Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
  - Mathlib.Tactic.Inclusion.Extension.IntervalInt.Init
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Dyadic
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Basic
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.BinarySplit
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Init
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
  - Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
explains:
  E2: [Inclusion.Interval.add_mem, Inclusion.IntervalInt.Ici_mem_of_lt, Inclusion.IntervalDyadicReal.mem_binarySplitMap, Inclusion.IntervalDyadicReal.logTwo_spec]
  E1: auto
families: []
requires: [V00]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Interval arithmetic and dyadic_interval

### Overview

The previous section gives the frame of the tactic `inclusion`: classes for sets that a computer can handle, three values for a proposition, and families of rules. This section gives the families that make the frame useful for numbers. The family `interval_int` encloses integer terms in intervals of integers. The family `interval_dyadic_real` encloses real terms in intervals whose endpoints are dyadic rationals, that is numbers $k / 2^n$. The tactic `dyadic_interval` is `inclusion [core, interval_int, interval_dyadic_real]`.

With these families, a goal such as $\sqrt{2} < 1.42$, or $x^2 + x \le 2$ for $x \in [0, 1]$, is proved by computation. The tactic finds an interval for each side, and it checks that the intervals are in the right order. The method is classical interval arithmetic. Its main limit is the dependency effect: the enclosure of a term with repeated variables is often too wide.

### The library around it

#### The type of intervals

The module `Mathlib.Tactic.Inclusion.Extension.Interval.Basic` defines `Inclusion.Interval`. An interval over $\alpha$ has a lower end `lb` in `WithBot α` and an upper end `ub` in `WithTop α`, so each end can be infinite. Its set is $\{a \mid \mathrm{lb} \le a \le \mathrm{ub}\}$, given by `Inclusion.Interval.toSet`, and `Inclusion.Interval.mem_def` states this. The constructors are `Inclusion.Interval.Icc`, `Inclusion.Interval.Ici`, `Inclusion.Interval.Iic`, `Inclusion.Interval.singleton` and `Inclusion.Interval.univ`. The operations on sets are `Inclusion.Interval.inter`, the intersection, and `Inclusion.Interval.hull`, the smallest interval that contains two intervals. They are the `refine` and the `coarsen` of the frame.

The arithmetic is generic. The endpoints have a type $\alpha$, the values have a type $\beta$, and a map $f : \alpha \to \beta$ sends the endpoints to the values. For the integers, $f$ is the identity. For the reals, $f$ is the map `Inclusion.IntervalDyadicReal.Dyadic.toReal` from `Dyadic` to `ℝ`. The function `Inclusion.Interval.map` applies $f$ to the finite ends, and `Inclusion.Interval.mem_map_iff` describes the membership in the image. Each law is stated for $x \in I.\mathrm{map}\, f$.

| Lean name | Statement |
| --- | --- |
| `Inclusion.Interval.add_mem` | $x \in I \to y \in J \to x + y \in I + J$, for an additive map $f$ |
| `Inclusion.Interval.neg_mem` | $x \in I \to -x \in -I$ |
| `Inclusion.Interval.sub_mem` | $x \in I \to y \in J \to x - y \in I - J$ |
| `Inclusion.Interval.mul_mem` | $x \in I \to y \in J \to x y \in I \cdot J$, for an order embedding that preserves $0$ and products |
| `Inclusion.Interval.pow_mem` | $x \in I \to x^n \in I^n$ |
| `Inclusion.Interval.abs_mem` | $x \in I \to \lvert x \rvert \in \lvert I \rvert$ |
| `Inclusion.Interval.le_mem` | $x \in I \to y \in J \to (x \le y) \in I.\mathrm{le}\, J$ |
| `Inclusion.Interval.lt_mem` | $x \in I \to y \in J \to (x < y) \in I.\mathrm{lt}\, J$ |
| `Inclusion.Interval.mem_Icc` | the value of $x \in [a, b]$ is the conjunction of two comparisons |

Here $I + J = [\mathrm{lb}_I + \mathrm{lb}_J, \mathrm{ub}_I + \mathrm{ub}_J]$ is `Inclusion.Interval.add`. The proof of `Inclusion.Interval.add_mem` is short. From $\mathrm{lb}_I \le x$ and $\mathrm{lb}_J \le y$, the order of the monoid gives $\mathrm{lb}_I + \mathrm{lb}_J \le x + y$, and $f$ maps the sum of the ends to the sum of their images because it is additive. The upper ends are the same, and an infinite end gives no condition. The product `Inclusion.Interval.mul` takes the least and the largest of the four products of the ends, with the helper `Inclusion.Interval.mulBound` for infinite ends. The power `Inclusion.Interval.pow` treats even powers apart, because $[-1, 2]^2$ is $[0, 4]$ and not $[-2, 4]$.

A comparison gives a value of `Inclusion.IntervalBool`. The function `Inclusion.Interval.orderRel` is the common form. For $I.\mathrm{le}\, J$ the value is `true` when $\mathrm{ub}_I \le \mathrm{lb}_J$, `false` when $\mathrm{ub}_J < \mathrm{lb}_I$, and `undetermined` in the other cases.

#### The integers

The family `interval_int` is made in `Mathlib.Tactic.Inclusion.Extension.IntervalInt.Init` as `Inclusion.IntervalInt.intervalIntFamily`. The module `Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic` states the rules for `Inclusion.Interval ℤ`: `Inclusion.IntervalInt.add_mem`, `Inclusion.IntervalInt.sub_mem`, `Inclusion.IntervalInt.neg_mem`, `Inclusion.IntervalInt.mul_mem`, `Inclusion.IntervalInt.pow_mem`, `Inclusion.IntervalInt.abs_mem`, the comparisons `Inclusion.IntervalInt.le_mem` and `Inclusion.IntervalInt.lt_mem`, and the six kinds of membership in a set interval, from `Inclusion.IntervalInt.mem_Icc` to `Inclusion.IntervalInt.mem_Iio`. Each is the generic law with $f$ the identity.

The module `Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses` turns hypotheses into enclosures. A hypothesis $x \le y$ with $x \in I$ gives $y \in [\mathrm{lb}_I, \infty)$ (`Inclusion.IntervalInt.Ici_mem_of_le`). Over the integers, a strict hypothesis is sharper: `Inclusion.IntervalInt.Ici_mem_of_lt` states that $x < y$ and $x \in I$ give $y \in [\mathrm{lb}_I + 1, \infty)$. The proof: $x < y$ in `ℤ` means $x + 1 \le y$, and $\mathrm{lb}_I \le x$, so $\mathrm{lb}_I + 1 \le y$. The same idea gives `Inclusion.IntervalInt.Iic_mem_of_lt` with $\mathrm{ub} - 1$, and `Inclusion.IntervalInt.Icc_mem_of_mem_Ioo` for a hypothesis $x \in (a, b)$. This is the same tightening that `omega` uses.

#### Dyadic rationals

The module `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Dyadic` adds the facts on the type `Dyadic` that the family needs. The map `Inclusion.IntervalDyadicReal.Dyadic.toReal` sends a dyadic number to `ℝ`. It is additive and monotone, as `Inclusion.IntervalDyadicReal.Dyadic.toRealAddMonoidHom` and `Inclusion.IntervalDyadicReal.Dyadic.toRealOrderEmbedding` record, and `Inclusion.IntervalDyadicReal.Dyadic.toReal_add` and `Inclusion.IntervalDyadicReal.Dyadic.toReal_mul` are its laws. The number `Inclusion.IntervalDyadicReal.Dyadic.step` $p$ is $2^{-p}$, by `Inclusion.IntervalDyadicReal.Dyadic.toRat_step`. Most other lemmas of the module are about the shifts $d \ll a$ and $d \gg a$, which multiply and divide by $2^a$.

A dyadic number is exact, but products make long expansions. The function `Inclusion.IntervalDyadicReal.roundOut`, in `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Basic`, rounds the lower end down and the upper end up to precision $2^{-p}$. Its law `Inclusion.IntervalDyadicReal.roundOut_mem` says that the rounded interval still contains $x$. The same module gives the rules of the family for `ℝ`: `Inclusion.IntervalDyadicReal.add_mem`, `Inclusion.IntervalDyadicReal.mul_mem`, `Inclusion.IntervalDyadicReal.pow_mem`, `Inclusion.IntervalDyadicReal.le_mem` and the others, and `Inclusion.IntervalDyadicReal.intCast_mem_of_mem`, which uses an integer enclosure for a cast.

The module `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational` encloses the constants. A rational $q$ that is not dyadic has the enclosure `Inclusion.IntervalDyadicReal.rat` $q\ p$, of width at most $2^{-p}$, with the law `Inclusion.IntervalDyadicReal.ratCast_mem`. The laws `Inclusion.IntervalDyadicReal.natDiv_mem` and `Inclusion.IntervalDyadicReal.scientific_mem` treat $m / d$ and a decimal literal such as $1.42$. The parameter `prec` is declared here as `Inclusion.IntervalDyadicReal.precParam`. The module `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Init` makes the family as `Inclusion.IntervalDyadicReal.intervalDyadicRealFamily`, with the instances of `Inclusion.ToSet`, `Inclusion.Univ`, `Inclusion.Refine` and `Inclusion.Coarsen` for `Inclusion.Interval Dyadic` over `ℝ`. The module `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses` gives the rules for hypotheses over `ℝ`, such as `Inclusion.IntervalDyadicReal.Icc_mem_of_mem_Icc`. Over `ℝ` a strict hypothesis gives only a closed bound, as in `Inclusion.IntervalDyadicReal.Ici_mem_of_lt`.

#### Splitting against the dependency effect

The term $x - x$ with $x \in [0, 1]$ has the enclosure $[0, 1] - [0, 1] = [-1, 1]$. The rules do not see that the two copies of $x$ are equal. A cover reduces this loss: split $[0, 1]$ into small pieces, compute on each piece, and take the hull. The module `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.BinarySplit` defines `Inclusion.IntervalDyadicReal.binarySplitMap`. At depth $0$ it applies $F$ to $I$. At depth $n + 1$ it cuts a bounded $I$ at the point `Inclusion.IntervalDyadicReal.midpoint` and merges the two results with `coarsen`. The cover `Inclusion.IntervalDyadicReal.binarySplit` $n$ packs this map with its law.

The law is `Inclusion.IntervalDyadicReal.mem_binarySplitMap`: if $r \in I$ and $y \in F(J)$ for each $J$ with $r \in J$, then $y \in \mathrm{binarySplitMap}\ n\ I\ F$. The proof is an induction on $n$. At depth $0$ the claim is the hypothesis at $J = I$. At depth $n + 1$ with a bounded $I = [l, u]$ and midpoint $m$, either $r \le m$ or $m < r$. In the first case $r \in [l, m]$, the induction gives $y$ in the left result, and `Inclusion.Coarsen.mem_coarsen_left` ends the proof. The second case uses the right half. An unbounded $I$ is not cut.

The module `Mathlib.Tactic.Inclusion.Extension.IntervalInt.BinarySplit` gives the same cover `Inclusion.IntervalInt.binarySplit` for `ℤ`. The module `Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit` declares the parameter `binSplit` as `Inclusion.Interval.binarySplitParam`. With `binSplit := n`, each bounded variable is cut into at most $2^n$ pieces.

#### Exponential, logarithm and square root

The module `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp` encloses `Real.exp`. The law is `Inclusion.IntervalDyadicReal.exp_mem`: $x \in I \to e^x \in \exp(I, p)$. At an endpoint, `Inclusion.IntervalDyadicReal.expRatTaylor_mem` encloses $e^{a/b}$ for $\lvert a \rvert \le b$ by a partial sum of the Taylor series with an error bound. The method writes $e^x = (e^{x/m})^m$ with $\lvert x/m \rvert < 1/2$, divides further by $2^k$, and undoes the division with $k$ squarings. The law of the squarings with outward rounding is `Inclusion.IntervalDyadicReal.squareRoundOut_mem`. This module is not imported by `dyadic_interval` by default, so a user imports it to use `exp`.

The module `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log` encloses `Real.log`, with the law `Inclusion.IntervalDyadicReal.log_mem`. It uses the series $\operatorname{artanh} t = \sum_{k \ge 0} t^{2k+1} / (2k+1)$. The function `Inclusion.IntervalDyadicReal.smallArtanh` computes a partial sum for $t = \mathrm{num}/\mathrm{den}$ as an exact fraction, and `Inclusion.IntervalDyadicReal.smallArtanh.spec` states that the fraction is the partial sum. Then

$$\log 2 = 6 \operatorname{artanh} \tfrac{1}{17} + 4 \operatorname{artanh} \tfrac{1}{19} + 4 \operatorname{artanh} \tfrac{1}{31}.$$

The number `Inclusion.IntervalDyadicReal.logTwo` $p$ comes from this identity, and `Inclusion.IntervalDyadicReal.logTwo_spec` states $\mathrm{logTwo}(p) \le \log 2 \le \mathrm{logTwo}(p) + 2^{-p}$. The lower bound holds because each term of the series is positive for $t > 0$, so a partial sum is too small. The upper bound needs the estimate of the tail. For a general $x$, the function writes $x = x' 2^k$ with $x' \in [1, 2)$ and adds $k \log 2$.

The module `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt` encloses $\sqrt{x}$ with the integer square root of the scaled endpoints. The laws `Inclusion.IntervalDyadicReal.lowerSqrt_le` and `Inclusion.IntervalDyadicReal.le_upperSqrt` bound the two ends, and `Inclusion.IntervalDyadicReal.sqrt_mem` is the rule.

#### The tactic

The module `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic` defines `dyadic_interval` as a macro for `inclusion [core, interval_int, interval_dyadic_real]`, with the extra families and parameters of the call. So `dyadic_interval [prec := 20, binSplit := 4]` works at precision $2^{-20}$ and cuts each bounded variable into at most 16 pieces. The default precision is $2^0$ and the default is no splitting. The variant `dyadic_interval?` runs the fast compiled check only.

#### Common errors

1. The goal is true but too tight for the default precision, for example $\sqrt{2} < 1.4143$. Raise `prec` until `dyadic_interval?` succeeds.
2. The goal has a variable twice, and the default enclosure is too wide. Add `binSplit := n`. Each step of $n$ doubles the work, so start small.
3. The goal uses `Real.exp`, and the tactic leaves the term as an opaque variable. Import `Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp`.

### Exercises

1. (A) Compute $[-1, 2] \cdot [-3, 1]$ by the rule of four products, and check it against the true range of $x y$.
2. (A) Prove `Inclusion.IntervalInt.Iic_mem_of_lt` from `Order.add_one_le_iff`.
3. (B) For $x \in [0, 1]$, compute the enclosure of $x^2 - x$ with no split and with `binSplit := 1`. Compare with the true range $[-1/4, 0]$.
4. (B) Show that with `binSplit := n`, the enclosure of $x - x$ for $x \in [0, 1]$ has width $2^{1-n}$.
5. (C) Check the identity for $\log 2$ with $\operatorname{artanh} t = \tfrac{1}{2} \log \tfrac{1+t}{1-t}$, and bound the tail of the series after $n$ terms for $t = 1/17$.

### Reference

<?reference?>

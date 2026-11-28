---
title: norm_num in number theory
kind: api
modules:
  - Mathlib.Tactic.NormNum.GCD
  - Mathlib.Tactic.NormNum.IsCoprime
  - Mathlib.Tactic.NormNum.IsSquare
  - Mathlib.Tactic.NormNum.LegendreSymbol
  - Mathlib.Tactic.NormNum.ModEq
  - Mathlib.Tactic.NormNum.NatFactorial
  - Mathlib.Tactic.NormNum.NatFib
  - Mathlib.Tactic.NormNum.NatLog
  - Mathlib.Tactic.NormNum.NatSqrt
  - Mathlib.Tactic.NormNum.PowMod
  - Mathlib.Tactic.NormNum.Parity
  - Mathlib.Tactic.NormNum.Ordinal
explains:
  E2: [Mathlib.Meta.NormNum.nat_gcd_helper_2, Mathlib.Meta.NormNum.nat_sqrt_helper, Mathlib.Meta.NormNum.nat_log_helper, Mathlib.Meta.NormNum.isFibAux_two_mul, Mathlib.Meta.NormNum.IsNatPowModT.bit0, Mathlib.Meta.NormNum.jacobiSymNat.qr₁, Mathlib.Meta.NormNum.not_isSquare_nat_of_isNat]
  E1: auto
families: []
requires: [V00]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## norm_num in number theory

### Overview

The extensions of the previous section evaluate the operations of a ring. Number theory needs more functions: the greatest common divisor, the integer square root, the logarithm in base $b$, the Fibonacci numbers, the factorial, the Jacobi symbol, the power modulo $m$. The modules of this section give a `norm_num` extension for each of these functions. With them, `norm_num` proves `Nat.gcd 1071 462 = 21`, `Nat.sqrt 1000 = 31` and `Nat.fib 30 = 832040` in one step.

All these extensions use one idea. The computation is done outside the kernel, by the extension. The extension then gives the kernel a certificate: a small set of facts that the kernel checks fast, and from which a lemma gives the value. For the greatest common divisor, the certificate is the coefficients of Bézout. For the square root, it is the remainder. The lemmas of this section are the theorems that turn the certificates into values.

### The library around it

#### Greatest common divisors and coprimality

The module `Mathlib.Tactic.NormNum.GCD` evaluates the greatest common divisor and the least common multiple in `ℕ` and in `ℤ`. The extension runs the extended algorithm of Euclid on $x$ and $y$. It finds $d$ and the coefficients $a$, $b$ with $x a = y b + d$. The kernel does not repeat the algorithm. It checks only three equations.

| Lean name | Statement |
|---|---|
| `Mathlib.Meta.NormNum.nat_gcd_helper_2` | if $d \mid x$, $d \mid y$ and $x a = y b + d$, then $\gcd(x, y) = d$ |
| `Mathlib.Meta.NormNum.nat_gcd_helper_1` | the same with $y b = x a + d$ |
| `Mathlib.Meta.NormNum.nat_lcm_helper` | if $\gcd(x, y) = d \ne 0$ and $x y = d m$, then $\operatorname{lcm}(x, y) = m$ |
| `Mathlib.Meta.NormNum.int_gcd_helper` | the same certificate for the greatest common divisor in `ℤ` |
| `Mathlib.Meta.NormNum.int_not_isCoprime_helper` | if $\gcd(x, y) = d$ and $d \ne 1$, then $x$ and $y$ are not coprime |

The proof of `Mathlib.Meta.NormNum.nat_gcd_helper_2` is short. The number $d$ divides $x$ and $y$, so $d \mid \gcd(x, y)$. The number $\gcd(x, y)$ divides $x a - y b = d$. Two natural numbers that divide each other are equal.

The module `Mathlib.Tactic.NormNum.IsCoprime` decides `IsCoprime x y` for integers with the same certificate. It uses that two integers are coprime in the sense of rings exactly when their greatest common divisor is $1$. The module `Mathlib.Tactic.NormNum.GCD` also evaluates the numerator and the denominator of a rational number, with `Mathlib.Meta.NormNum.isInt_ratNum` and `Mathlib.Meta.NormNum.isNat_ratDen`.

#### Square roots, logarithms and squares

The integer square root and the integer logarithm have certificates that are inequalities.

| Lean name | Statement |
|---|---|
| `Mathlib.Meta.NormNum.nat_sqrt_helper` | if $y^2 + r = x$ and $r \le 2y$, then $\lfloor \sqrt{x} \rfloor = y$ |
| `Mathlib.Meta.NormNum.nat_log_helper` | if $b^k \le n < b^{k+1}$, then `Nat.log b n = k` |
| `Mathlib.Meta.NormNum.nat_clog_helper` | the same bounds for the upper logarithm `Nat.clog` |
| `Mathlib.Meta.NormNum.not_isSquare_nat_of_isNat` | if $m^2 < n < (m+1)^2$, then $n$ is not a square |
| `Mathlib.Meta.NormNum.isSquare_nat_of_isNat` | the square case, with the root as a witness |

The condition $r \le 2y$ in `Mathlib.Meta.NormNum.nat_sqrt_helper` says $x < (y+1)^2$, because $(y+1)^2 = y^2 + 2y + 1$. The condition in `Mathlib.Meta.NormNum.not_isSquare_nat_of_isNat` has the same form: the lemma asks $n \le m^2 + 2m$. The module `Mathlib.Tactic.NormNum.IsSquare` decides `IsSquare` also in `ℤ` and `ℚ`. A fraction in lowest terms is a square exactly when its numerator and its denominator are squares, and a negative number is not a square.

#### Fibonacci numbers and factorials

The module `Mathlib.Tactic.NormNum.NatFib` evaluates `Nat.fib n` with the doubling formulas
$$F_{2n} = F_n (2 F_{n+1} - F_n), \qquad F_{2n+1} = F_n^2 + F_{n+1}^2.$$
The predicate `Mathlib.Meta.NormNum.IsFibAux` holds for $(n, a, b)$ when $a = F_n$ and $b = F_{n+1}$. The lemma `Mathlib.Meta.NormNum.isFibAux_two_mul` goes from $n$ to $2n$, and `Mathlib.Meta.NormNum.isFibAux_two_mul_add_one` goes from $n$ to $2n+1$. Thus the proof of $F_n$ has about $\log_2 n$ steps, as for the powers.

The module `Mathlib.Tactic.NormNum.NatFactorial` evaluates `Nat.factorial`, `Nat.ascFactorial` and `Nat.descFactorial`. The lemma `Mathlib.Meta.NormNum.asc_factorial_aux` splits a product of consecutive numbers in two halves:
$$n^{\overline{l+m}} = n^{\overline{l}} \cdot (n+l)^{\overline{m}}.$$
The extension splits the product again in each half. The tree of products has a small depth, and the kernel multiplies numbers of similar size.

#### Powers modulo m and congruences

The module `Mathlib.Tactic.NormNum.PowMod` evaluates $a^b \bmod m$ with no large intermediate number. The predicate `Mathlib.Meta.NormNum.IsNatPowModT` works as `Mathlib.Meta.NormNum.IsNatPowT` of the previous section, but each step reduces modulo $m$. The lemma `Mathlib.Meta.NormNum.IsNatPowModT.bit0` gives $a^{2b} \bmod m = c^2 \bmod m$ from $a^b \bmod m = c$. Thus `norm_num` proves `2 ^ 1000 % 7 = 2` with numbers below $49$.

The module `Mathlib.Tactic.NormNum.ModEq` decides `Nat.ModEq` and `Int.ModEq` from the values modulo $n$. The module `Mathlib.Tactic.NormNum.Parity` decides `Even` and `Odd` in `ℕ` and in `ℤ`, with the remainder modulo $2$.

#### The Jacobi symbol

The module `Mathlib.Tactic.NormNum.LegendreSymbol` evaluates the Jacobi symbol `jacobiSym a b` and the Legendre symbol `legendreSym p a`. It does not factor $b$. It uses the law of quadratic reciprocity for the Jacobi symbol, as in the algorithm by hand.

| Lean name | Statement |
|---|---|
| `Mathlib.Meta.NormNum.jacobiSymNat.mod_left` | $\left(\frac{a}{b}\right) = \left(\frac{a \bmod b}{b}\right)$ |
| `Mathlib.Meta.NormNum.jacobiSymNat.even_odd₁` | if $a$ is even and $b \equiv 1 \pmod 8$, then $\left(\frac{a}{b}\right) = \left(\frac{a/2}{b}\right)$ |
| `Mathlib.Meta.NormNum.jacobiSymNat.qr₁` | if $a \equiv 1 \pmod 4$ and $b$ is odd, then $\left(\frac{a}{b}\right) = \left(\frac{b}{a}\right)$ |
| `Mathlib.Meta.NormNum.jacobiSymNat.qr₃` | the case $a \equiv b \equiv 3 \pmod 4$, with a change of sign |

The function `Mathlib.Meta.NormNum.jacobiSymNat` is the Jacobi symbol on natural numbers that the extension uses inside. The lemmas `even_odd₃`, `even_odd₅` and `even_odd₇` are the other cases of the second supplementary law, for $b$ modulo $8$. For the Legendre symbol, the extension needs a proof that $p$ is prime, and it reduces to the Jacobi symbol with `Mathlib.Meta.NormNum.LegendreSym.to_jacobiSym`.

#### Finite ordinals

The module `Mathlib.Tactic.NormNum.Ordinal` evaluates the operations of `Ordinal` on finite ordinals: the sum, the product, the subtraction, the division, the remainder, the power and the comparisons. The lemma `Mathlib.Meta.NormNum.isNat_ordinalOPow` says that $a^b$ for finite ordinals is the power in `ℕ`. The ordinal $\omega$ is not a numeral, so `norm_num` does not evaluate $\omega + 1$ or $1 + \omega$.

#### Common errors

1. `norm_num` evaluates the integer square root, but not `Real.sqrt` of a number that is not a square. A goal such as `Real.sqrt 2 < 3 / 2` needs the lemmas of the next section, or a reduction to $2 < 9/4$ with `Real.sqrt_lt'`.
2. The extension of `legendreSym p a` needs a proof that `p` is prime. Without the instance `Fact (Nat.Prime p)` in the context, the goal stays open. Give it with `haveI := Fact.mk (by norm_num : Nat.Prime 101)`.
3. A goal `a ^ b % m = c` with $b$ given by a variable is not a computation. `norm_num` needs numerals in all places. Use `Nat.ModEq.pow` or the theorem of Fermat for a general $b$.

### Exercises

1. (A) Give the certificate $(d, a, b)$ of `Mathlib.Meta.NormNum.nat_gcd_helper_2` for $\gcd(1071, 462) = 21$.
2. (A) Prove `Nat.sqrt 1000 = 31` with `norm_num`, and give $r$ in `Mathlib.Meta.NormNum.nat_sqrt_helper`.
3. (B) Prove the two doubling formulas for $F_{2n}$ and $F_{2n+1}$ from `Nat.fib_add`, and check them for $n = 5$.
4. (B) Compute $\left(\frac{1001}{9907}\right)$ by hand with the lemmas of the Jacobi table, then prove it with `norm_num`.
5. (B) Prove `¬ IsSquare (2023 : ℕ)` with `norm_num`, and give $m$ in `Mathlib.Meta.NormNum.not_isSquare_nat_of_isNat`.
6. (C) Prove that the certificate of `Mathlib.Meta.NormNum.nat_log_helper` always exists for $b \ge 2$ and $n \ge 1$, and explain why the extension needs no search.

### Reference

<?reference?>

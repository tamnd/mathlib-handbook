---
title: Certificates for primes, irrational numbers and characteristic p
kind: api
modules:
  - Mathlib.Tactic.Primality
  - Mathlib.Tactic.Primality.Cert
  - Mathlib.Tactic.Primality.Lucas
  - Mathlib.Tactic.Primality.Producers
  - Mathlib.Tactic.NormNum.Irrational
  - Mathlib.Tactic.NormNum.RealSqrt
  - Mathlib.Tactic.ReduceModChar
  - Mathlib.Tactic.ReduceModChar.Ext
  - Mathlib.Tactic.RealRootCount.SturmCertificate
explains:
  E2: [Mathlib.Tactic.Primality.lucasCheck, Mathlib.Tactic.Primality.prime_of_lucasCheck, Mathlib.Tactic.Primality.Cert, Mathlib.Meta.NormNum.irrational_sqrt_nat, Mathlib.Meta.NormNum.isNat_realSqrt, Tactic.ReduceModChar.CharP.intCast_eq_mod, Mathlib.Tactic.RealRootCount.SturmStep]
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

## Certificates for primes, irrational numbers and characteristic p

### Overview

Some facts about numbers have a short proof that is hard to find. A large prime has a proof by a primitive root, but the root and the factors of $p - 1$ come from a search. The number $\sqrt{7}$ is irrational because $7$ lies strictly between two consecutive squares, but the two squares come from a computation. The modules of this section split each such proof in two parts. A program outside the kernel finds a certificate. A lemma turns the certificate into a proof, and the kernel checks only the certificate.

The section has four parts: the tactic `primality` for large primes, the `norm_num` extensions for `Irrational` and for `Real.sqrt`, the tactic `reduce_mod_char` for rings of positive characteristic, and the certificate of a Sturm sequence, which counts the real roots of a polynomial.

### The library around it

#### Lucas certificates and the tactic primality

Section 2 of this chapter showed that `norm_num` proves `Nat.Prime n` by trial division, with about $\sqrt{n}$ steps. For a large $n$ this is too slow. The tactic `primality` uses the theorem of Lucas instead: if there is an $a$ with $a^{p-1} \equiv 1 \pmod p$ and $a^{(p-1)/q} \not\equiv 1 \pmod p$ for each prime $q \mid p - 1$, then $a$ has order $p - 1$ in $(\mathbb{Z}/p)^\times$, so $p$ is prime.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.Primality.lucasCheck` | the Boolean test of a root $a$ and a factorization of $p - 1$ |
| `Mathlib.Tactic.Primality.prime_of_lucasCheck` | if all the factors in the list are prime and the test is true, then $p$ is prime |
| `Mathlib.Tactic.Primality.powMod` | the power modulo $p$ that the test uses, by squaring |
| `Mathlib.Tactic.Primality.powMod_def` | `powMod a b p` is `a ^ b % p` |

The test `Mathlib.Tactic.Primality.lucasCheck` asks four things: $p$ is odd, $a^{(p-1)/2} \equiv -1 \pmod p$, $a^{(p-1)/q} \not\equiv 1$ for each odd prime $q$ of the list, and the product of the prime powers of the list is $p - 1$. The condition with $-1$ covers the factor $q = 2$ and also gives $a^{p-1} \equiv 1$. The kernel evaluates the test as a Boolean, so the proof of `lucasCheck p a l = true` is `rfl`, with a fast evaluation of `powMod`.

The proof needs that each $q$ is prime. Each $q$ has its own certificate, so the certificate is a tree. The inductive type `Mathlib.Tactic.Primality.Cert` has three constructors. `Mathlib.Tactic.Primality.Cert.normNum` leaves a small prime to `norm_num`. `Mathlib.Tactic.Primality.Cert.known` uses a proof that the user gives. `Mathlib.Tactic.Primality.Cert.lucas` gives a root and a list of factors, each with its own certificate. The function `Mathlib.Tactic.Primality.certifyPrime` turns a tree into a proof.

The module `Mathlib.Tactic.Primality.Producers` finds the certificates. It factors $p - 1$ with `Mathlib.Tactic.Primality.trialDivision` and `Mathlib.Tactic.Primality.pollardRho`, the rho method of Pollard. It tests candidates with `Mathlib.Tactic.Primality.millerRabin` before it tries to prove them prime. It finds a root with `Mathlib.Tactic.Primality.findLucasWitness`. The search runs outside the kernel and has no effect on the proof, except through the certificate that it returns.

```lean
example : Nat.Prime 1000003 := by
  primality

example : Nat.Prime 1000003 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 166667] },
    .lucas { root := 2, primeFactors := [2, 167, 499] }])
```

The second form gives the witnesses by hand, as values of `Mathlib.Tactic.Primality.Witness`. It is useful when the search is slow, because $p - 1$ has a large prime factor. The option `Mathlib.Tactic.Primality.CertMode` chooses between the search and the given witnesses. The function `Mathlib.Tactic.Primality.provePrime` is the same procedure for other programs that need a proof of primality.

#### Irrational square roots and powers

The module `Mathlib.Tactic.NormNum.Irrational` adds a `norm_num` extension for goals `Irrational x`. The certificate is a number $k$ with $k^2 < n < (k+1)^2$.

| Lean name | Statement |
|---|---|
| `Mathlib.Meta.NormNum.irrational_sqrt_nat` | if $x = n$ and $k^2 < n < (k+1)^2$, then $\sqrt{x}$ is irrational |
| `Mathlib.Meta.NormNum.irrational_sqrt_rat_of_num` | the case of a fraction whose numerator is not a square |
| `Mathlib.Meta.NormNum.irrational_rpow_nat_rat` | if $y = a/b$ in lowest terms and $k^b < n < (k+1)^b$, then $n^y$ is irrational |
| `Mathlib.Meta.NormNum.NotPowerCertificate` | the bound $k$ with its two proofs, for the function that finds it |

The proof of `Mathlib.Meta.NormNum.irrational_sqrt_nat` uses the classical fact that the square root of a natural number is rational only when the number is a square. The two inequalities show that $n$ is not a square. With this extension, `norm_num` proves `Irrational (√12)` and `Irrational ((5 : ℝ) ^ (1 / 3 : ℝ))`.

The module `Mathlib.Tactic.NormNum.RealSqrt` evaluates `Real.sqrt` and `NNReal.sqrt` of a square. The lemma `Mathlib.Meta.NormNum.isNat_realSqrt` gives $\sqrt{x} = m$ from $m^2 = x$. The lemma `Mathlib.Meta.NormNum.isNNRat_realSqrt_of_isNNRat` does the same for a fraction whose numerator and denominator are squares, and `Mathlib.Meta.NormNum.isNat_realSqrt_neg` gives $\sqrt{x} = 0$ for $x < 0$. Thus `norm_num` proves `√(9 / 4 : ℝ) = 3 / 2`.

#### Numerals in characteristic p

In a ring of characteristic $p > 0$, two different numerals can be equal. The tactic `reduce_mod_char` puts each numeral in the range $0, \dots, p - 1$. It proves `(5 : ZMod 4) = 1` and it simplifies a polynomial over `ZMod 4`.

| Lean name | Statement |
|---|---|
| `Tactic.ReduceModChar.CharP.intCast_eq_mod` | in a ring of characteristic $p$, the cast of $k$ is the cast of $k \bmod p$ |
| `Tactic.ReduceModChar.CharP.isInt_of_mod` | the same step for the value of a term |
| `Tactic.ReduceModChar.CharP.neg_eq_sub_one_mul` | $-b = (p - 1) \cdot b$ in characteristic $p$ |
| `Tactic.ReduceModChar.typeToCharP` | finds the characteristic from the type, such as `ZMod n` |

The tactic finds $p$ from the form of the type, not from an instance search. This works for `ZMod n` and for polynomials over `ZMod n`. The variant `reduce_mod_char!` also uses the hypotheses `CharP R n` of the context. A negation becomes a product with $p - 1$, so a goal with subtraction also reaches a normal form. The module `Mathlib.Tactic.ReduceModChar.Ext` declares the `simp` attribute `reduce_mod_char`. The lemmas with this attribute prepare the goal before the reduction and clean it after.

#### Sturm certificates

The module `Mathlib.Tactic.RealRootCount.SturmCertificate` gives a certificate for the number of real roots of a polynomial. A polynomial is a list of coefficients with the constant term first: the list `[2, -4, 0, 0, 0, 1]` is $X^5 - 4X + 2$.

The Sturm sequence of $f$ starts with $f$ and $f'$, and each next entry is the negative remainder of the two previous entries. The theorem of Sturm says that the number of distinct real roots of $f$ in $(a, b]$ is the difference of the numbers of sign changes of the sequence at $a$ and at $b$. Division in $\mathbb{Z}[X]$ is not always possible, so the certificate gives each step up to positive factors. A step `Mathlib.Tactic.RealRootCount.SturmStep` has fields $a$, $b$, $c$, $r$. The check `Mathlib.Tactic.RealRootCount.SturmStep.check` asks that $a > 0$, $c > 0$, that $r$ has lower degree than $q$, and that
$$a \cdot p + b \cdot q + c \cdot r = 0.$$
The positive factors do not change the signs, so the counts of sign changes stay correct.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.RealRootCount.SturmCertificate` | the polynomial and the list of steps |
| `Mathlib.Tactic.RealRootCount.realRootCount?` | checks the certificate and returns the number of distinct real roots |
| `Mathlib.Tactic.RealRootCount.realRootCountIoo?` | the same in an open interval with rational ends |
| `Mathlib.Tactic.RealRootCount.SturmCertificate.fromCoeffList` | makes a certificate for a list of rational coefficients |

The definitions are exposed, so that the kernel can evaluate `realRootCount? d = some n` by computation. The certificate is made outside the kernel by `Mathlib.Tactic.RealRootCount.SturmCertificate.fromCoeffList`, and only the check runs inside. Section 8 of this chapter proves that the count is right.

#### Common errors

1. `norm_num` on `Nat.Prime n` with a large $n$ takes a long time with no error. Use `primality` for large numbers. If `primality` is slow too, give the witnesses with `(cert := .witnesses [...])`.
2. `reduce_mod_char` does nothing on a ring whose characteristic is in a hypothesis only, or on a type that is not `ZMod n` or a polynomial ring over it. Use `reduce_mod_char!`, or state the instance with `have : CharP R n := inferInstance` first.
3. `norm_num` cannot prove `Irrational (√x + 1)`. The extension sees only $\sqrt{x}$ and powers. Use `Irrational.add_natCast` or a similar lemma first, then `norm_num` on the rest.

### Exercises

1. (A) Prove `Irrational (√50)` with `norm_num`, and give $k$ in `Mathlib.Meta.NormNum.irrational_sqrt_nat`.
2. (A) Prove `((7 : ZMod 3) - 5) ^ 2 = 1` with `reduce_mod_char`.
3. (B) Show that $3$ is a primitive root of $17$, and check the four conditions of `Mathlib.Tactic.Primality.lucasCheck` for $p = 17$, $a = 3$.
4. (B) Explain why the test of `Mathlib.Tactic.Primality.lucasCheck` with $a^{(p-1)/2} \equiv -1$ implies $a^{p-1} \equiv 1$.
5. (B) Write the coefficient list of $X^3 - 3X + 1$, and compute its Sturm sequence by hand.
6. (C) Prove the theorem of Lucas: if $a^{p-1} \equiv 1$ and $a^{(p-1)/q} \not\equiv 1$ for each prime $q \mid p - 1$, then $p$ is prime.

### Reference

<?reference?>

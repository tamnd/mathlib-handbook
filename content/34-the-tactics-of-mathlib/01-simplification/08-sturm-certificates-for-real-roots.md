---
title: Sturm certificates for real roots
kind: theory
modules:
  - Mathlib.Tactic.RealRootCount.SturmCertificate
explains:
  E2: [Mathlib.Tactic.RealRootCount.SturmCertificate, "Mathlib.Tactic.RealRootCount.SturmCertificate.entries?", Mathlib.Tactic.RealRootCount.SturmCertificate.fromCoeffList, "Mathlib.Tactic.RealRootCount.realRootCount?", "Mathlib.Tactic.RealRootCount.realRootCountIoo?"]
  E1: auto
lower:
  Mathlib.Tactic.RealRootCount.SturmCertificate: "the data of a Sturm sequence up to positive factors, as in Polynomial.sturmSeq; the counting theorem is the theorem of Sturm"
  "Mathlib.Tactic.RealRootCount.SturmCertificate.entries?": "the check of each Mathlib.Tactic.RealRootCount.SturmStep.check along a certificate, a step of Mathlib.Tactic.RealRootCount.realRootCount?"
  Mathlib.Tactic.RealRootCount.SturmCertificate.fromCoeffList: "the untrusted producer of a Mathlib.Tactic.RealRootCount.SturmCertificate; the kernel never relies on it"
  "Mathlib.Tactic.RealRootCount.realRootCount?": "a computable count of sign variations of List.signVariations at the two infinities; its meaning is the theorem of Sturm, which Mathlib does not yet state"
  "Mathlib.Tactic.RealRootCount.realRootCountIoo?": "the form of Mathlib.Tactic.RealRootCount.realRootCount? for an open interval with rational ends"
families: []
requires: [V00]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Sturm certificates for real roots

### Overview

Section 6 of this chapter names the module `Mathlib.Tactic.RealRootCount.SturmCertificate`, which counts the distinct real roots of a polynomial with integer or rational coefficients. This section explains why the count is right.

The plan has three layers. The first is the theorem of Sturm: the number of distinct real roots of $f$ in an interval is a difference of two counts of sign changes in the Sturm sequence of $f$. The second is a certificate. The Sturm sequence over $\mathbb{Q}$ has fractions, so the certificate stores each entry only up to a positive factor, with a linear equation that proves the step. The third is a computation that the kernel runs on lists of integers: it checks the equations of the certificate and counts the sign changes.

A program outside the kernel, `Mathlib.Tactic.RealRootCount.SturmCertificate.fromCoeffList`, builds the certificate by division over $\mathbb{Q}$. The kernel trusts none of its work. It only checks the equations, which needs products and sums of integers.

### Definitions

#### Polynomials as lists

A polynomial is a list of coefficients with the constant term first, as in `Polynomial.ofCoeffList`. The list $[c_0, c_1, \dots, c_d]$ is $c_0 + c_1 X + \dots + c_d X^d$. The last entry of a list $p$ is `Mathlib.Tactic.RealRootCount.coeffLead p`. When it is not zero, it is the leading coefficient, and the degree is the length of $p$ minus $1$. The function `Mathlib.Tactic.RealRootCount.coeffDerivative` computes the list of the derivative, and `Mathlib.Tactic.RealRootCount.coeffAddSmul` and `Mathlib.Tactic.RealRootCount.coeffMul` compute the lists of $c p + q$ and of $p q$.

#### Sturm sequences

Let $K$ be a field and $p, q \in K[X]$. The *Sturm sequence* of $p$ and $q$ is the list $f_0 = p$, $f_1 = q$, and $f_{i+1} = -(f_{i-1} \bmod f_i)$, which stops before the first zero. In Mathlib this is `Polynomial.sturmSeq p q`, with the unfolding equation `Polynomial.sturmSeq_cons`. The Sturm sequence of $f$ is the Sturm sequence of $f$ and $f'$.

For a list of real numbers, `List.signVariations` counts the changes of sign after the zeros are removed. For a list of polynomials $f_0, \dots, f_m$ and a real number $x$, write $V(x)$ for the number of sign changes of $f_0(x), \dots, f_m(x)$. Write $V(+\infty)$ and $V(-\infty)$ for the same count with the signs of the $f_i$ at the two ends of the line.

#### The certificate

**Definition (Sturm certificate).** A `Mathlib.Tactic.RealRootCount.SturmCertificate R` is a list $p$ of coefficients in $R$ and a list of steps of type `Mathlib.Tactic.RealRootCount.SturmStep R`. A step holds two positive scalars $a$ and $c$, a list $b$ and a list $r$. The step from two entries $g, h$ is valid when $a > 0$, $c > 0$, the leading coefficient of $h$ is not zero, the list $r$ is shorter than $h$, and $a g + b h + c r = 0$.

The entries of the certificate are $g_0 = p$, $g_1 = p'$, and $g_{i+1} = r_i$, where $r_i$ is the list of step $i$. The certificate describes the Sturm sequence of $p$ when the last step has $r = 0$, so that the sequence ends with a zero remainder.

**Definition (Entries).** The function `Mathlib.Tactic.RealRootCount.SturmCertificate.entries?` checks the certificate and returns the list $g_0, \dots, g_m$ without the final zero, or `none`. It returns `none` when the leading coefficient of $p$ is zero, when a step fails `Mathlib.Tactic.RealRootCount.SturmStep.check`, or when the steps do not end at a zero remainder.

**Definition (Real root count).** The function `Mathlib.Tactic.RealRootCount.realRootCount?` returns $V(-\infty) - V(+\infty)$ for the entries of a valid certificate, and `none` for an invalid one. It reads the sign at $+\infty$ from the leading coefficient $\ell$ of each entry, and the sign at $-\infty$ from $\ell$ for a list of odd length and from $-\ell$ for a list of even length.

**Definition (Count in an interval).** The function `Mathlib.Tactic.RealRootCount.realRootCountIoo? d an ad bn bd` returns $V(a) - V(b)$ for $a = a_n / a_d$ and $b = b_n / b_d$. It returns `none` unless $a_d > 0$, $b_d > 0$, $a < b$, neither end is a root of $p$, and the certificate is valid. To stay in $R$, it evaluates an entry $e$ of length $L$ at $n / d$ as `Mathlib.Tactic.RealRootCount.evalScaled n d e`, which is $d^{L-1} e(n / d)$.

**Definition (Producer).** The function `Mathlib.Tactic.RealRootCount.SturmCertificate.fromCoeffList` takes a list of rational coefficients. It removes the trailing zeros, multiplies by the least common multiple $k$ of the denominators, and computes the steps over $\mathbb{Q}$ by division with remainder. It scales each remainder to a primitive integer list and returns the pair $(k, d)$, where $d$ is a certificate over $\mathbb{Z}$ for $k$ times the polynomial.

### Theorems and proofs

#### The theorem of Sturm

**Theorem (Sturm).** Let $f \in \mathbb{R}[X]$ be nonzero, with the Sturm sequence $f_0, \dots, f_m$. Let $a < b$ be real numbers that are not roots of $f$. Then the number of distinct roots of $f$ in the open interval $(a, b)$ is $V(a) - V(b)$. The number of distinct real roots of $f$ is $V(-\infty) - V(+\infty)$.

*Proof idea.* Let $g$ be the last entry. It is a greatest common divisor of $f$ and $f'$, and it divides each entry. At a point $x$ that is not a root of $f$, the counts for $f_0, \dots, f_m$ and for $f_0 / g, \dots, f_m / g$ agree, so assume that the entries have no common root. Two adjacent entries have no common root, and at a root of a middle entry $f_i$ the neighbours $f_{i-1}$ and $f_{i+1} = -f_{i-1} + (\ldots) f_i$ have opposite signs. So $V$ is constant on intervals that avoid the roots of $f$. At a root of $f$, the quotient $f' / f$ jumps from $-\infty$ to $+\infty$, and $V$ drops by $1$. In the language of the Cauchy index, $V(a) - V(b)$ is the index of $f' / f$ on $(a, b)$, and each root of $f$ adds $1$. Volume 15 states the facts on the Cauchy index that this proof needs, among them `RatFunc.cauchyIndex_div_mod` and `RatFunc.jump_derivative_mul_div`. For the full proof, see the book of Basu, Pollack and Roy, section 2.2.2. For the ends, take $\lvert a \rvert$ and $\lvert b \rvert$ larger than the roots of all entries. $\square$

Mathlib defines the Sturm sequence and the count of sign changes, but it does not yet state this theorem. So the kernel computation of `Mathlib.Tactic.RealRootCount.realRootCount?` gives a number, and the theorem of Sturm gives its meaning.

#### The certificate gives the Sturm sequence

**Lemma 1 (One step).** Let $g, h, r \in \mathbb{Q}[X]$ with $h \ne 0$ and $\deg r < \deg h$, and let $a, c > 0$ and $b \in \mathbb{Q}[X]$ with $a g + b h + c r = 0$. Then $r = \frac{a}{c} \cdot \big(-(g \bmod h)\big)$.

*Proof.* Divide the equation by $a$: $g = (-b / a) h + (-c / a) r$. Since $\deg r < \deg h$, this is the division of $g$ by $h$ with remainder, and the remainder is unique. So $g \bmod h = -(c / a) r$, and the claim follows. $\square$

**Lemma 2 (Positive factors).** Let $d$ be a valid certificate for $p$, with the entries $g_0, \dots, g_m$, and let $f_0, \dots, f_{m'}$ be the Sturm sequence of $p$ over $\mathbb{Q}$. Then $m = m'$, and there are $\lambda_i > 0$ with $g_i = \lambda_i f_i$ for each $i$.

*Proof.* By induction on $i$. The first two entries agree, with $\lambda_0 = \lambda_1 = 1$. Assume $g_{i-1} = \lambda f_{i-1}$ and $g_i = \mu f_i$ with $\lambda, \mu > 0$. The remainder of $\lambda f_{i-1}$ by $\mu f_i$ is $\lambda (f_{i-1} \bmod f_i)$, since a nonzero factor of the divisor does not change the remainder. By Lemma 1, $g_{i+1} = \frac{a}{c} \lambda f_{i+1}$, a positive multiple. A step with $r = 0$ gives $f_{i+1} = 0$, so both sequences end at the same place. $\square$

**Corollary 3 (Same counts).** For a valid certificate, the entries and the Sturm sequence have the same counts $V(x)$ at each point and at $\pm \infty$.

*Proof.* A positive factor does not change a sign, and the count of sign changes depends only on the signs (`List.signVariations_map`). $\square$

A related fact in Mathlib is `Polynomial.sturmSeq_mul_left`: a common nonzero factor of $p$ and $q$ multiplies each entry of `Polynomial.sturmSeq p q`.

#### The signs at the ends

**Lemma 4 (Signs at infinity).** Let $e$ have degree $n$ and leading coefficient $\ell \ne 0$. Then $e(x)$ has the sign of $\ell$ for large $x$, and the sign of $(-1)^n \ell$ for $x$ large and negative.

*Proof.* Write $e(x) = \ell x^n (1 + u(x))$, where $u(x) \to 0$ as $\lvert x \rvert \to \infty$. For $\lvert x \rvert$ large, $1 + u(x) > 0$, so $e(x)$ has the sign of $\ell x^n$. $\square$

A list of length $L$ has degree $L - 1$, so the factor $(-1)^n$ is $-1$ exactly when $L$ is even. This is the rule in `Mathlib.Tactic.RealRootCount.realRootCount?`.

**Lemma 5 (Scaled evaluation).** For $d > 0$ and a list $e$ of length $L$, the value `Mathlib.Tactic.RealRootCount.evalScaled n d e` is $d^{L-1} e(n / d)$, and it has the sign of $e(n / d)$.

*Proof.* By induction on the list. For $e = c :: e'$ the definition gives $c\, d^{L-1} + n \cdot d^{L-2} e'(n / d)$, which is $d^{L-1} (c + (n / d)\, e'(n / d)) = d^{L-1} e(n / d)$. The factor $d^{L-1}$ is positive. $\square$

**Proposition 6 (Soundness of the counts).** Let $d$ be a certificate over $\mathbb{Z}$ for the list $p$, and let $f$ be its polynomial.

1. If `Mathlib.Tactic.RealRootCount.realRootCount? d = some n`, then $f$ has exactly $n$ distinct real roots.
2. If `Mathlib.Tactic.RealRootCount.realRootCountIoo? d an ad bn bd = some n`, then $f$ has exactly $n$ distinct roots in the open interval from $a_n / a_d$ to $b_n / b_d$.

*Proof.* In both cases the certificate is valid. By Lemma 2 and Corollary 3, its entries give the counts of the Sturm sequence of $f$. By Lemma 4, the function reads the signs at $\pm \infty$ correctly, and by Lemma 5 it reads the signs at the two ends correctly. The function also checks that the ends are not roots and that $a < b$. The theorem of Sturm now gives the count. The theorem also shows that the difference is not negative, so the subtraction in $\mathbb{N}$ loses nothing. $\square$

### Examples

**Example.** Take $f = X^2 - 2$, the list $[-2, 0, 1]$. Its derivative is $[0, 2]$. Over $\mathbb{Q}$, $f = \frac{X}{2} \cdot 2X - 2$, so $-(f \bmod f') = 2$. The step $a = 2$, $b = [0, -1]$, $c = 4$, $r = [1]$ is valid: $2(X^2 - 2) - X \cdot 2X + 4 = 0$, and $[1]$ is shorter than $[0, 2]$. The next step from $2X$ and $1$ has $a = 1$, $b = [0, -2]$, $c = 1$ and $r = []$. This is the certificate that `Mathlib.Tactic.RealRootCount.SturmCertificate.fromCoeffList [-2, 0, 1]` returns, with $k = 1$. The entries are $X^2 - 2$, $2X$ and $1$.

At $+\infty$ the signs are $+, +, +$, so $V(+\infty) = 0$. At $-\infty$ the lists have the lengths $3, 2, 1$, so the signs are $+, -, +$ and $V(-\infty) = 2$. So `Mathlib.Tactic.RealRootCount.realRootCount?` returns $2$, for the roots $\pm \sqrt{2}$.

**Example.** For the same certificate and the interval $(0, 2)$, take $a_n = 0$, $a_d = 1$, $b_n = 2$, $b_d = 1$. The values at $0$ are $-2, 0, 1$, with one sign change, since the zero does not count. The values at $2$ are $2, 4, 1$, with no sign change. So `Mathlib.Tactic.RealRootCount.realRootCountIoo?` returns $1$, for the root $\sqrt{2}$.

**Counterexample.** The count is of distinct roots, not of roots with multiplicity. Take $f = (X - 1)^2$, the list $[1, -2, 1]$, with derivative $[-2, 2]$. The step $a = 2$, $b = [1, -1]$, $c = 1$, $r = []$ is valid, since $2(X - 1)^2 + (1 - X)(2X - 2) = 0$. The entries are $f$ and $f'$. Their leading coefficients give $V(+\infty) = 0$ and $V(-\infty) = 1$, so the count is $1$, although $f$ has a double root.

**Counterexample.** A certificate for $X^2 - 2$ with no steps is not valid. The derivative $[0, 2]$ is not zero, so the sequence does not end at a zero remainder, and `Mathlib.Tactic.RealRootCount.SturmCertificate.entries?` returns `none`. In the same way, `Mathlib.Tactic.RealRootCount.realRootCountIoo?` returns `none` for $X^2 - 1$ on the interval from $-1$ to $2$, because the end $-1$ is a root.

### The library around it

- `Mathlib.Tactic.RealRootCount.SturmCertificate`: the polynomial and the list of steps.
- `Mathlib.Tactic.RealRootCount.SturmCertificate.entries?`: checks the steps and returns the entries.
- `Mathlib.Tactic.RealRootCount.realRootCount?`: the number of distinct real roots, from a valid certificate.
- `Mathlib.Tactic.RealRootCount.realRootCountIoo?`: the number of distinct roots in an open interval with ends given as fractions.
- `Mathlib.Tactic.RealRootCount.SturmCertificate.fromCoeffList`: computes the scaling factor and the certificate for a list of rational coefficients.

The definitions that check are exposed, so that the kernel can unfold `Mathlib.Tactic.RealRootCount.realRootCount? d = some n` and decide it. The helper functions `Mathlib.Tactic.RealRootCount.coeffLead`, `Mathlib.Tactic.RealRootCount.coeffDerivative` and `Mathlib.Tactic.RealRootCount.evalScaled` are exposed too. The step structure and its check, `Mathlib.Tactic.RealRootCount.SturmStep` and `Mathlib.Tactic.RealRootCount.SturmStep.check`, are in Section 6.

### Exercises

1. (A) Give a valid certificate for $X^2 + 1$, and check that `Mathlib.Tactic.RealRootCount.realRootCount?` returns $0$.
2. (A) Compute $V(-\infty)$ and $V(+\infty)$ for the Sturm sequence of $X^3 - X$, and check that the count is $3$.
3. (B) Show that `Mathlib.Tactic.RealRootCount.SturmCertificate.fromCoeffList [-1/2, 0, 1/2]` returns the factor $k = 2$ and a certificate for $X^2 - 1$. Give its steps.
4. (B) Show that the result of `Mathlib.Tactic.RealRootCount.realRootCountIoo?` does not change when $a_n$ and $a_d$ are multiplied by the same positive integer.
5. (B) Explain why a step must check that the leading coefficient of $h$ is not zero. Give a list $h$ with a trailing zero for which Lemma 1 fails if the check reads the length of $h$ as its degree.
6. (B) Suppose that the check did not ask for $a > 0$. Give a step for $X^2 - 2$ with $a < 0$ whose list $r$ has the wrong sign, and compute the wrong count that would result.
7. (C) Prove the first claim of the proof idea of the theorem of Sturm: if the entries $f_0, \dots, f_m$ have no common root, then $V$ is constant on each interval that contains no root of $f_0$.

### Notes and history

The theorem carries the name of Sturm. It gives an exact count of the real roots of a polynomial, and the methods that isolate real roots rest on it. The certificate with positive factors is the idea of the pseudo-remainder sequence: it keeps the computation in the integers and changes no sign. The Cauchy index, which gives the shortest proof, also gives the theorem of Sturm and Tarski on the signs of a second polynomial at the roots of the first.

### Reference

<?reference?>

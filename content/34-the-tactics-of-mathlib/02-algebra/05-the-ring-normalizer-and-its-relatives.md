---
title: The ring normalizer and its relatives
kind: api
modules:
  - Mathlib.Tactic.Ring
  - Mathlib.Tactic.Ring.Common
  - Mathlib.Tactic.Ring.Compare
  - Mathlib.Tactic.Ring.RingNF
  - Mathlib.Tactic.Ring.PNat
  - Mathlib.Tactic.Ring.NamePolyVars
  - Mathlib.Tactic.Ring.NamePowerVars
  - Mathlib.Tactic.NoncommRing
  - Mathlib.Tactic.Module
  - Mathlib.Tactic.ModuleNF
  - Mathlib.Tactic.Polynomial.Basic
  - Mathlib.Tactic.Polynomial.Core
  - Mathlib.Tactic.Polyrith
  - Mathlib.Tactic.MoveAdd
explains:
  E2: [Mathlib.Tactic.Ring.Common.ExSum, Mathlib.Tactic.Ring.Common.ExProd, Mathlib.Tactic.Ring.Common.eval, Mathlib.Tactic.Ring.Common.pow_bit0, Mathlib.Tactic.Ring.proveLE, Mathlib.Tactic.Ring.proveLT, Mathlib.Tactic.RingNF.RingMode, Mathlib.Tactic.Module.NF, Mathlib.Tactic.Polynomial.proveEq]
  E1: auto
lower:
  Mathlib.Tactic.Ring.proveLE: "a meta program that closes A <= B by Mathlib.Tactic.Ring.le_congr after ring normalization; the discharger of linear_combination on inequalities"
  Mathlib.Tactic.Ring.proveLT: "the strict twin of Mathlib.Tactic.Ring.proveLE, closing A < B by Mathlib.Tactic.Ring.lt_congr"
families: []
requires: [V00]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The ring normalizer and its relatives

### Overview

Section 1 of this chapter proves that `ring` decides the identities of commutative rings, because two polynomials are equal exactly when their normal forms are equal. This section is about the library that computes the normal form: the types of normal forms, the function that builds them, and the lemmas that prove each step. It also explains the tactics that reuse the normalizer for other structures: `ring_nf` for a normal form in place, `module` for modules, `polynomial` for rings of polynomials, `noncomm_ring` for rings that are not commutative, and `move_add` for the order of a sum.

The reader who uses only `ring` can skip the first part. It is useful to read a failure of `ring_nf`, to predict the form that it prints, or to write a tactic that reuses the normalizer.

### The library around it

#### The normal form

The normal form of `ring` is a sum of monomials, and each monomial is a coefficient times a product of powers of atoms. An atom is a subterm that `ring` does not look into, such as a variable, `Real.sin x` or `f (a + b)`. The module `Mathlib.Tactic.Ring.Common` defines three mutual types for the three levels.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.Ring.Common.ExBase` | an atom, or a sum in brackets that is raised to a power |
| `Mathlib.Tactic.Ring.Common.ExProd` | a constant, or $x^e \cdot b$ with $x$ a base and $b$ a product |
| `Mathlib.Tactic.Ring.Common.ExSum` | zero, or a monomial plus a sum |
| `Mathlib.Tactic.Ring.Common.ExBase.atom` | the base for the atom with a given index |
| `Mathlib.Tactic.Ring.Common.ExProd.mul` | the product $x^e \cdot b$ |

Each value of these types carries the term that it represents, as a parameter of the type. A value of `ExSum sα e` is thus a proof plan for the claim that $e$ has this normal form. The atoms are numbered in the order in which `ring` meets them, and the monomials are sorted by these numbers. This order is the reason why `ring_nf` can print $x \cdot 3$ and not $3 \cdot x$: the atom comes first, and the coefficient is a constant at the end.

#### The evaluation and its lemmas

The function `Mathlib.Tactic.Ring.Common.eval` takes a term and returns its normal form with a proof. It works on the syntax tree of the term. For a sum it normalizes both parts and merges the two sorted lists. For a product it multiplies each pair of monomials. For a power with a numeral exponent it squares, as `norm_num` does.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.Ring.Common.add_pf_add_lt` | if $a_2 + b = c$, then $(a_1 + a_2) + b = a_1 + c$, when the first monomial of the left side comes first |
| `Mathlib.Tactic.Ring.Common.add_overlap_pf` | if $a + b = c$, then $x^e a + x^e b = x^e c$, for two monomials with the same atoms |
| `Mathlib.Tactic.Ring.Common.pow_bit0` | if $a^k = b$ and $b \cdot b = c$, then $a^{2k} = c$ |
| `Mathlib.Tactic.Ring.Common.mul_pf_left` | one step of the product of a monomial with a sum |
| `Mathlib.Tactic.Ring.Common.atom_pf` | an atom $a$ is $a^1 \cdot 1 + 0$ |

The merge of two sums is the merge step of merge sort. The lemma `Mathlib.Tactic.Ring.Common.add_pf_add_lt` is the case where the first monomial of the left sum is smaller. When two monomials have the same atoms, `Mathlib.Tactic.Ring.Common.add_overlap_pf` adds their coefficients with `norm_num`. If the sum is zero, the monomial disappears. The proof of an identity is thus a chain of these small rewrites, and the kernel checks each one.

The structure `Mathlib.Tactic.Ring.Common.RingCompute` collects the operations on coefficients. With it, the same evaluation works with other kinds of coefficients, such as the scalars of an algebra.

#### Inequalities

The module `Mathlib.Tactic.Ring.Compare` proves goals $A \le B$ and $A < B$ where the normal forms of $A$ and $B$ differ by a constant. For example `x + 3 + y < y + x + 4` is in scope, because the normal forms are $3 + (x + y)$ and $4 + (x + y)$. The functions `Mathlib.Tactic.Ring.proveLE` and `Mathlib.Tactic.Ring.proveLT` are not tactics. They are the closing step of `linear_combination` on an inequality, so a call of `linear_combination` with no argument uses them.

**Lemma.** In an ordered commutative semiring, let $A = c + N$ and $B = c' + N$ be normal forms with the same nonconstant part $N$ and constants $c, c'$. If $c \le c'$, then $A \le B$. If the order is strict and $c < c'$, then $A < B$.

*Proof.* Adding $N$ to both sides preserves $\le$ and $<$ in an ordered semiring, which is `Mathlib.Tactic.Ring.add_le_add_left` and `Mathlib.Tactic.Ring.add_lt_add_left`. The cases with $c = 0$ or $c' = 0$ use `Mathlib.Tactic.Ring.le_add_of_nonneg_left` and its relatives. Then `Mathlib.Tactic.Ring.le_congr` and `Mathlib.Tactic.Ring.lt_congr` move the result back from the normal forms to $A$ and $B$. $\square$

The function `Mathlib.Tactic.Ring.proveLE` normalizes both sides, checks that the nonconstant parts agree, and proves $c \le c'$ with `norm_num`. The function `Mathlib.Tactic.Ring.proveLT` does the same for $<$ and needs a strict order. Each one fails with a message when the parts differ or when the constant on the left is too large.

#### ring_nf and its modes

The tactic `ring_nf` writes the normal form into the goal or a hypothesis. The internal form is not readable, so `ring_nf` cleans it with a list of `simp` lemmas such as `Mathlib.Tactic.RingNF.add_neg`, which turns $a + (-b)$ into $a - b$. The configuration `Mathlib.Tactic.RingNF.Config` has the field `mode` with values in `Mathlib.Tactic.RingNF.RingMode`. The mode `Mathlib.Tactic.RingNF.RingMode.SOP` gives a sum of products, such as `x + x * y * 2 + z ^ 2`. The mode `Mathlib.Tactic.RingNF.RingMode.raw` gives the internal form, which is useful to debug a tactic. The tactic `ring1` closes the goal or fails, and the variants with `!` unfold definitions at the default transparency.

#### Other types and structures

The module `Mathlib.Tactic.Ring.PNat` lets `ring` work on `ℕ+`, which is not a semiring because it has no zero. It gives instances of `Mathlib.Tactic.Ring.CSLift`, which lift an equation in `ℕ+` to an equation in `ℕ` by the injective map `PNat.val`.

The tactic `noncomm_ring` proves identities in rings that are not commutative, such as rings of matrices. It is a `simp only` call that expands the products, followed by `abel`. The lemma `Mathlib.Tactic.NoncommRing.nat_lit_mul_eq_nsmul` rewrites $n \cdot r$ for a numeral $n$ as the scalar multiple $n \bullet r$, so that `abel` can collect it. Numeric powers are expanded in full, so a high power can exceed the limits of the recursion.

The tactic `module` proves equalities in a module $M$ over a ring $R$. It normalizes each side to a form $c_1 \bullet x_1 + \dots + c_k \bullet x_k$ with distinct atoms $x_i$ of $M$. The type `Mathlib.Tactic.Module.NF` is this form, a list of pairs in $R \times M$, and `Mathlib.Tactic.Module.NF.eval` is the sum that it represents. Then `module` compares the coefficients with `ring`. The tactic `match_scalars` stops before the last step and leaves a goal for each atom, the equality of its two coefficients. The tactic `module_nf` writes the normal form in place, as `ring_nf` does.

The tactic `polynomial` proves equalities in `Polynomial R` and in similar algebras. The function `Mathlib.Tactic.Polynomial.proveEq` first rewrites `Polynomial.C` and `Polynomial.monomial` into `algebraMap` and scalar multiples, with lemmas such as `Mathlib.Tactic.Polynomial.monomial_eq_smul`. Then it uses the normal form of algebras. The tactic `polynomial_nf` puts a hypothesis or the goal in normal form. The module `Mathlib.Tactic.Polynomial.Core` gives the attributes that extend the tactic to other algebras, with `Mathlib.Tactic.Polynomial.PolynomialExt`.

The commands `name_poly_vars` and `name_power_vars` give local names to the variables of `MvPolynomial (Fin n) R` and of the power series in $n$ variables. After `name_poly_vars X, Y, Z over R`, the term `Y` means the second variable.

#### move_add and polyrith

The tactic `move_add [a, ← b]` moves the summand $a$ to the end of a sum and the summand $b$ to the start, and it keeps the other summands in order. The tactic `move_mul` does the same for products. These tactics give a form that `rw` or `congr` needs, with no change to the rest of the term.

The tactic `polyrith` is no longer supported, because the external server that it used has been shut down. The module keeps the syntax, so a call of `polyrith` gives this message. The tactic `grobner` can close many goals of the same kind, but it does not suggest a call of `linear_combination`.

#### Common errors

1. `ring` fails on a goal with a subtraction in `ℕ`. The truncated subtraction is not a ring operation, so `ring` treats $a - b$ as an atom. Use `omega`, or move the goal to `ℤ` with `zify` or `push_cast` first.
2. `ring` fails on `x ^ 2 = 4` with the hypothesis `h : x = 2` in the context. The normalizer does not read the hypotheses. Use `linear_combination (x + 2) * h`, or `subst h` and then `norm_num`.
3. `noncomm_ring` reaches the limit of recursion on a goal with `A ^ 20`. Rewrite the power with `pow_succ` a few times by hand, or split the goal.

### Exercises

1. (A) Prove `(a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3` with `ring`, and print the normal form of the left side with `ring_nf`.
2. (A) Prove `x + 3 + y < y + x + 4` in `ℤ` with `linear_combination`, and name the function that closes it.
3. (B) Prove `(2 : ℝ) • v + w - v = v + w` with `module` in a real vector space.
4. (B) Prove `(A + B) * (A - B) = A * A - A * B + B * A - B * B` in `Matrix (Fin 2) (Fin 2) ℝ` with `noncomm_ring`.
5. (B) Use `move_add [a]` to turn the goal `a + b + c = d` into `b + c + a = d`.
6. (C) Prove that two sums in the form of `Mathlib.Tactic.Ring.Common.ExSum`, with sorted and distinct monomials, are equal as polynomials only if the lists are equal.

### Reference

<?reference?>

---
title: The extensions of norm_num
kind: api
modules:
  - Mathlib.Tactic.NormNum
  - Mathlib.Tactic.NormNum.Core
  - Mathlib.Tactic.NormNum.Result
  - Mathlib.Tactic.NormNum.Basic
  - Mathlib.Tactic.NormNum.Eq
  - Mathlib.Tactic.NormNum.Ineq
  - Mathlib.Tactic.NormNum.Inv
  - Mathlib.Tactic.NormNum.Pow
  - Mathlib.Tactic.NormNum.OfScientific
  - Mathlib.Tactic.NormNum.Abs
  - Mathlib.Tactic.NormNum.DivMod
  - Mathlib.Tactic.NormNum.BigOperators
explains:
  E2: [Mathlib.Meta.NormNum.IsNat, Mathlib.Meta.NormNum.IsRat, Mathlib.Meta.NormNum.NormNumExt, Mathlib.Meta.NormNum.isNat_add, Mathlib.Meta.NormNum.isRat_add, Mathlib.Meta.NormNum.isRat_le_true, Mathlib.Meta.NormNum.IsNatPowT.bit0]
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

## The extensions of norm_num

### Overview

The tactic `norm_num` is a `simp` call with a set of extensions. Each extension evaluates one kind of term: a sum, a product, a power, an inverse, a comparison, an absolute value, a sum over a finite set. Section 2 of this chapter explains how to use the tactic. This section explains the library behind it: the predicates that record the value of a term, the lemmas that combine these values, and the way to add a new extension.

The modules of this section are the core of `norm_num`. `Mathlib.Tactic.NormNum.Result` defines the predicates and the results. `Mathlib.Tactic.NormNum.Core` defines the type of extensions, the attribute `norm_num`, the function `Mathlib.Meta.NormNum.derive` and the tactic itself. The other modules each add the extensions for one operation. The next section is about the extensions for number theory, which use the same predicates.

### The library around it

#### The value of a term

An extension does not return a number. It returns a proof that a term is equal to a numeral of a fixed form. The module `Mathlib.Tactic.NormNum.Result` gives four predicates for this.

| Lean name | Statement |
|---|---|
| `Mathlib.Meta.NormNum.IsNat` | `IsNat a n` says $a = n$ for a natural number $n$, in a type with `AddMonoidWithOne` |
| `Mathlib.Meta.NormNum.IsInt` | `IsInt a n` says $a = n$ for an integer $n$, in a ring |
| `Mathlib.Meta.NormNum.IsNNRat` | `IsNNRat a n d` says $a = n / d$ with $n, d \in \mathbb{N}$ and $d$ invertible |
| `Mathlib.Meta.NormNum.IsRat` | `IsRat a n d` says $a = n \cdot d^{-1}$ with $n \in \mathbb{Z}$, $d \in \mathbb{N}$ and $d$ invertible |

The predicate `Mathlib.Meta.NormNum.IsRat` does not ask for a field. It asks only that the element $d$ of the ring has an inverse, with an instance of `Invertible`. Thus `norm_num` can compute $1/2 + 1/2 = 1$ in a ring where $2$ is a unit, such as `ZMod 5`. The numerator and the denominator are not always in lowest terms inside a proof, but the final result is.

The type `Mathlib.Meta.NormNum.Result` packs one of these proofs, or a proof that a proposition is true or false. Its constructors are `Mathlib.Meta.NormNum.Result.isNat`, `Mathlib.Meta.NormNum.Result.isNegNat`, `Mathlib.Meta.NormNum.Result.isNNRat`, `Mathlib.Meta.NormNum.Result.isRat`, and a constructor for a proof of a proposition or of its negation. The function `Mathlib.Meta.NormNum.Result.toSimpResult` turns a result into a step of `simp`.

The numerals inside the predicates are raw. The function `Nat.rawCast` is the cast $\mathbb{N} \to \alpha$ that `simp` does not rewrite. This keeps the internal numerals apart from the numerals of the user. The lemma `Mathlib.Meta.NormNum.IsNat.to_eq` turns `IsNat a n` and `n = a'` into `a = a'`, the final equation.

#### The lemmas of the operations

Each operation has one lemma for each predicate. The names follow one pattern: `isNat_add`, `isInt_add`, `isNNRat_add`, `isRat_add`, and the same for `mul`, `sub`, `neg`, `div`, `pow`. The hypotheses compute the value with the operations of `ℕ` and `ℤ`, which the kernel evaluates fast.

| Lean name | Statement |
|---|---|
| `Mathlib.Meta.NormNum.isNat_add` | if `IsNat a a'`, `IsNat b b'` and $a' + b' = c$ in `ℕ`, then `IsNat (a + b) c` |
| `Mathlib.Meta.NormNum.isNat_mul` | if `IsNat a a'`, `IsNat b b'` and $a' b' = c$, then `IsNat (a * b) c` |
| `Mathlib.Meta.NormNum.isNat_natSub` | the truncated subtraction of `ℕ` from the values |
| `Mathlib.Meta.NormNum.isRat_add` | if $a = n_a / d_a$, $b = n_b / d_b$, $n_a d_b + n_b d_a = k n_c$ and $d_a d_b = k d_c$, then $a + b = n_c / d_c$ |
| `Mathlib.Meta.NormNum.isRat_inv_pos` | if $a = (n+1)/d$, then $a^{-1} = d/(n+1)$, in a division ring of characteristic zero |
| `Mathlib.Meta.NormNum.isRat_mkRat` | the value of `mkRat a b` from the values of `a` and `b` |
| `Mathlib.Meta.NormNum.isInt_emod` | if $b' q + r = a'$ and $r < b'$, then `IsNat (a % b) r` |
| `Mathlib.Meta.NormNum.isNat_abs_neg` | if `IsInt a (-n)`, then `IsNat |a| n` |

The lemma `Mathlib.Meta.NormNum.isRat_add` shows the method for fractions. The extension computes $n_a d_b + n_b d_a$ and $d_a d_b$, divides both by their greatest common divisor $k$, and passes the two equations to the kernel. The proof is the identity
$$\frac{n_a}{d_a} + \frac{n_b}{d_b} = \frac{n_a d_b + n_b d_a}{d_a d_b} = \frac{k n_c}{k d_c} = \frac{n_c}{d_c}.$$

Each lemma also has a hypothesis `f = HAdd.hAdd` or similar. The library note `LibraryNote.norm_num_lemma_function_equality` explains it: the hypothesis lets the lemma match the operation of the term, with its instances, with no unfolding.

#### Comparisons and equalities

The module `Mathlib.Tactic.NormNum.Ineq` decides $a \le b$ and $a < b$ in ordered rings and fields. The module `Mathlib.Tactic.NormNum.Eq` decides $a = b$. Each comparison has a lemma for `true` and a lemma for `false`.

| Lean name | Statement |
|---|---|
| `Mathlib.Meta.NormNum.isRat_le_true` | if $a = n_a/d_a$, $b = n_b/d_b$ and $n_a d_b \le n_b d_a$ in `ℤ`, then $a \le b$ |
| `Mathlib.Meta.NormNum.isRat_lt_false` | the case where $a < b$ is false |
| `Mathlib.Meta.NormNum.isNat_eq_false` | if the values in `ℕ` differ, then $a \ne b$, in a type of characteristic zero |
| `Mathlib.Meta.NormNum.isRat_eq_false` | the same for fractions, in a division ring of characteristic zero |

The hypothesis of characteristic zero is necessary for the lemmas of `false`. In `ZMod 5` the numerals $2$ and $7$ are equal, so the values in `ℕ` do not decide the equation. In such a type the tactic `reduce_mod_char` proves that $2 = 7$. Section 6 of this chapter explains it.

#### Powers

The module `Mathlib.Tactic.NormNum.Pow` evaluates $a^b$ for a numeral $b$. The lemma `Mathlib.Meta.NormNum.isNat_pow` reduces the power to the power of natural numbers. A naive proof of $a^b = c$ in `ℕ` uses $b$ multiplications. The library proves it by squaring, with the predicate `Mathlib.Meta.NormNum.IsNatPowT`.

| Lean name | Statement |
|---|---|
| `Mathlib.Meta.NormNum.IsNatPowT.bit0` | from $a^b = c$, the value $a^{2b} = c \cdot c$ |
| `Mathlib.Meta.NormNum.IsNatPowT.bit1` | from $a^b = c$, the value $a^{2b+1} = c \cdot (c \cdot a)$ |
| `Mathlib.Meta.NormNum.IsNatPowT.run` | the predicate gives the equation $a^b = c$ |
| `Mathlib.Meta.NormNum.isNat_zpow_neg` | the value of $a^{-n}$ from the value of $(a^n)^{-1}$ |

With these lemmas the proof of $a^b = c$ has about $\log_2 b$ steps. Thus `norm_num` proves `2 ^ 100 = 1267650600228229401496703205376` with seven steps of squaring. For a power modulo $m$, the next section gives a better method.

#### Sums over a finite set

The module `Mathlib.Tactic.NormNum.BigOperators` gives the extensions `Mathlib.Meta.NormNum.evalFinsetSum` and `Mathlib.Meta.NormNum.evalFinsetProd`. They evaluate $\sum_{i \in s} f(i)$ and $\prod_{i \in s} f(i)$ when $s$ is an explicit finite set, such as `Finset.range 10` or `{1, 4, 9}`. The function `Mathlib.Meta.Finset.proveEmptyOrCons` writes $s$ as empty or as `Finset.cons a t`. The lemmas `Mathlib.Meta.Finset.range_succ'` and `Mathlib.Meta.NormNum.Finset.sum_empty` then unfold the sum term by term. The cost is linear in the size of $s$, so a sum over `Finset.range 10000` is slow. For such a sum, a closed form and induction are better.

#### Decimal numbers and the other casts

The module `Mathlib.Tactic.NormNum.OfScientific` evaluates decimal literals such as `(2.5 : ℝ)`. The lemma `Mathlib.Meta.NormNum.isNNRat_ofScientific_of_true` reads the literal $m \cdot 10^{-e}$ as the fraction $m / 10^e$. The module `Mathlib.Tactic.NormNum.Basic` also evaluates the casts from `ℕ` and `ℤ` and the absolute value in `ℕ` of an integer, with lemmas such as `Mathlib.Meta.NormNum.isNat_natCast` and `Mathlib.Meta.NormNum.isNat_natAbs_neg`.

#### How to write an extension

An extension is a term of the structure `Mathlib.Meta.NormNum.NormNumExt`. Its field `Mathlib.Meta.NormNum.NormNumExt.eval` takes a term and returns a `Mathlib.Meta.NormNum.Result` for it. The attribute `norm_num` takes a pattern and adds the extension to the table. The extension for addition has this form:

```lean
@[norm_num _ + _]
def evalAdd : NormNumExt where eval {u α} e := do
  let .app (.app (f : Q($α → $α → $α)) (a : Q($α))) (b : Q($α)) ← whnfR e | failure
  let ra ← derive a
  let rb ← derive b
  -- compute the value from `ra` and `rb`, then apply `isNat_add` and the others
  ...
```

The extension calls `Mathlib.Meta.NormNum.derive` on the parts of the term, then combines the results with a lemma of the table above. If the term has the wrong form, the extension fails, and `norm_num` tries the next extension. The tactic `norm_num1` uses only the extensions, with no `simp` lemmas. It is useful to test a new extension.

#### Common errors

1. A comparison of numerals in a type with no order instance, or with no `CharZero` instance, stays open. The lemmas of `false` need characteristic zero, so `norm_num` cannot prove $2 \ne 7$ in a general ring. Give the instance, or use `decide` in a finite type.
2. A sum over a large `Finset.range` makes a slow proof, because `Mathlib.Meta.NormNum.evalFinsetSum` unfolds each term. Prove a closed form first, for example with `Finset.sum_range_id_mul_two`.
3. A new extension that does not match the instances of the term fails with no message. Use a hypothesis of the form `f = HAdd.hAdd` in the lemma, as the library note says, and test the extension with `norm_num1`.

### Exercises

1. (A) Write the statement of `Mathlib.Meta.NormNum.isNat_mul` for `IsNat 6 6` and `IsNat 7 7`, and give the value $c$.
2. (A) Prove `(3 : ℚ) / 4 + 5 / 6 = 19 / 12` with `norm_num`, and give $k$, $n_c$ and $d_c$ in `Mathlib.Meta.NormNum.isRat_add`.
3. (B) Explain why `norm_num` proves `(2 : ZMod 4) * 2 = 0` only with an extra extension, and name the instance that the lemmas of `false` need.
4. (B) Give the chain of `Mathlib.Meta.NormNum.IsNatPowT.bit0` and `Mathlib.Meta.NormNum.IsNatPowT.bit1` steps for $3^{13}$, from the binary form of $13$.
5. (B) Prove `∑ i ∈ Finset.range 6, i ^ 2 = 55` with `norm_num` and with `decide`, and compare the two proofs.
6. (C) Write an extension with `Mathlib.Meta.NormNum.NormNumExt` for a function `double x = 2 * x` on a semiring, with a lemma of the form of `Mathlib.Meta.NormNum.isNat_mul`.

### Reference

<?reference?>

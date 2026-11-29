---
title: The internals of linarith
kind: api
modules:
  - Mathlib.Tactic.Linarith
  - Mathlib.Tactic.Ineq
  - Mathlib.Tactic.Linarith.Datatypes
  - Mathlib.Tactic.Linarith.Lemmas
  - Mathlib.Tactic.Linarith.Parsing
  - Mathlib.Tactic.Linarith.Preprocessing
  - Mathlib.Tactic.Linarith.NNRealPreprocessor
  - Mathlib.Tactic.Linarith.Oracle.FourierMotzkin
  - Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm
  - Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm.Datatypes
  - Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm.Gauss
  - Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm.PositiveVector
  - Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm.SimplexAlgorithm
  - Mathlib.Tactic.Linarith.Verification
explains:
  E2: [Mathlib.Tactic.Linarith.mul_neg, Mathlib.Tactic.Linarith.add_neg, Mathlib.Tactic.Linarith.without_one_mul, Mathlib.Tactic.Linarith.SimplexAlgorithm.findPositiveVector, Mathlib.Tactic.Linarith.proveFalseByLinarith]
  E1: auto
lower:
  Mathlib.Tactic.Linarith.proveFalseByLinarith: "the meta program that calls the oracle and builds the proof of False from Mathlib.Tactic.Linarith.mkLTZeroProof and Mathlib.Tactic.Linarith.proveEqZeroUsing"
families: []
requires: [V00]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The internals of linarith

### Overview

The first section of this chapter explains what `linarith` proves and why: a certificate is a list of coefficients that are not negative, and the sum of the facts with these coefficients is $0 < 0$. This section opens the tactic and shows the parts that make and check the certificate. There are four stages. A preprocessing stage changes the hypotheses into comparisons with zero over one ordered field. A parsing stage changes each comparison into a linear form over atoms. An oracle finds the coefficients. A verification stage builds the proof term from the coefficients, with `ring` for the last identity.

A user needs these parts in two cases. The first case is a failure: the trace of `linarith` shows the facts after each stage, and the reader must know the stages to read it. The second case is an extension: a new preprocessor or a new oracle plugs into the configuration of the tactic. The module `Mathlib.Tactic.Linarith` imports the whole tactic and has no declarations of its own.

### The library around it

#### Comparisons and their data

The module `Mathlib.Tactic.Ineq` reads a proposition as a comparison. The function `Lean.Expr.ineq?` takes a term of the form $a < b$, $a \le b$ or $a = b$ and returns the kind of the comparison, the type, and the two sides. The kind is a value of the type `Mathlib.Ineq`, with the constructors `Mathlib.Ineq.lt`, `Mathlib.Ineq.le` and `Mathlib.Ineq.eq`. The function `Lean.Expr.ineqOrNotIneq?` also accepts a negation such as $\lnot (a < b)$ and returns a flag that tells if a negation was removed. The order $\mathrm{eq} < \mathrm{le} < \mathrm{lt}$ on the kinds gives `Mathlib.Ineq.max`: the sum of a strict and a weak fact is strict.

The module `Mathlib.Tactic.Linarith.Datatypes` holds the data of the tactic. A `Mathlib.Tactic.Linarith.Linexp` is a sparse linear form: a list of pairs of a variable index and an integer coefficient. The function `Mathlib.Tactic.Linarith.Linexp.zfind` reads the coefficient of one index, with $0$ for an index that is not in the list. A `Mathlib.Tactic.Linarith.Comp` is a comparison $\sum_i c_i x_i \mathrel{R} 0$. Its parts are `Mathlib.Tactic.Linarith.Comp.str`, the kind $R$, and `Mathlib.Tactic.Linarith.Comp.coeffs`, the linear form. The test `Mathlib.Tactic.Linarith.Comp.isContr` is true for the comparison $0 < 0$, the goal of the search.

The same module defines the interfaces of the stages. A `Mathlib.Tactic.Linarith.Preprocessor` changes each hypothesis alone. A `Mathlib.Tactic.Linarith.GlobalPreprocessor` sees the whole list, so it can add new facts. A `Mathlib.Tactic.Linarith.GlobalBranchingPreprocessor` can also split the goal into several goals, each with its own list. A `Mathlib.Tactic.Linarith.CertificateOracle` is a function that takes the list of comparisons and returns a map from the index of a comparison to its coefficient.

#### The lemmas of the proof term

The module `Mathlib.Tactic.Linarith.Lemmas` holds the small lemmas that the proof term uses. They are stated for comparisons with zero, so that each step of the sum keeps the form $t \mathrel{R} 0$.

| Lean name | Statement |
| --- | --- |
| `Mathlib.Tactic.Linarith.sub_nonpos_of_le` | $a \le b \to a - b \le 0$ |
| `Mathlib.Tactic.Linarith.sub_neg_of_lt` | $a < b \to a - b < 0$ |
| `Mathlib.Tactic.Linarith.mul_neg` | $a < 0 \to 0 < b \to b a < 0$ |
| `Mathlib.Tactic.Linarith.mul_nonpos` | $a \le 0 \to 0 < b \to b a \le 0$ |
| `Mathlib.Tactic.Linarith.mul_eq` | $a = 0 \to 0 < b \to b a = 0$ |
| `Mathlib.Tactic.Linarith.add_neg` | $a < 0 \to b < 0 \to a + b < 0$ |
| `Mathlib.Tactic.Linarith.add_nonpos` | $a \le 0 \to b \le 0 \to a + b \le 0$ |
| `Mathlib.Tactic.Linarith.zero_lt_one` | $0 < 1$ |
| `Mathlib.Tactic.Linarith.natCast_nonneg` | $0 \le (n : \alpha)$ for $n \in \mathbb{N}$ |

The proof of `Mathlib.Tactic.Linarith.mul_neg` is one line. From $a < 0$ and $0 < b$, the product of a positive and a negative element of a strict ordered ring is negative, so $b a < 0$. The proof of `Mathlib.Tactic.Linarith.add_neg` is also short: $a + b < 0 + b = b < 0$. These two lemmas and their weak forms are all that the verification stage needs to sum the scaled facts. The lemma `Mathlib.Tactic.Linarith.zero_lt_one` gives the extra fact $-1 < 0$ that handles constants, as the first section explains.

#### Preprocessing

The module `Mathlib.Tactic.Linarith.Preprocessing` holds the standard chain `Mathlib.Tactic.Linarith.defaultPreprocessors`. The function `Mathlib.Tactic.Linarith.preprocess` runs a chain on the list of hypotheses. In order, the chain does these steps.

1. `Mathlib.Tactic.Linarith.filterComparisons` keeps only the hypotheses that are comparisons, or negations of comparisons.
2. `Mathlib.Tactic.Linarith.nnrealToReal` moves facts over `NNReal` to `ℝ`.
3. `Mathlib.Tactic.Linarith.natToInt` moves facts over `ℕ` to `ℤ`, and adds the fact $0 \le (n : \mathbb{Z})$ for each cast atom.
4. `Mathlib.Tactic.Linarith.strengthenStrictInt` changes a strict fact $a < b$ over `ℤ` into $a + 1 \le b$.
5. `Mathlib.Tactic.Linarith.compWithZero` moves each fact into the form $t \mathrel{R} 0$.
6. `Mathlib.Tactic.Linarith.cancelDenoms` multiplies a fact with numeral denominators by a common multiple.

Step 4 makes `linarith` a little stronger over the integers. With it, the facts $0 < x$ and $x < 1$ over `ℤ` become $1 \le x$ and $x + 1 \le 1$, and their sum gives the contradiction. Two more preprocessors are not in the default chain. The preprocessor `Mathlib.Tactic.Linarith.removeNe` splits each hypothesis $a \ne b$ into the two cases $a < b$ and $b < a$, so it is a branching preprocessor, and its cost doubles with each such hypothesis. The preprocessor `Mathlib.Tactic.Linarith.nlinarithExtras` is the extra step of `nlinarith`: for each term $t$ such that $t^2$ or $t \cdot t$ occurs in the input it adds $t^2 \ge 0$, and for each pair of facts $t_1 \mathrel{R_1} 0$, $t_2 \mathrel{R_2} 0$ it adds the fact about $t_1 t_2$. The preprocessor `Mathlib.Tactic.Linarith.splitConjunctions` splits a hypothesis $p \land q$ into two facts.

The lemma `Mathlib.Tactic.Linarith.without_one_mul` states $1 \cdot a = b \to a = b$ in a monoid. Its proof is a rewrite with `one_mul`. The step `Mathlib.Tactic.Linarith.cancelDenoms` uses it: when the common denominator is $1$, the normal form of the cancellation has a factor $1$ in front, and the lemma removes it.

The module `Mathlib.Tactic.Linarith.NNRealPreprocessor` holds the test `Mathlib.Tactic.Linarith.isNNRealProp`, which tells if a proposition is a comparison over `NNReal`. The preprocessor then casts the facts to `ℝ` and adds $0 \le (x : \mathbb{R})$ for each atom.

#### Parsing into linear forms

The module `Mathlib.Tactic.Linarith.Parsing` changes each fact $t \mathrel{R} 0$ into a `Mathlib.Tactic.Linarith.Comp`. It first puts $t$ into a normal form of polynomials. A `Mathlib.Tactic.Linarith.Monom` is a monomial: a finite map from atom indices to exponents. A `Mathlib.Tactic.Linarith.Sum` is a polynomial: a finite map from monomials to coefficients. The function `Mathlib.Tactic.Linarith.linearFormOfAtom` gives an index to a new atom, and keeps the same index for an atom that is equal up to the given transparency. Then each monomial of degree other than one becomes a new variable. So $x y + 2 x \le 0$ becomes $v_1 + 2 v_0 \le 0$, with $v_0 = x$ and $v_1 = x y$. The function `Mathlib.Tactic.Linarith.linearFormsAndMaxVar` does this for the whole list and returns the largest index.

This step explains a common surprise. The parser sees $x y$ and $y x$ as the same monomial, because a monomial is a map. But it sees $x y$ and $x$ as two unrelated variables, so `linarith` knows nothing about the product.

#### The oracles

An oracle solves this problem: find rationals $c_1, \ldots, c_m \ge 0$, with $c_i$ free in sign for an equality, such that $\sum_i c_i t_i$ is the zero form and $c_i > 0$ for some strict fact. The library has two oracles.

The module `Mathlib.Tactic.Linarith.Oracle.FourierMotzkin` holds `Mathlib.Tactic.Linarith.CertificateOracle.fourierMotzkin`. It eliminates the variables one at a time. Each comparison carries its history as a `Mathlib.Tactic.Linarith.PComp`: the comparison, and a `Mathlib.Tactic.Linarith.CompSource` that records which input facts and which multiples make it. The function `Mathlib.Tactic.Linarith.elimAllVarsM` runs the elimination until it finds $0 < 0$. The set `Mathlib.Tactic.Linarith.PComp.effective` records the variables that were eliminated in the history of a comparison. It serves to drop comparisons that are redundant. The method is complete, but the number of comparisons can grow doubly exponentially in the number of variables.

The default oracle is `Mathlib.Tactic.Linarith.CertificateOracle.simplexAlgorithmSparse`, in the module `Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm`. The variant `Mathlib.Tactic.Linarith.CertificateOracle.simplexAlgorithmDense` uses dense matrices. The class `Mathlib.Tactic.Linarith.SimplexAlgorithm.UsableInSimplexAlgorithm`, in the module of the same name with suffix `Datatypes`, is the interface of a matrix type, and it has the instances for `Mathlib.Tactic.Linarith.SimplexAlgorithm.SparseMatrix` and `Mathlib.Tactic.Linarith.SimplexAlgorithm.DenseMatrix`.

Write the facts as the columns of a matrix $A$ with one row for each variable and one row for the constant. Then a certificate is a vector $v \ge 0$ with $A v = 0$ and $v_i > 0$ for some strict index $i$. The function `Mathlib.Tactic.Linarith.SimplexAlgorithm.findPositiveVector` finds such a vector. The function `Mathlib.Tactic.Linarith.SimplexAlgorithm.stateLP` states the linear program. It adds a bound $v_1 + \cdots + v_m \le 1$ with a slack variable, and it asks to make the sum of the strict coordinates as large as possible. A certificate exists if and only if the optimum of this program is positive. Proof sketch: a certificate scaled to satisfy the bound gives a positive value. Conversely, a point with a positive value has some strict coordinate positive, and it satisfies $A v = 0$ and $v \ge 0$, so it is a certificate. Because the condition $A v = 0$ is homogeneous, the bound changes nothing but the scale.

The module `Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm.Gauss` finds a first basic feasible solution with `Mathlib.Tactic.Linarith.SimplexAlgorithm.Gauss.getTableau`, by Gaussian elimination. The result is a `Mathlib.Tactic.Linarith.SimplexAlgorithm.Tableau`. The module `Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm.SimplexAlgorithm` holds the main loop `Mathlib.Tactic.Linarith.SimplexAlgorithm.runSimplexAlgorithm`. Each step picks a variable to enter the basis with `Mathlib.Tactic.Linarith.SimplexAlgorithm.chooseEnteringVar`, a variable to leave with `Mathlib.Tactic.Linarith.SimplexAlgorithm.chooseExitingVar`, and changes the tableau with `Mathlib.Tactic.Linarith.SimplexAlgorithm.doPivotOperation`. The rule of choice is the rule of Bland, so the loop does not cycle. All arithmetic is exact, over `ℚ`.

#### Verification

The module `Mathlib.Tactic.Linarith.Verification` makes the proof term. The function `Mathlib.Tactic.Linarith.proveFalseByLinarith` runs the whole chain on one list of facts. With the coefficients, `Mathlib.Tactic.Linarith.mkLTZeroProof` builds a proof of $\sum_i c_i t_i \mathrel{R} 0$ from the facts, with `Mathlib.Tactic.Linarith.mul_neg` and its relatives for each scaled fact, and `Mathlib.Tactic.Linarith.add_neg` and its relatives for each sum. The function `Mathlib.Tactic.Linarith.addIneq` gives the name of the right addition lemma for two kinds, and the kind of the result. Then `Mathlib.Tactic.Linarith.proveEqZeroUsing` proves $\sum_i c_i t_i = 0$ with `ring`. The two proofs together give $0 < 0$.

**Lemma.** Let $t_1, \dots, t_k$ be terms of an ordered field with facts $t_i \mathrel{R_i} 0$, where each $R_i$ is $<$, $\le$ or $=$. Let $m_1, \dots, m_k \ge 0$ be natural numbers with $\sum_i m_i t_i = 0$ as an identity of polynomials, and with $m_i > 0$ for some $i$ with $R_i$ strict. Then the facts are contradictory.

*Proof.* Each $m_i t_i$ is $\le 0$, and it is $< 0$ for the strict index with $m_i > 0$. So the sum $\sum_i m_i t_i$ is $< 0$. But the sum is $0$, and $0 < 0$ is false. $\square$

The function `Mathlib.Tactic.Linarith.proveFalseByLinarith` builds this proof. It first adds the fact $-1 < 0$ and the negations of the equalities to the list, so that the oracle can use them. It then asks the oracle for the coefficients $m_i$, and it proves the identity with the discharger, which is usually `ring`.

The coefficients are natural numbers at this stage. The oracle returns rationals, and the tactic multiplies them by a common denominator. So the proof term uses only `Mathlib.Tactic.Linarith.mul_neg` with a numeral factor $b > 0$, and the side condition $0 < b$ is a `norm_num` goal.

#### Common errors

1. The goal has a product of two atoms, and the hypotheses bound each atom. The parser makes the product a new variable, so `linarith` fails. Give the product bound as a term, or use `nlinarith`.
2. A hypothesis $a \ne b$ is in the context, and the proof needs a case split on it. The default chain drops it. Set the option `splitNe := true` in the configuration, which puts `Mathlib.Tactic.Linarith.removeNe` in the chain, or split by hand with `lt_or_gt_of_ne`.
3. Two atoms differ only in an instance or a hidden coercion. The parser sees them as two variables at the default transparency. Normalize them first with `push_cast` or `simp only`, so that they become one atom.

### Exercises

1. (A) Write the facts of the goal $x < 1 \to 0 < x \to \text{False}$ over `ℤ` after `Mathlib.Tactic.Linarith.strengthenStrictInt`, and give a certificate.
2. (A) Prove `Mathlib.Tactic.Linarith.add_nonpos` from `add_le_add` in one line.
3. (B) Show that the linear program of `Mathlib.Tactic.Linarith.SimplexAlgorithm.stateLP` has a positive optimum if and only if the facts have a certificate.
4. (B) Give the linear forms that `Mathlib.Tactic.Linarith.linearFormsAndMaxVar` makes for the facts $x y \le 1$, $y x \ge 2$, and explain why `linarith` proves False from them.
5. (C) Give a family of $n$ facts in $k$ variables for which the elimination of Fourier and Motzkin makes more than $2^{2^{k/2}}$ comparisons when no redundant comparison is dropped.

### Reference

<?reference?>

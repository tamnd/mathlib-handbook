---
title: abel, algebra, cancel_denoms and compute_degree
kind: api
modules:
  - Mathlib.Tactic.Abel
  - Mathlib.Tactic.AddGroup
  - Mathlib.Tactic.Algebra.AlgebraNF
  - Mathlib.Tactic.Algebra.Basic
  - Mathlib.Tactic.Algebra.Lemmas
  - Mathlib.Tactic.Algebraize
  - Mathlib.Tactic.CancelDenoms
  - Mathlib.Tactic.CancelDenoms.Core
  - Mathlib.Tactic.ComputeDegree
explains:
  E2: [Mathlib.Tactic.Abel.term_eq, Mathlib.Tactic.Abel.termg_eq, Mathlib.Tactic.Abel.term_add_term, Mathlib.Tactic.AddGroup.addGroup, Mathlib.Tactic.Algebra.add_algebraMap, Mathlib.Tactic.Algebraize.addAlgebraInstanceFromRingHom, Mathlib.Tactic.CancelDenoms.cancel_factors_lt, Mathlib.Tactic.CancelDenoms.add_subst, Mathlib.Tactic.ComputeDegree.coeff_mul_add_of_le_natDegree_of_eq_ite, "Mathlib.Tactic.ComputeDegree.natDegree_eq_of_le_of_coeff_ne_zero'"]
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

## abel, algebra, cancel_denoms and compute_degree

### Overview

Section 1 of this chapter proves that `ring` decides the identities of commutative rings, because two polynomials are equal as functions on all commutative rings exactly when they have the same normal form. The same method works for other algebraic structures. This section describes the tactics of Mathlib that apply it to additive commutative groups (`abel`), to additive groups that are not commutative (`add_group`) and to commutative algebras over a ring (`algebra`). Each tactic has a normal form, a procedure that computes it, and a list of small lemmas that justify each step of the procedure.

The section also describes three tactics that prepare a goal for the tactics of normal forms. The tactic `cancel_denoms` multiplies an equation or an inequality by a common denominator. The tactic `algebraize` turns ring homomorphisms into `Algebra` instances, so that the algebra library applies. The tactics `compute_degree` and `monicity` prove statements about the degree and the leading coefficient of an explicit polynomial. The reader needs Section 1 for the normal form of `ring`, and Section 2 for the side conditions of `field_simp`.

### The library around it

#### The normal form of abel

The module `Mathlib.Tactic.Abel` defines `abel`. Its normal form is a sum $n_1 \cdot x_1 + (n_2 \cdot x_2 + (\dots + (n_k \cdot x_k + 0)))$, where $x_1, \dots, x_k$ are the atoms in a fixed order and each coefficient $n_i$ is not zero. An atom is a subterm that is not a sum, a negation, a difference or a scalar multiple by a numeral. In an additive commutative monoid the coefficients are natural numbers, and in an additive commutative group they are integers. The two cases have two functions: `Mathlib.Tactic.Abel.term` for the monoid case and `Mathlib.Tactic.Abel.termg` for the group case. They are only names for a sum, as the two lemmas `Mathlib.Tactic.Abel.term_eq` and `Mathlib.Tactic.Abel.termg_eq` state: `term n x a = n • x + a` and `termg n x a = n • x + a`.

The data type `Mathlib.Tactic.Abel.NormalExpr` holds a normal form inside the tactic, with the two constructors `Mathlib.Tactic.Abel.NormalExpr.zero` and `Mathlib.Tactic.Abel.NormalExpr.nterm`. The function `Mathlib.Tactic.Abel.eval` reads an expression from the bottom up. It calls `Mathlib.Tactic.Abel.evalAdd` for a sum, `Mathlib.Tactic.Abel.evalNeg` for a negation and `Mathlib.Tactic.Abel.evalSMul` for a scalar multiple. Each step of the evaluation comes with a lemma, and the lemmas have a fixed naming pattern: the name without `g` is for a monoid, and the name with `g` is for a group.

| Lean name | Statement |
| --- | --- |
| `Mathlib.Tactic.Abel.term_add_term` | if $n_1 + n_2 = n'$ and $a_1 + a_2 = a'$, then $(n_1 x + a_1) + (n_2 x + a_2) = n' x + a'$ |
| `Mathlib.Tactic.Abel.term_add_const` | if $a + k = a'$, then $(n x + a) + k = n x + a'$ |
| `Mathlib.Tactic.Abel.const_add_term` | if $k + a = a'$, then $k + (n x + a) = n x + a'$ |
| `Mathlib.Tactic.Abel.zero_term` | $0 \cdot x + a = a$ |
| `Mathlib.Tactic.Abel.term_atom` | $x = 1 \cdot x + 0$ |
| `Mathlib.Tactic.Abel.term_neg` | if $-n = n'$ and $-a = a'$, then $-(n x + a) = n' x + a'$ |
| `Mathlib.Tactic.Abel.term_smul` | if $c n = n'$ and $c a = a'$, then $c (n x + a) = n' x + a'$ |
| `Mathlib.Tactic.Abel.unfold_sub` | if $a + (-b) = c$, then $a - b = c$ |

The lemma `Mathlib.Tactic.Abel.term_neg` exists only for groups, and it is stated with `termg`. The other rows have a group version with the same name and a final letter g, such as `Mathlib.Tactic.Abel.term_add_termg` and `Mathlib.Tactic.Abel.term_smulg`. The lemma `Mathlib.Tactic.Abel.term_add_term` is the step that collects two terms with the same atom. Its proof is one line: $(n_1 x + a_1) + (n_2 x + a_2) = (n_1 + n_2) x + (a_1 + a_2)$ by commutativity, associativity and the rule $(n_1 + n_2) x = n_1 x + n_2 x$.

**Theorem.** Let $s$ and $t$ be terms built from the atoms $x_1, \dots, x_k$ with $0$, $+$, $-$ and integer multiples. Then $s = t$ holds in every additive commutative group if and only if $s$ and $t$ have the same normal form.

*Proof.* Each lemma of the table is an identity of commutative groups, so a term and its normal form have the same value in each group. So the same normal form gives the identity. Conversely, assume that the normal forms differ at the coefficient of $x_i$. Take the group $\mathbb{Z}^k$ and give $x_j$ the value $e_j$, the $j$-th basis vector. The value of a normal form is its vector of coefficients. So $s$ and $t$ have different values, and the identity fails in $\mathbb{Z}^k$. For monoids the same proof works with $\mathbb{N}^k$. $\square$

There are three forms of the tactic. The tactic `abel1` closes an equality and fails on any other goal. The tactic `abel_nf` rewrites each group expression into the normal form, in the goal or in a hypothesis with `abel_nf at h`. Its options are in `Mathlib.Tactic.Abel.AbelNF.Config`, with the mode `Mathlib.Tactic.Abel.AbelMode`: the mode `term` gives a readable sum, and the mode `raw` shows the internal form with the two functions above. The tactic `abel` tries `abel1`, and when that fails it runs `abel_nf` and suggests `abel_nf` in a message. All three also work in `conv` mode. The forms with `!` use a stronger reducibility to find equal atoms. The tactic warns that these forms and the option `red` will be deprecated, so a new proof should not use them.

#### add_group for groups that are not commutative

The module `Mathlib.Tactic.AddGroup` defines `add_group`, the additive form of the tactic `group`. Its syntax is `Mathlib.Tactic.AddGroup.addGroup`. It uses only the axioms of a group, so it works in a group where $a + b \neq b + a$. The simplifier writes each term as a sum of integer multiples $n_1 \cdot a_1 + \dots + n_k \cdot a_k$, where the order of the atoms is kept. Then `ring_nf` simplifies the integer coefficients. When a coefficient becomes $0$, the term goes away, and two neighbours with the same atom can now merge. So the tactic repeats the two steps until nothing changes. It closes an equality whose two sides have the same result, and with `add_group at h` it normalizes a hypothesis.

#### algebra for commutative algebras

The modules `Mathlib.Tactic.Algebra.Basic`, `Mathlib.Tactic.Algebra.Lemmas` and `Mathlib.Tactic.Algebra.AlgebraNF` hold the tactic `algebra` (`Mathlib.Tactic.Algebra.algebra`). Its goal is an equality in a commutative $R$-algebra $A$ that uses the ring operations of $A$, the scalar product by $R$, and the structure map $R \to A$. The normal form is a polynomial in the atoms of $A$ with coefficients in $R$, and each coefficient is itself a normal form of `ring` in $R$. The types `Mathlib.Tactic.Algebra.ExSum`, `Mathlib.Tactic.Algebra.ExProd` and `Mathlib.Tactic.Algebra.ExBase` hold the normal forms.

The scalar ring $R$ is found from the goal. The function `Mathlib.Tactic.Algebra.inferBase` collects the rings that act on $A$ by a scalar product or by the structure map, and `Mathlib.Tactic.Algebra.pickLargerRing` keeps the larger of two rings, the one that is an algebra over the other. With the syntax `algebra with R` (`Mathlib.Tactic.Algebra.algebraWith`) the user gives $R$. Before the evaluation, `Mathlib.Tactic.Algebra.preprocess` writes the casts of natural numbers and integers with the structure map, by `Mathlib.Tactic.Algebra.Nat.cast_eq_algebraMap` and `Mathlib.Tactic.Algebra.Int.cast_eq_algebraMap`.

The lemmas of `Mathlib.Tactic.Algebra.Lemmas` move a computation from $A$ down to $R$. Their pattern is: a hypothesis about elements of $R$ gives the same fact about their images in $A$. For example, `Mathlib.Tactic.Algebra.add_algebraMap` says that if $r + s = t$ in $R$, then the images satisfy $\varphi(r) + \varphi(s) = \varphi(t)$, where $\varphi : R \to A$ is the structure map. Its proof is the additivity of $\varphi$. The lemmas `Mathlib.Tactic.Algebra.neg_algebraMap`, `Mathlib.Tactic.Algebra.inv_algebraMap` and `Mathlib.Tactic.Algebra.pow_algebraMap` do the same for $-$, ${}^{-1}$ and powers. The module `Mathlib.Tactic.Algebra.AlgebraNF` holds the functions `Mathlib.Tactic.Algebra.evalExpr`, `Mathlib.Tactic.Algebra.cleanupConsts` and `Mathlib.Tactic.Algebra.cleanupSMul`, which make the output of a normalization readable. At this commit only the tactic `polynomial_nf` uses them.

#### algebraize

The module `Mathlib.Tactic.Algebraize` defines `algebraize`. Many theorems of commutative algebra are stated for algebras, but a proof often has ring homomorphisms. For ring homomorphisms $f : A \to B$ and $g : B \to C$, the call `algebraize [f, g]` adds the instances `Algebra A B` and `Algebra B C` with the structure maps $f$ and $g$, by `RingHom.toAlgebra`. This step is `Mathlib.Tactic.Algebraize.addAlgebraInstanceFromRingHom`. For a composition, as in `algebraize [g.comp f]`, the function `Mathlib.Tactic.Algebraize.addIsScalarTowerInstanceFromRingHomComp` also adds the instance `IsScalarTower A B C`. Then `Mathlib.Tactic.Algebraize.addProperties` reads the hypotheses about $f$ and adds the matching properties of the algebra. For example, from `hf : f.FiniteType` it adds `Algebra.FiniteType A B`. A property of ring homomorphisms gets this behaviour from the attribute `algebraize` (`Lean.Attr.algebraizeAttr`). By default the attribute sends a property with the name `RingHom.FiniteType` to the property with the same last part, `Algebra.FiniteType`. An argument of the attribute names a different target. The option `properties` of `Mathlib.Tactic.Algebraize.Config` turns off the last step, and `algebraize_only` is the short form of this.

#### cancel_denoms

The modules `Mathlib.Tactic.CancelDenoms` and `Mathlib.Tactic.CancelDenoms.Core` define `cancel_denoms` (`Mathlib.Tactic.cancelDenoms`). It clears the numerals in the denominators of an equation, an inequality or a disequality in an ordered field. From `h : a / 5 + b / 4 < c` the call `cancel_denoms at h` gives `h : 4 * a + 5 * b < 20 * c`. The function `Mathlib.Tactic.CancelDenoms.findCancelFactor` finds a number $n$ that clears all the denominators of a term, and `Mathlib.Tactic.CancelDenoms.derive` proves $n \cdot e = e'$, where $e'$ has no division. The proof follows the structure of $e$, with one lemma for each operation:

| Lean name | Statement |
| --- | --- |
| `Mathlib.Tactic.CancelDenoms.add_subst` | if $n e_1 = t_1$ and $n e_2 = t_2$, then $n (e_1 + e_2) = t_1 + t_2$ |
| `Mathlib.Tactic.CancelDenoms.sub_subst` | if $n e_1 = t_1$ and $n e_2 = t_2$, then $n (e_1 - e_2) = t_1 - t_2$ |
| `Mathlib.Tactic.CancelDenoms.mul_subst` | if $n_1 e_1 = t_1$, $n_2 e_2 = t_2$ and $n_1 n_2 = k$, then $k (e_1 e_2) = t_1 t_2$ |
| `Mathlib.Tactic.CancelDenoms.div_subst` | if $n_1 e_1 = t_1$, $n_2 / e_2 = 1$ and $n_1 n_2 = k$, then $k (e_1 / e_2) = t_1$ |
| `Mathlib.Tactic.CancelDenoms.neg_subst` | if $n e = t$, then $n (-e) = -t$ |

Each proof is one line. The final step compares the two sides. The lemma `Mathlib.Tactic.CancelDenoms.cancel_factors_lt` says: if $d_a a = a'$ and $d_b b = b'$ with $d_a, d_b > 0$, and $g > 0$, then $a < b$ is equal to $\frac{1}{g} (d_b a') < \frac{1}{g} (d_a b')$. The proof multiplies $a < b$ by the positive number $d_a d_b / g$. The lemmas `Mathlib.Tactic.CancelDenoms.cancel_factors_le`, `Mathlib.Tactic.CancelDenoms.cancel_factors_eq` and `Mathlib.Tactic.CancelDenoms.cancel_factors_ne` do the same for $\leq$, $=$ and $\neq$, and the equality forms need only $d_a, d_b, g \neq 0$. The preprocessing of `linarith` uses the same procedure, in `Mathlib.Tactic.Linarith.cancelDenoms`, so `linarith` accepts hypotheses with numerical denominators.

#### compute_degree and monicity

The module `Mathlib.Tactic.ComputeDegree` defines `compute_degree` (`Mathlib.Tactic.ComputeDegree.computeDegree`) and `monicity` (`Mathlib.Tactic.ComputeDegree.monicityMacro`). The goal of `compute_degree` is `natDegree f = d`, `degree f = d`, an upper bound `natDegree f ≤ d` or `degree f ≤ d`, or `coeff f d = r` with $d$ the degree of $f$, for an explicit polynomial $f$. The tactic uses two facts about degrees:

$$\deg(f g) \leq \deg f + \deg g, \qquad [x^{m + n}](f g) = [x^m] f \cdot [x^n] g \text{ when } \deg f \leq m, \ \deg g \leq n.$$

The second fact is `Mathlib.Tactic.ComputeDegree.coeff_mul_add_of_le_natDegree_of_eq_ite`: if `natDegree f ≤ df`, `natDegree g ≤ dg`, the coefficients of $f$ and $g$ at $d_f$ and $d_g$ are $a$ and $b$, and $d_f + d_g \leq d$, then the coefficient of $f g$ at $d$ is $a b$ if $d = d_f + d_g$ and $0$ otherwise. Its proof: a product of two monomials of degrees $i \leq d_f$ and $j \leq d_g$ has degree $d$ only when $i = d_f$ and $j = d_g$. The lemma `Mathlib.Tactic.ComputeDegree.coeff_pow_of_natDegree_le_of_eq_ite'` is the same statement for a power, and `Mathlib.Tactic.ComputeDegree.coeff_add_of_eq` for a sum.

To prove `natDegree f = d`, the tactic applies `Mathlib.Tactic.ComputeDegree.natDegree_eq_of_le_of_coeff_ne_zero'`: if `natDegree f ≤ m`, the coefficient of $f$ at $o$ is $c \neq 0$, and $m = o = d$, then `natDegree f = d`. It proves the bound by the first fact, it computes $c$ by the second fact, and it leaves the goals $c \neq 0$, $m = d$ and $o = d$. Then `norm_num` tries to close them. The form `compute_degree!` also runs `norm_num` and `assumption` on the goals that are left. The tactic `monicity` proves `Polynomial.Monic` goals from the same computation: the degree is $d$ and the coefficient at $d$ is $1$.

#### Common errors

1. `abel` treats each term that is not a sum or a multiple as an atom. It does not use a hypothesis $x = y$, and it does not multiply out a product $a \cdot (b + c)$ in a ring. Rewrite with the hypothesis first, or use `ring` in a ring and `module` for scalars from a ring.
2. `cancel_denoms` clears only numerals. A denominator such as $x$ or $x + 1$ stays, because the tactic cannot prove that it is positive or not zero. Use `field_simp` for such a denominator.
3. `compute_degree` can leave a goal $c \neq 0$ that is false, for example when the coefficient is $0$ in characteristic $2$. Such a goal means that the given degree is wrong for this ring, not that the tactic is weak.

### Exercises

1. (A) Write the normal form of `abel` for $3 \cdot a - (b - 2 \cdot a) + b$ in an additive commutative group, and say which lemmas of the table compute it.
2. (A) Use `cancel_denoms` to turn $x / 3 + y / 6 \leq 1$ into an inequality with no division, and give the factor $n$ that it uses.
3. (B) Prove the lemma `Mathlib.Tactic.Abel.term_add_term` in an additive commutative monoid with `simp` and `add_smul`, and explain why `abel` needs it in the form with the hypotheses $n_1 + n_2 = n'$ and $a_1 + a_2 = a'$.
4. (B) Give an identity that `add_group` proves and `abel` does not, and an identity of commutative groups that `abel` proves and `add_group` does not.
5. (B) Let $f, g$ be polynomials with `natDegree f ≤ 2` and `natDegree g ≤ 3`. Use `Mathlib.Tactic.ComputeDegree.coeff_mul_add_of_le_natDegree_of_eq_ite` to find the coefficient of $f g$ at $5$, and explain why `compute_degree` leaves a goal $a b \neq 0$.
6. (C) Prove the completeness half of the theorem on `abel` for monoids: if two normal forms differ, then they have different values in $\mathbb{N}^k$. Explain where the proof uses that each coefficient of a normal form is not zero.

### Reference

<?reference?>

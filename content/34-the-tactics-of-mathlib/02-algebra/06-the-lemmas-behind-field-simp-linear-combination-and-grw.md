---
title: The lemmas behind field_simp, linear_combination and grw
kind: api
modules:
  - Mathlib.Tactic.FieldSimp
  - Mathlib.Tactic.FieldSimp.Attr
  - Mathlib.Tactic.FieldSimp.Lemmas
  - Mathlib.Tactic.Field
  - Mathlib.Tactic.LinearCombination.Lemmas
  - Mathlib.Tactic.GCongr
  - Mathlib.Tactic.GCongr.CoreAttrs
  - Mathlib.Tactic.GCongr.ForwardAttr
  - Mathlib.Tactic.GRewrite
  - Mathlib.Tactic.GRewrite.Core
  - Mathlib.Tactic.GRewrite.Elab
  - Mathlib.Tactic.Group
explains:
  E2: [Mathlib.Tactic.FieldSimp.zpow'_add, Mathlib.Tactic.FieldSimp.subst_add, Mathlib.Tactic.FieldSimp.le_eq_cancel_le, Mathlib.Tactic.LinearCombination.le_of_le, Mathlib.Tactic.GCongr.and_mono]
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

## The lemmas behind field_simp, linear_combination and grw

### Overview

Section 2 of this chapter shows how to use `field_simp` and `gcongr`, and Section 1 shows `linear_combination`. This section opens the modules that hold their implementation. It gives the normal form that `field_simp` computes and the lemmas that justify each step of it, the small lemmas that let `linear_combination` add and scale inequalities, and the tactic `grw`, which rewrites with an inequality through the rules of `gcongr`. It also gives the tactics `field` and `group`, which are short programs built on these parts.

A reader needs this material to predict the output of `field_simp`, to read a goal that `linear_combination` leaves, and to know when `grw` can rewrite with $a \le b$ in a goal.

### The library around it

#### The exponent function of field_simp

The module `Mathlib.Tactic.FieldSimp.Lemmas` starts with a variant of integer powers. In a group with zero, `Mathlib.Tactic.FieldSimp.zpow'` is

$$\mathrm{zpow'}(a, n) = \begin{cases} 0 & \text{if } a = 0 \text{ and } n = 0, \\ a^n & \text{else.} \end{cases}$$

The usual power has $0^0 = 1$, so $0^{1 + (-1)} = 1$ but $0^1 \cdot 0^{-1} = 0$. The law $a^{m+n} = a^m a^n$ fails at $a = 0$, and `zpow_add₀` needs the hypothesis $a \ne 0$. With $\mathrm{zpow'}$ the law holds with no hypothesis. This is `Mathlib.Tactic.FieldSimp.zpow'_add`. Proof: if $a \ne 0$, both sides are usual powers, and the law is `zpow_add₀`. If $a = 0$, the left side is $0$ in all cases. On the right, if $m = 0$ and $n = 0$ both factors are $0$, and else at least one factor is a power $0^k$ with $k \ne 0$, which is $0$ (the inverse of $0$ is $0$). So the right side is $0$ too.

The rest of the family follows the same pattern.

| Lean name | Statement |
| --- | --- |
| `Mathlib.Tactic.FieldSimp.zpow'_add` | $\mathrm{zpow'}(a, m + n) = \mathrm{zpow'}(a, m)\, \mathrm{zpow'}(a, n)$ |
| `Mathlib.Tactic.FieldSimp.zpow'_mul` | $\mathrm{zpow'}(a, m n) = \mathrm{zpow'}(\mathrm{zpow'}(a, m), n)$ |
| `Mathlib.Tactic.FieldSimp.zpow'_neg` | $\mathrm{zpow'}(a, -n) = \mathrm{zpow'}(a, n)^{-1}$ |
| `Mathlib.Tactic.FieldSimp.zpow'_one` | $\mathrm{zpow'}(a, 1) = a$ |
| `Mathlib.Tactic.FieldSimp.zpow'_zero_eq_div` | $\mathrm{zpow'}(a, 0) = a / a$ |
| `Mathlib.Tactic.FieldSimp.zpow'_zero_of_ne_zero` | $a \ne 0 \to \mathrm{zpow'}(a, 0) = 1$ |
| `Mathlib.Tactic.FieldSimp.zpow'_of_ne_zero_left` | $a \ne 0 \to \mathrm{zpow'}(a, n) = a^n$ |
| `Mathlib.Tactic.FieldSimp.zpow'_eq_zero_iff` | $\mathrm{zpow'}(a, n) = 0 \leftrightarrow a = 0$ |
| `Mathlib.Tactic.FieldSimp.mul_zpow'` | $\mathrm{zpow'}(a b, n) = \mathrm{zpow'}(a, n)\, \mathrm{zpow'}(b, n)$, in a commutative group with zero |

The value $\mathrm{zpow'}(a, 0) = a / a$ is the point of the definition: it is $1$ when $a \ne 0$ and $0$ when $a = 0$. So the term $x / x$ is the atom $x$ with exponent $0$, and the tactic keeps it until it can prove $x \ne 0$.

#### The normal form

The type `Mathlib.Tactic.FieldSimp.NF` of the same module is a list of pairs $(r_i, x_i)$ of an integer and an element. Its value `Mathlib.Tactic.FieldSimp.NF.eval` is the product $\prod_i \mathrm{zpow'}(x_i, r_i)$. The lemma `Mathlib.Tactic.FieldSimp.NF.eval_cons` gives the value of a list with one more pair. So a normal form is a monomial $x_1^{r_1} \cdots x_k^{r_k}$ with integer exponents over distinct atoms. The meta-level version is `Mathlib.Tactic.FieldSimp.qNF`, in the module `Mathlib.Tactic.FieldSimp`, and `Mathlib.Tactic.FieldSimp.qNF.toNF` sends it to a term of type `NF`. The operations `Mathlib.Tactic.FieldSimp.qNF.mul` and `Mathlib.Tactic.FieldSimp.qNF.div` merge two lists and add or subtract the exponents.

Each operation has a lemma of the form "if $x_1 = \mathrm{eval}(l_1)$ and $x_2 = \mathrm{eval}(l_2)$ and the operation on the values gives $\mathrm{eval}(l)$, then the operation on $x_1, x_2$ gives $\mathrm{eval}(l)$". These are `Mathlib.Tactic.FieldSimp.NF.mul_eq_eval`, `Mathlib.Tactic.FieldSimp.NF.div_eq_eval`, `Mathlib.Tactic.FieldSimp.NF.inv_eq_eval`, `Mathlib.Tactic.FieldSimp.NF.pow_eq_eval` and `Mathlib.Tactic.FieldSimp.NF.zpow_eq_eval`. The base cases are `Mathlib.Tactic.FieldSimp.NF.atom_eq_eval` and `Mathlib.Tactic.FieldSimp.NF.one_eq_eval`. A sign is kept apart, as a value of `Mathlib.Tactic.FieldSimp.Sign` with the constructors `plus` and `minus`.

A sum is not a monomial. For $x_1 + x_2$ the tactic computes the greatest common factor $a$ of the two normal forms with `Mathlib.Tactic.FieldSimp.qNF.gcd`, the exponent of each atom being the least of its two exponents. Then it uses `Mathlib.Tactic.FieldSimp.subst_add`: if $x_1 = a X_1$, $x_2 = a X_2$, $X_1 + X_2 = Y$ and $a Y = y$, then $x_1 + x_2 = y$. The proof is the distributive law: $x_1 + x_2 = a X_1 + a X_2 = a (X_1 + X_2) = a Y = y$. The lemma `Mathlib.Tactic.FieldSimp.subst_sub` is the same for a difference. For example, $1/x + 1/y$ has the factor $x^{-1} y^{-1}$, and it becomes $x^{-1} y^{-1} (y + x)$. So the normal form of a sum is a monomial times a polynomial with no denominators.

#### Equalities and inequalities

The main function `Mathlib.Tactic.FieldSimp.normalize` computes the normal form of a term. The functions `Mathlib.Tactic.FieldSimp.reduceExpr` and `Mathlib.Tactic.FieldSimp.reduceProp` apply it to a term and to a proposition. On a proposition $e_1 \mathrel{R} e_2$, the tactic writes $e_1 = L f_1$ and $e_2 = L f_2$, where $L$ is the common factor that holds the denominators. Then it removes $L$.

For an inequality this needs $0 < L$. The lemma is `Mathlib.Tactic.FieldSimp.le_eq_cancel_le`: if $e_1 = L f_1$, $e_2 = L f_2$ and $0 < L$, then the propositions $e_1 \le e_2$ and $f_1 \le f_2$ are equal. Proof: if $f_1 \le f_2$, multiply by $L \ge 0$ to get $L f_1 \le L f_2$. Conversely, from $L f_1 \le L f_2$ and $0 < L$, the order reflects the product, so $f_1 \le f_2$. The two directions use the classes `PosMulMono` and `PosMulReflectLE` that the statement assumes. The lemma `Mathlib.Tactic.FieldSimp.lt_eq_cancel_lt` is the strict version. For an equality, $L \ne 0$ suffices. The type `Mathlib.Tactic.FieldSimp.DenomCondition`, with the constructors `none`, `nonzero` and `positive`, records which condition a step needs. The lemmas `Mathlib.Tactic.FieldSimp.NF.cons_ne_zero` and `Mathlib.Tactic.FieldSimp.NF.cons_pos` prove the condition for a normal form from the conditions on its atoms.

These reductions are the simprocs `fieldEq`, `fieldLe` and `fieldLt`, and the simproc `Mathlib.Tactic.FieldSimp.proc` for terms. The module `Mathlib.Tactic.FieldSimp.Attr` holds `fieldSimpExt`, the simproc set of `field_simp`. The function `Mathlib.Tactic.FieldSimp.parseDischarger` reads the discharger of the call, with the default discharger of Section 2 when there is none. The module `Mathlib.Tactic.Field` defines the tactic `field`, which runs `field_simp` and then `ring`. It closes an equality that holds in each field where the denominators are not zero.

#### The lemmas of linear_combination

The tactic `linear_combination` also proves inequalities. The call `linear_combination 2 * h₁ + h₂` with $h_1 : a_1 \le b_1$ and $h_2 : a_2 = b_2$ builds a proof of $2 a_1 + a_2 \le 2 b_1 + b_2$ and then compares it with the goal. The module `Mathlib.Tactic.LinearCombination.Lemmas` holds the steps.

| Lean name | Statement |
| --- | --- |
| `Mathlib.Tactic.LinearCombination.add_eq_eq` | $a_1 = b_1 \to a_2 = b_2 \to a_1 + a_2 = b_1 + b_2$ |
| `Mathlib.Tactic.LinearCombination.add_le_eq` | $a_1 \le b_1 \to a_2 = b_2 \to a_1 + a_2 \le b_1 + b_2$ |
| `Mathlib.Tactic.LinearCombination.add_lt_eq` | $a_1 < b_1 \to a_2 = b_2 \to a_1 + a_2 < b_1 + b_2$ |
| `Mathlib.Tactic.LinearCombination.mul_eq_const` | $a = b \to a c = b c$ |
| `Mathlib.Tactic.LinearCombination.mul_const_le` | $b \le c \to 0 \le a \to a b \le a c$ |
| `Mathlib.Tactic.LinearCombination.mul_const_lt_weak` | $b < c \to 0 \le a \to a b \le a c$ |
| `Mathlib.Tactic.LinearCombination.div_le_const` | $b \le c \to 0 \le a \to b / a \le c / a$ |
| `Mathlib.Tactic.LinearCombination.smul_const_le` | $b \le c \to 0 \le s \to s \cdot b \le s \cdot c$ in a module |
| `Mathlib.Tactic.LinearCombination.le_rearrange` | $a - b \le 0 \to a \le b$ |
| `Mathlib.Tactic.LinearCombination.le_of_le` | $a \le b \to a' + b \le b' + a \to a' \le b'$ |

The names follow a pattern. In `add_X_Y`, the letters give the relations of the two summands. In `mul_const_X` the constant is on the left, and in `mul_X_const` it is on the right. A coefficient of an inequality must be not negative, and `positivity` proves the side goal $0 \le a$. When `positivity` proves only $0 \le a$ for a strict fact, the tactic uses a `weak` lemma, and the result is not strict. The type `Mathlib.Ineq.WithStrictness` records this, with the constructors `eq`, `le` and `lt`, and the functions `Mathlib.Ineq.addRelRelData` and `Mathlib.Ineq.rearrangeData` choose the lemma names.

The last step is `Mathlib.Tactic.LinearCombination.le_of_le`. The combination gives $a \le b$ and the goal is $a' \le b'$. If $a' + b \le b' + a$, then $a' + b \le b' + a \le b' + b$, and cancellation of $b$ gives $a' \le b'$. The side goal $a' + b \le b' + a$ is closed by the normalizer, `Mathlib.Tactic.Ring.proveLE` by default. It holds when $b' - a' - (b - a)$ is a numeral that is not negative.

#### gcongr: the logic rules and the forward step

The module `Mathlib.Tactic.GCongr` registers two rules of logic for `gcongr`. The lemma `Mathlib.Tactic.GCongr.and_mono` states: if $a \to c$ and $a \to b \to d$, then $a \land b \to c \land d$. The proof is one line: from $\langle h_a, h_b \rangle$ form $\langle h_1(h_a), h_2(h_a, h_b) \rangle$. The extra hypothesis $a$ in the second premise lets `gcongr` use the first conjunct when it proves the second. The lemma `Mathlib.Tactic.GCongr.imp_mono` is the rule for an implication. The module `Mathlib.Tactic.GCongr.CoreAttrs` tags basic lemmas of logic and order with `gcongr`. It has no declarations of its own.

After the congruence step, `gcongr` tries to close each side goal with a hypothesis, perhaps after a small change of form. This is the forward step. The module `Mathlib.Tactic.GCongr.ForwardAttr` holds its extensions. A `Mathlib.Tactic.GCongr.ForwardExt` has one field `Mathlib.Tactic.GCongr.ForwardExt.eval`, which takes a hypothesis and a goal and tries to close the goal. The attribute `gcongr_forward` registers such an extension in `Mathlib.Tactic.GCongr.forwardExt`, and `Mathlib.Tactic.GCongr.mkForwardExt` reads it from a declaration.

#### grw: rewriting with a relation

The tactic `grw [h]` rewrites with $h : a \mathrel{R} b$, where $R$ can be any relation, such as $\le$, $<$ or a congruence modulo $n$. For a goal $P(a)$ it finds the occurrences of $a$, makes the goal $P(b)$, and proves $P(b) \to P(a)$ with `gcongr`. So the rewrite is valid only when $P$ is monotone in the right direction at each occurrence, and the lemmas for this are the `gcongr` lemmas. The variant `grewrite` does not try `rfl` at the end, and `nth_grw` rewrites only the chosen occurrences.

The module `Mathlib.Tactic.GRewrite.Core` holds the work. The function `Lean.MVarId.grewrite` returns a `Mathlib.Tactic.GRewrite.GRewriteResult` with the new term `Mathlib.Tactic.GRewrite.GRewriteResult.eNew`, the proof of the implication `Mathlib.Tactic.GRewrite.GRewriteResult.impProof`, and the side goals `Mathlib.Tactic.GRewrite.GRewriteResult.mvarIds`. The configuration `Mathlib.Tactic.GRewrite.Config` extends the configuration of `rw` with three flags. With `Mathlib.Tactic.GRewrite.Config.useRewrite`, true by default, an equality or an iff is passed to the usual `rewrite`. With `Mathlib.Tactic.GRewrite.Config.implicationHyp`, the rule is read as an implication. With `Mathlib.Tactic.GRewrite.Config.useKAbstract`, the occurrences are found by `kabstract`, as in `rw`. The module `Mathlib.Tactic.GRewrite.Elab` holds the syntax: `Mathlib.Tactic.GRewrite.grwSeq`, `Mathlib.Tactic.GRewrite.grewriteSeq` and `Mathlib.Tactic.GRewrite.applyRwSeq`, the syntax of `apply_rw`, which rewrites with an implication. The module `Mathlib.Tactic.GRewrite` imports both and has no declarations.

#### group

The module `Mathlib.Tactic.Group` defines `group` as `Mathlib.Tactic.Group.group`. It normalizes terms in a group that need not be commutative. It rewrites with the group axioms to put each power as an integer power, and it uses `ring_nf` on the exponents, which are integers. For example, from $c = a b^2 (b b)^{-1} a^{-1} d$ it gets $c = d$. For an additive commutative group, use `abel`.

#### Common errors

1. A goal has $x / x$ and the context has no proof of $x \ne 0$. Then `field_simp` keeps the atom $x$ with exponent $0$, and the goal looks unchanged. Add the hypothesis $x \ne 0$ to the context or to the call.
2. `grw [h]` with $h : a \le b$ fails on the goal $c - a \le d$. The goal is antitone in $a$, so a rewrite from $a$ to $b$ goes the wrong way. Use `grw [← h]` on the other side, or rewrite a term where the goal is monotone.
3. `linear_combination h` for an inequality leaves a side goal that `ring` does not close. The difference of the goal and the combination is not a constant that is not negative. Change the coefficients. Note that the option `(exp := n)` works only for an equality goal.

### Exercises

1. (A) Compute `Mathlib.Tactic.FieldSimp.zpow'` $0\ n$ for each integer $n$, and check `Mathlib.Tactic.FieldSimp.zpow'_neg` at $a = 0$.
2. (A) Give the normal form that `field_simp` computes for $1/x - 1/(x y)$, with the factor of `Mathlib.Tactic.FieldSimp.subst_sub`.
3. (B) Prove `Mathlib.Tactic.FieldSimp.zpow'_mul` from `Mathlib.Tactic.FieldSimp.zpow'_add` by induction on $n$ for $n \ge 0$, and then treat $n < 0$.
4. (B) Show that `Mathlib.Tactic.LinearCombination.le_of_le` fails in an ordered monoid with no cancellation, with an example.
5. (C) Give the exact condition on $P$ under which `grw [h]` with $h : a \le b$ turns the goal $P(a)$ into $P(b)$, in terms of the monotonicity of $P$ at each occurrence of $a$.

### Reference

<?reference?>

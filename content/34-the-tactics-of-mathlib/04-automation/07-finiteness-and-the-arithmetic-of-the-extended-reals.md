---
title: finiteness and the arithmetic of the extended reals
kind: theory
modules:
  - Mathlib.Tactic.Finiteness
explains:
  E3: [finiteness]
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

## finiteness and the arithmetic of the extended reals

### Overview

Measure theory and the theory of metric spaces use the set $[0, \infty]$ of the extended nonnegative reals, the type `ℝ≥0∞` of Mathlib. A measure, an extended distance and an $L^p$ norm take values in this set. Many proofs must show that such a value is finite before they can compute with it as a real number. The tactic `finiteness` proves these side goals: it closes a goal $x < \infty$ or $x \ne \infty$ when $x$ is built from finite pieces.

This section gives the arithmetic of $[0, \infty]$ that the tactic uses, with full proofs. It then defines the tactic, explains its search as a set of `aesop` rules, and proves the theorem that tells which goals the rules close. Section 6 of this chapter gives a short account of the tactic among other tools of automation. Section 1 of this chapter gives the search of `aesop` and the theorem that safe rules lose no proof.

### Definitions

**Definition (Extended nonnegative reals).** The set $[0, \infty]$ is the set $[0, \infty)$ of the nonnegative reals with one more element $\infty$. The order extends the order of $[0, \infty)$, with $a \le \infty$ for each $a$. The operations extend the operations of $[0, \infty)$ by these rules, for each $a \in [0, \infty]$ and each finite $b$:

- $a + \infty = \infty + a = \infty$;
- $0 \cdot \infty = \infty \cdot 0 = 0$, and $a \cdot \infty = \infty \cdot a = \infty$ for $a \ne 0$;
- the subtraction is truncated: $c - b = \max(c - b, 0)$ for finite $c$, $\infty - b = \infty$, and $a - \infty = 0$;
- the inverse: $0^{-1} = \infty$, $\infty^{-1} = 0$, and $c^{-1}$ is the usual inverse for finite $c \ne 0$;
- the division is $a / c = a \cdot c^{-1}$ for each $a, c \in [0, \infty]$, and the power $a^n$ for $n \in \mathbb{N}$ is the product of $n$ factors $a$, with $a^0 = 1$.

An element $a$ is finite when $a \ne \infty$.

The rule $0 \cdot \infty = 0$ is the convention of measure theory. It makes the integral of the zero function over a set of infinite measure equal to $0$. With these rules, $[0, \infty]$ is a commutative semiring with an order, and each subset has a supremum. The subtraction and the inverse are not the operations of a group: $\infty - \infty = 0$, and $\infty \cdot \infty^{-1} = \infty \cdot 0 = 0 \ne 1$.

::: mathlib
`ENNReal` · `Mathlib.Basic.ENNReal.Basic`

Mathlib defines `ENNReal` as `WithTop ℝ≥0`, the nonnegative reals `NNReal` with a top element `⊤`, written `∞`. The cast of `r : ℝ≥0` is a finite element, and `ENNReal.ofReal` sends a negative real number to $0$.

<?decl ENNReal?>
:::

**Definition (The tactic finiteness).** The tactic `finiteness` takes a goal of the form $x < \infty$ or $x \ne \infty$, with $x$ in $[0, \infty]$. It searches for a proof with the method of `aesop`, and it uses only the rules of the rule set `finiteness`, the tactics `assumption` and `intros`, and the tactic `positivity`. The rewrites of `simp` are turned off. The tactic is terminal: it closes the goal or it fails with a warning that shows the goals that remain.

The motivation is that these goals are many and simple. A proof that $\mu(s \cup t) \ne \infty$ from $\mu(s) \ne \infty$ and $\mu(t) \ne \infty$ has one step, but a user must find the name of the lemma. The tactic finds the lemma from the form of the term, one operation at a time.

The first properties follow from the definition.

1. The tactic is sound. It builds a proof term from lemmas of the library, and the kernel checks this term. So each goal that it closes is true.
2. The search follows the syntax of $x$. A rule for $a + b$ applies to a sum, a rule for $a \cdot b$ to a product, and so on. A value that is finite for a reason that the syntax does not show, such as $\mu(s)$ for a set $s$ of finite measure that is not a union of known sets, needs a hypothesis in the context.
3. With `simp` off, the tactic does not compute. On $2 + 3 \ne \infty$ it uses the rule for a sum and the rule for a numeral, and it never forms $5$.
4. The set of rules can grow. A lemma of the form $f(x) \ne \infty$ joins the set with the attribute `@[aesop (rule_sets := [finiteness]) safe apply]`.

::: mathlib
`finiteness` · `Mathlib.Tactic.Finiteness`

The name `finiteness` is the syntax of the tactic. A macro expands `finiteness` to a call of `aesop` with the option `terminal := true`, the option `enableSimp := false` and the rule sets `finiteness`, `-default` and `-builtin`, after the step `classical`. The rule set is declared in `Mathlib.Tactic.Finiteness.Attr`.

<?decl finiteness?>
:::

The tactic has two variants with the same syntax. The variant `finiteness?` prints the proof that it found, as a script of tactics. The variant `finiteness_nonterminal` can leave goals, and it gives no warning. The form `finiteness [h₁, h₂]` first adds the terms $h_1$ and $h_2$ to the context, as `have` does, and then runs `finiteness`.

### Theorems and proofs

The first theorem explains why the tactic can treat the two forms of the goal in the same way.

**Theorem (Finite and below the top).** For $a \in [0, \infty]$, $a < \infty$ if and only if $a \ne \infty$.

*Proof.* If $a < \infty$, then $a \ne \infty$, since the order is strict. Conversely, let $a \ne \infty$. Then $a \le \infty$, since $\infty$ is the largest element. The two facts $a \le \infty$ and $a \ne \infty$ give $a < \infty$. $\square$

::: mathlib
`lt_top_iff_ne_top` · `Mathlib.Order.BoundedOrder.Basic`

Mathlib proves the statement in each partial order with a top element. The direction from $\ne$ to $<$ is `Ne.lt_top`, a safe rule of `finiteness`. The other direction gives `ne_top_of_lt`, which states $a < b \Rightarrow a \ne \top$ for each $b$, an unsafe rule.

<?decl lt_top_iff_ne_top?>
:::

The next theorem gives the exact condition for each operation to give $\infty$. The rules of the tactic come from the direction "finite pieces give a finite result".

**Theorem (The infinite values of the operations).** Let $a, b \in [0, \infty]$ and $n \in \mathbb{N}$.

1. $a + b = \infty$ if and only if $a = \infty$ or $b = \infty$.
2. $a \cdot b = \infty$ if and only if $a \ne 0$ and $b = \infty$, or $a = \infty$ and $b \ne 0$.
3. $a^n = \infty$ if and only if $a = \infty$ and $n \ne 0$.
4. $a - b = \infty$ if and only if $a = \infty$ and $b \ne \infty$.
5. $a^{-1} = \infty$ if and only if $a = 0$.
6. $a / b = \infty$ if and only if $a \ne 0$ and $b = 0$, or $a = \infty$ and $b \ne \infty$.

*Proof.* Each part is a check of cases on the definition.

Part 1. If $a$ and $b$ are finite, then $a + b$ is the sum of two real numbers, so it is finite. If $a = \infty$ or $b = \infty$, then $a + b = \infty$ by the first rule of the definition.

Part 2. If $a$ and $b$ are finite, the product is a real number. If $b = \infty$, then $a \cdot \infty$ is $0$ for $a = 0$ and $\infty$ for $a \ne 0$. If $a = \infty$, then $\infty \cdot b$ is $0$ for $b = 0$ and $\infty$ for $b \ne 0$. The product is $\infty$ exactly in the two cases of the statement.

Part 3. Use induction on $n$. For $n = 0$, $a^0 = 1$ is finite, and the right side is false since $n = 0$. Let the claim hold for $n$. If $a$ is finite, then $a^n$ is finite by the hypothesis of induction, and $a^{n+1} = a^n \cdot a$ is finite by Part 2. If $a = \infty$, then $a^n$ is $1$ for $n = 0$ and $\infty$ for $n \ne 0$. In both cases $a^n \ne 0$, so $a^{n+1} = a^n \cdot \infty = \infty$ by Part 2. So $a^{n+1} = \infty$ if and only if $a = \infty$.

Part 4. If $a$ and $b$ are finite, then $a - b = \max(a - b, 0)$ is finite. If $b = \infty$, then $a - b = 0$. If $a = \infty$ and $b$ is finite, then $a - b = \infty$. So the difference is $\infty$ exactly when $a = \infty$ and $b \ne \infty$.

Part 5. By the definition, $0^{-1} = \infty$, $\infty^{-1} = 0$, and $c^{-1}$ is a real number for finite $c \ne 0$. So only $a = 0$ gives $\infty$.

Part 6. By the definition, $a / b = a \cdot b^{-1}$. By Part 2, this is $\infty$ if and only if $a \ne 0$ and $b^{-1} = \infty$, or $a = \infty$ and $b^{-1} \ne 0$. By Part 5, $b^{-1} = \infty$ if and only if $b = 0$. By the definition, $b^{-1} = 0$ if and only if $b = \infty$, since $c^{-1} > 0$ for finite $c \ne 0$ and $0^{-1} = \infty$. This gives the statement. $\square$

::: mathlib
`ENNReal.mul_eq_top` · `Mathlib.Basic.ENNReal.Operations`

Mathlib states the six parts as `ENNReal.add_eq_top`, `ENNReal.mul_eq_top`, `ENNReal.pow_eq_top_iff`, `ENNReal.sub_eq_top_iff`, `ENNReal.inv_eq_top` and `ENNReal.div_eq_top_iff`. The rules of `finiteness` are the consequences `ENNReal.Finiteness.add_ne_top`, `ENNReal.mul_ne_top`, `ENNReal.pow_ne_top`, `ENNReal.sub_ne_top`, `ENNReal.Finiteness.inv_ne_top` and `ENNReal.div_ne_top`.

<?decl ENNReal.mul_eq_top?>
:::

The theorem also tells which rules are safe in the sense of Section 1 of this chapter. A rule is safe when its premises are necessary for its conclusion. By Part 1, $a + b \ne \infty$ implies $a \ne \infty$ and $b \ne \infty$, so the rule for a sum is safe. By Part 2, $0 \cdot \infty = 0$ is finite, so the premises $a \ne \infty$ and $b \ne \infty$ are not necessary for $a \cdot b \ne \infty$, and the rule for a product is unsafe. In the same way, $\infty - \infty = 0$ makes the rule for a difference unsafe. Mathlib declares the rules with these kinds.

**Theorem (Finite sums).** Let $s$ be a finite set and $f : s \to [0, \infty]$. Then $\sum_{i \in s} f(i) \ne \infty$ if and only if $f(i) \ne \infty$ for each $i \in s$.

*Proof.* Use induction on the number of elements of $s$. For $s = \emptyset$, the sum is $0$, which is finite, and the right side holds with no condition. Let $s = s' \cup \{j\}$ with $j \notin s'$, and let the claim hold for $s'$. Then $\sum_{i \in s} f(i) = \sum_{i \in s'} f(i) + f(j)$. By Part 1 of the last theorem, this sum is finite if and only if $\sum_{i \in s'} f(i)$ is finite and $f(j)$ is finite. By the hypothesis of induction, the first condition holds if and only if $f(i)$ is finite for each $i \in s'$. Together, the conditions say that $f(i)$ is finite for each $i \in s$. $\square$

::: mathlib
`ENNReal.sum_ne_top` · `Mathlib.Basic.ENNReal.BigOperators`

Mathlib states the theorem for a `Finset` and a function on the whole type. The form with $<$ is `ENNReal.sum_lt_top`. The statement is an equivalence, so it is not an `apply` rule of `finiteness` at this commit: rewrite with it first, then call the tactic on each term.

<?decl ENNReal.sum_ne_top?>
:::

The last theorem gives a class of terms whose values are finite. Its proof has one step for each rule of the tactic, and so it describes the goals that the rules can close.

**Theorem (Terms with finite values).** Let $\Gamma$ be a set of variables $x$ in $[0, \infty]$, each with the hypothesis $x \ne \infty$. Let $T$ be the smallest set of terms that contains

- the constants $0$, $1$ and each numeral $n \in \mathbb{N}$,
- the cast of each nonnegative real number, and the value $\max(r, 0)$ of each real $r$,
- each variable of $\Gamma$,

and that contains $u + v$, $u \cdot v$, $u^n$ for $n \in \mathbb{N}$, and $u - w$ for each term $w$, when it contains $u$ and $v$, and that contains $u / v$ and $v^{-1}$ when it contains $u$ and $v$ is a term with $v \ne 0$. Then the value of each term of $T$ is finite.

*Proof.* Use induction on the construction of a term $t \in T$. If $t$ is a constant, a numeral, a cast or the value $\max(r, 0)$, then $t$ is a real number, so it is finite. If $t$ is a variable of $\Gamma$, then $t \ne \infty$ by the hypothesis on $\Gamma$. Let $u$ and $v$ be finite, by the hypothesis of induction. Then $u + v$ is finite by Part 1 of the theorem on infinite values, $u \cdot v$ by Part 2, and $u^n$ by Part 3. The term $u - w$ is finite by Part 4, since $u \ne \infty$. If $v \ne 0$, then $v^{-1}$ is finite by Part 5, and $u / v$ is finite by Part 6, since $u \ne \infty$ and $v \ne 0$. $\square$

For each case of the proof, the rule set `finiteness` has a rule with the same premises: `ENNReal.zero_ne_top`, `ENNReal.one_ne_top`, `ENNReal.ofNat_ne_top`, `ENNReal.natCast_ne_top`, `ENNReal.coe_ne_top` and `ENNReal.ofReal_ne_top` for the leaves, `assumption` for the variables, and the six rules of the last Mathlib box for the operations. The premises $v \ne 0$ go to `positivity` or to a hypothesis. So on a term of $T$, the search of `aesop` can follow the proof of the theorem, one rule for each node of the term.

### Examples

**Example (A polynomial in two finite values).** Let $a, b \in [0, \infty]$ with $a \ne \infty$ and $b \ne \infty$. The goal is $(a + 3) \cdot b^2 \ne \infty$.

```lean
example (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) : (a + 3) * b ^ 2 ≠ ∞ := by
  finiteness
```

The search applies `ENNReal.mul_ne_top` to the product. This gives the goals $a + 3 \ne \infty$ and $b^2 \ne \infty$. The first goal goes to `ENNReal.Finiteness.add_ne_top`, which gives $a \ne \infty$, closed by `assumption`, and $3 \ne \infty$, closed by `ENNReal.ofNat_ne_top`. The second goal goes to `ENNReal.pow_ne_top`, which gives $b \ne \infty$, closed by `assumption`. On paper, this is the proof of the theorem on terms with finite values, for the term $(a + 3) \cdot b^2$ of $T$.

**Example (A quotient and the form with less than).** Let $x \ne \infty$. The goal is $x / 2 < \infty$.

```lean
example (x : ℝ≥0∞) (hx : x ≠ ∞) : x / 2 < ∞ := by
  finiteness
```

The safe rule `Ne.lt_top` turns the goal into $x / 2 \ne \infty$. The rule `ENNReal.div_ne_top` gives the goals $x \ne \infty$ and $2 \ne 0$. A hypothesis closes the first goal, and `positivity` closes the second. By Part 6 of the theorem on infinite values, the premise $2 \ne 0$ is needed: $x / 0 = \infty$ for each $x \ne 0$.

**Example (The measure of a union).** Let $\mu$ be a measure on a set $X$, and let $s, t \subseteq X$ with $\mu(s) \ne \infty$ and $\mu(t) \ne \infty$. Then $\mu(s \cup t) \ne \infty$. On paper: $\mu(s \cup t) \le \mu(s) + \mu(t)$ by the subadditivity of a measure, a standard fact of measure theory outside this volume, and the right side is finite by Part 1. So $\mu(s \cup t)$ is finite, since a value below a finite value is finite. The tactic `finiteness` closes the goal with the rule `MeasureTheory.measure_union_ne_top` and two calls of `assumption`.

**Counterexample (A product needs both hypotheses).** Let $a = \infty$ and $b = 1$. Then $b \ne \infty$, but $a \cdot b = \infty$. So the goal $a \cdot b \ne \infty$ from the single hypothesis $b \ne \infty$ is false, and `finiteness` must fail on it. The search applies `ENNReal.mul_ne_top` and is left with the goal $a \ne \infty$, which no rule closes. The warning of the tactic shows this goal. The hypothesis $a \ne \infty$ is the one to add.

**Counterexample (A true goal that the search does not see).** The value $0 \cdot \infty$ is $0$, so the goal $0 \cdot \infty \ne \infty$ is true. The only rule for a product is `ENNReal.mul_ne_top`, and its premise $\infty \ne \infty$ is false. The rewrites of `simp` are off, so the tactic does not compute $0 \cdot \infty = 0$. A call of `simp` proves this goal. The example shows the cost of an unsafe rule: its premises are sufficient, but not necessary.

### The library around it

The rule set `finiteness` holds lemmas of many parts of Mathlib. Each one has the conclusion $f(\ldots) \ne \infty$ or $f(\ldots) < \infty$.

- For the leaves: `ENNReal.coe_ne_top`, `ENNReal.ofReal_ne_top`, `ENNReal.zero_ne_top`, `ENNReal.one_ne_top`, `ENNReal.natCast_ne_top` and `ENNReal.ofNat_ne_top`, all safe.
- For the operations: the safe rules `ENNReal.Finiteness.add_ne_top`, `ENNReal.pow_ne_top`, `ENNReal.div_ne_top` and `ENNReal.Finiteness.inv_ne_top`, and the unsafe rules `ENNReal.mul_ne_top` and `ENNReal.sub_ne_top`, with a probability of $75\%$. The safe rules `ENNReal.mul_inv_ne_top` and `ENNReal.inv_mul_ne_top` treat $a \cdot a^{-1}$ and $a^{-1} \cdot a$ with no hypothesis: these values are at most $1$. The unsafe rule `ENNReal.zpow_ne_top` treats a power with an exponent in $\mathbb{Z}$, and `ENNReal.rpow_ne_top_of_nonneg` a power with a real exponent $y \ge 0$.
- For the order: the safe rule `Ne.lt_top`, the unsafe rule `ne_top_of_lt`, and the rules `ite_ne_top` and `dite_ne_top` for a term defined by cases.
- For geometry: `edist_ne_top`, the extended distance in a metric space.
- For measures: `MeasureTheory.measure_ne_top` for a finite measure, `MeasureTheory.measure_union_ne_top`, `MeasureTheory.measure_biUnion_ne_top` for a finite union, `MeasureTheory.measure_symmDiff_ne_top`, `MeasureTheory.measure_inter_ne_top_of_left_ne_top`, and `MeasureTheory.measure_ball_ne_top` for a ball in a proper space.

One rule is safe in Mathlib but not safe in the strict sense of Section 1 of this chapter. The premise $a \ne \infty$ of `ENNReal.pow_ne_top` is not necessary when $n = 0$, since $\infty^0 = 1$. On a goal such as $\infty^0 \ne \infty$, the search can commit to the false goal $\infty \ne \infty$ and fail. Such goals do not occur in practice, since `simp` turns $\infty^0$ into $1$ first.

The tactic is registered with `hint` and with `try?`, with the priority $1000$. So `hint` tries `finiteness` on each goal, and reports it when it succeeds. Inside other proofs, `finiteness` often closes the side goals of lemmas such as `ENNReal.toReal_add`, which states $(a + b)$ as a real number is $a + b$ when $a \ne \infty$ and $b \ne \infty$.

### Exercises

1. (A) Prove from the definition that $\infty - \infty = 0$ and $\infty \cdot \infty^{-1} = 0$, and conclude that $[0, \infty]$ is not a group for the addition and that $\infty$ has no inverse for the multiplication.
2. (A) Write the steps of the search of `finiteness` on the goal $2 \cdot a + b^3 < \infty$, with $a \ne \infty$ and $b \ne \infty$ in the context. Name the rule of each step.
3. (B) Let $a, b \in [0, \infty]$. Show that $a \cdot b \ne \infty$ does not imply $a \ne \infty$. Which part of the theorem on infinite values explains this, and why does it make `ENNReal.mul_ne_top` an unsafe rule?
4. (B) Let $f : \{1, \ldots, n\} \to [0, \infty]$ with $f(i) \le 2^i$ for each $i$. Prove that $\sum_{i=1}^{n} f(i) \ne \infty$ with the theorem on finite sums. Then describe a proof in Lean that rewrites with `ENNReal.sum_ne_top` and calls `finiteness` on each term.
5. (B) Show that the theorem on terms with finite values fails without the condition $v \ne 0$ for $u / v$: give a term $u$ of $T$ with $u / 0 = \infty$.
6. (C) Prove that $a \cdot a^{-1} \le 1$ for each $a \in [0, \infty]$, by the cases $a = 0$, $a = \infty$ and $a$ finite and nonzero. Explain why this makes `ENNReal.mul_inv_ne_top` a rule with no premise.

### Notes and history

The extended nonnegative reals with the convention $0 \cdot \infty = 0$ are the standard range of a measure in the textbooks of measure theory. The tactic `finiteness` is an instance of a general pattern in Mathlib: a tactic for a narrow class of side goals, made as a rule set of `aesop`. The tactic `measurability` follows the same pattern for measurable functions.

### Reference

<?reference?>

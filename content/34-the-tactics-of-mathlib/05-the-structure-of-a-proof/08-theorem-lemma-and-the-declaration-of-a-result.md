---
title: theorem, lemma and the declaration of a result
kind: theory
modules:
  - Mathlib.Tactic.Lemma
explains:
  E3: [lemma]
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

## theorem, lemma and the declaration of a result

### Overview

The earlier sections of this chapter are about the steps inside a proof. This section is about the frame around the proof: the command that gives a result a name, a statement and a proof, and adds it to the library. In Lean this command is `theorem`. Mathlib adds the command `lemma`, which means the same thing. A textbook uses the words "theorem", "lemma" and "corollary" to tell the reader how important a result is, and Mathlib keeps this habit.

The section defines the declaration of a theorem and the command `lemma`. It proves that `lemma` and `theorem` give the same declaration. It then explains the rule of proof irrelevance, which says that the proof of a theorem never matters to the statements that use it, and it proves the first consequence of this rule, the equality of elements of a subtype.

### Definitions

**Definition (Declaration of a theorem).** A declaration of a theorem has four parts: a list of modifiers, a name, a signature and a value. It has the form

```lean
/-- doc comment -/ @[attributes] theorem name (x₁ : α₁) ... (xₖ : αₖ) : P := proof
```

The modifiers are the doc comment, the attributes and words such as `private` and `protected`. The signature is the list of binders $(x_1 : \alpha_1) \ldots (x_k : \alpha_k)$ and the statement $P$, a proposition that can depend on $x_1, \ldots, x_k$. The value is a term, often a block `by ...` of tactics. Lean elaborates the signature first, then the value, and the kernel checks that the value has the type $\forall x_1 \ldots x_k,\ P$. Then Lean adds a constant with this name and this type to the environment.

The command `example` has the same form with no name. Lean checks it and then forgets it.

**Definition (The command lemma).** The command `lemma` has the same syntax as `theorem`: modifiers, the word `lemma`, a name, a signature and a value. A macro turns each command `lemma` into the command `theorem` with the same modifiers, the same name, the same signature and the same value.

The motivation is the habit of the textbooks. A lemma is a step toward a larger result, and a theorem is a result of interest in itself. The word does not change the mathematics, but it tells the reader where to look first. In Mathlib, most small results are written with `lemma`, and the main results of a file are often written with `theorem`.

The first properties follow from the definition.

1. The word `lemma` is a command of Mathlib, not of the core of Lean. A file that uses it must import Mathlib, or at least the module `Mathlib.Tactic.Lemma`.
2. Each modifier of `theorem` works with `lemma`: a doc comment, `@[simp]` and other attributes, `private`, `protected` and `nonrec`. The macro keeps the modifiers as they are.
3. The macro is written so that it follows each future change of `theorem`. It does not match the parts of the command one by one: it changes only the keyword and the kind of the syntax node, and it keeps all the other parts.
4. Batteries, a library that Mathlib depends on, also defines `lemma`. The syntax of Mathlib has a higher priority, so in Mathlib the word `lemma` always means the syntax of this section.

::: mathlib
`lemma` · `Mathlib.Tactic.Lemma`

The name `lemma` is the syntax of the command, with the parts `declModifiers`, `declId`, `declSig` and `declVal` of the syntax of `theorem`. Its macro is `expandLemma`. It replaces the atom `lemma` by the atom `theorem`, and it sets the kinds of the syntax nodes to the kinds of a declaration of a theorem.

<?decl lemma?>
:::

**Definition (Proof irrelevance).** The type theory of Lean has the rule of definitional proof irrelevance: if $P$ is a proposition and $p, q$ are two proofs of $P$, then $p$ and $q$ are equal by definition. The kernel and the elaborator both use this rule. So the check $p \equiv q$ succeeds with no computation, and `rfl` proves $p = q$.

The rule matches the view of a mathematician: a proof shows that a statement is true, and two proofs of the same statement give the same information. The rule applies only to propositions, the types in `Prop`. Two terms of type $\mathbb{N}$ with the same type need not be equal.

### Theorems and proofs

**Theorem (lemma and theorem give the same declaration).** Let $M$ be a list of modifiers, $n$ a name, $S$ a signature and $V$ a value. The command `M lemma n S := V` adds to the environment the same constant, with the same type, the same value and the same attributes, as the command `M theorem n S := V`.

*Proof.* Lean processes a command in two stages. First it expands the macros of the command, until the result is a command with an elaborator. Then the elaborator of this command runs on the expanded syntax. The macro `expandLemma` takes the syntax `M lemma n S := V`. It changes the keyword atom `lemma` to `theorem`, it sets the kind of the inner node to the kind of a theorem, and it sets the kind of the outer node to the kind of a declaration. It keeps $M$, $n$, $S$ and $V$. So the result of the expansion is the syntax tree of `M theorem n S := V`. The elaborator of declarations then runs on the same syntax tree in both cases. The elaboration depends only on the syntax tree and on the environment, so it adds the same constant in both cases. $\square$

The theorem has a consequence for the reader of a proof. The choice of `lemma` or `theorem` is a choice of style, and no later proof can depend on it.

The next theorem is the first use of proof irrelevance. A subtype $\{a : \alpha \mid p(a)\}$ has as elements the pairs $\langle a, h \rangle$ of an element $a : \alpha$ and a proof $h : p(a)$. The theorem says that the proof part of an element carries no information.

**Theorem (Equality in a subtype).** Let $\alpha$ be a type, $p$ a predicate on $\alpha$, and $x, y$ elements of the subtype $\{a : \alpha \mid p(a)\}$. If the values of $x$ and $y$ in $\alpha$ are equal, then $x = y$.

*Proof.* Write $x = \langle a, h \rangle$ and $y = \langle b, k \rangle$, with $h : p(a)$ and $k : p(b)$. This form is possible since each element of a structure is the pair of its fields. The hypothesis says $a = b$. Replace $b$ by $a$ in $y$, by the rule of substitution of an equality. Then $y = \langle a, k \rangle$ with $k : p(a)$. Now $h$ and $k$ are two proofs of the same proposition $p(a)$. By proof irrelevance, $h \equiv k$. So $\langle a, h \rangle \equiv \langle a, k \rangle$, since the pair of equal parts is equal. This gives $x = y$. $\square$

::: mathlib
`Subtype.coe_inj` · `Mathlib.Data.Subtype`

Mathlib states the theorem as an equivalence: $\uparrow a = \uparrow b \leftrightarrow a = b$, with the coercion $\uparrow$ from the subtype to $\alpha$. The same fact as a statement about functions is `Subtype.val_injective`, and `Subtype.coe_injective` is the form with the coercion.

<?decl Subtype.coe_inj?>
:::

The same argument proves a general fact. Let $h_1$ and $h_2$ be two theorems with the same statement $P$. If a term $t$ uses $h_1$, then the term $t'$ that uses $h_2$ in its place is equal to $t$ by definition. The reason is that $h_1 \equiv h_2$ by proof irrelevance, and equality by definition is a congruence. So a user can replace the proof of a lemma of the library by a shorter proof, and no statement that uses the lemma changes.

### Examples

**Example (A lemma of real algebra).** For real numbers $a$ and $b$, $2ab \le a^2 + b^2$. On paper: $a^2 + b^2 - 2ab = (a - b)^2 \ge 0$. In Lean:

```lean
lemma two_mul_le_add_sq' (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
```

The macro turns the command into the following one, and this is the command that Lean elaborates.

```lean
theorem two_mul_le_add_sq' (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
```

After the command, the environment has a constant `two_mul_le_add_sq'` of type $\forall a\, b : \mathbb{R},\ 2ab \le a^2 + b^2$. The hint `sq_nonneg (a - b)` gives `nlinarith` the fact $(a - b)^2 \ge 0$. The prime in the name avoids a clash with the lemma of Mathlib for the same statement.

**Example (A lemma with modifiers).** The modifiers stay in place.

```lean
namespace MyNat

/-- The double of a natural number is the sum of two copies. -/
@[simp] protected lemma double_eq (n : ℕ) : 2 * n = n + n := two_mul n

end MyNat
```

The expansion is the command with `theorem` in the place of `lemma`, with the same doc comment, the same attribute `@[simp]` and the same word `protected`. So `simp` uses `MyNat.double_eq` as a rewrite, and the name `double_eq` alone does not refer to it outside the namespace, since it is protected. The value `two_mul n` is a term, not a block of tactics: a value of `lemma` can be any term of the right type.

**Example (Two proofs of positivity).** In the subtype $\{n : \mathbb{N} \mid 0 < n\}$, take the element $3$ with two different proofs of $0 < 3$.

```lean
example : (⟨3, by decide⟩ : {n : ℕ // 0 < n}) = ⟨3, by norm_num⟩ := rfl
```

The first proof comes from `decide`, the second from `norm_num`. They are different terms. By proof irrelevance, they are equal by definition, so the two pairs are equal by definition, and `rfl` closes the goal. This is the theorem on equality in a subtype, in the case where the values are equal by definition.

**Counterexample (lemma without Mathlib).** In a file that imports only the core of Lean, the word `lemma` is not a command, and Lean reports an error of syntax at it. The fix is to import Mathlib, or to write `theorem`. The error shows that `lemma` is a part of the library, not of the language.

**Counterexample (A lemma about data).** The type of a theorem must be a proposition. A command such as `lemma three : ℕ := 3` is rejected, since $\mathbb{N}$ is a type of data. For data, the command is `def`. The rule matches proof irrelevance: the value of a theorem is a proof, and its exact form must not matter, but the value of a number does matter.

### The library around it

The module `Mathlib.Tactic.Lemma` has two declarations: the syntax `lemma` and the macro `expandLemma`. The syntax has the name `lemma` and the priority `default + 1`. The macro reads the syntax node by its position: argument 1 of the command is the inner node, and argument 0 of the inner node is the keyword. This makes it independent of the exact list of parts of `theorem`.

The other commands that add a result to the environment are part of the core of Lean: `theorem`, `def`, `abbrev`, `instance`, `example` and `opaque`. Section 3 of this chapter explains the tactics that fill the value of a theorem. Inside a proof, the tactic `have` plays the role of a local lemma: it proves a statement and adds it to the context under a name, and the name exists only inside the proof.

The linters of Mathlib, in Chapter 6, check the declarations of the library. A linter that reads a declaration in the environment treats `lemma` and `theorem` in the same way, since it sees the declaration after the macro.

### Exercises

1. (A) Write the command `theorem` that the macro makes from `@[simp] private lemma foo (n : ℕ) : n + 0 = n := rfl`. Name the four parts of the command.
2. (A) State, as a statement about the environment, why a proof in a later file cannot tell whether a result was declared with `lemma` or with `theorem`.
3. (B) Prove on paper, with the theorem on equality in a subtype, that the map from $\{n : \mathbb{N} \mid n \text{ even}\}$ to $\mathbb{N}$ that forgets the proof is injective.
4. (B) Let $h_1, h_2 : a \le b$ be two proofs in $\mathbb{N}$. Explain why `example (h₁ h₂ : a ≤ b) : h₁ = h₂ := rfl` succeeds. Then explain why the same command with $h_1, h_2 : \mathbb{N}$ in the place of proofs fails.
5. (B) Prove $2ab \le a^2 + b^2$ for real $a, b$ on paper, and write it in Lean as a `lemma` with a value that is a term, not a block of tactics. Use the lemma `two_mul_le_add_sq` of Mathlib as the value, and check that its hypotheses on the type hold for $\mathbb{R}$.
6. (C) Show that a subtype of a subtype is a subtype: for predicates $p$ and $q$, build a bijection from $\{x : \{a \mid p(a)\} \mid q(x)\}$ to $\{a \mid p(a) \land q(a)\}$, with $q$ read on the value of $x$, and prove both compositions are the identity with the theorem on equality in a subtype.

### Notes and history

The names theorem, lemma, proposition and corollary are the conventions of the textbooks of mathematics. They tell the reader the role of a result and do not change its truth. The rule of proof irrelevance comes from the type theories of the family of the calculus of constructions, on which Lean is built. In such a theory, a proposition is a type, and a proof is a term of this type.

### Reference

<?reference?>

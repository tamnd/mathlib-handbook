---
title: The opposite of a type
kind: theory
modules:
  - Mathlib.Basic.Opposite
explains:
  E3: [Opposite]
  E2: [Opposite.unop_op, Opposite.op_unop, Opposite.op_injective, Opposite.equivToOpposite, Opposite.op_eq_iff_eq_unop]
  E1: auto
families: []
requires: [V01.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The opposite of a type

### Overview

A textbook often takes a set with a structure and reverses the structure. The reverse of a partial order $\le$ is the order $\ge$. The opposite of a category $C$ has the same objects as $C$, and each arrow points the other way. A textbook uses the same letter for the set and for its reversed form, and the reader keeps track of which structure is meant.

Lean cannot keep track in this way. Instance search finds the structure of a type from the type alone. If the type $\alpha$ carries an order, then every term of type $\alpha$ is compared with that order. To give the reversed order, the library needs a second type with the same terms. The *opposite* `αᵒᵖ` is this second type. It is a structure with one field of type $\alpha$. Its terms are copies of the terms of $\alpha$, and Lean sees a new type, so the library can attach new instances to it.

This section defines the opposite, proves that it is a copy of $\alpha$, and shows how a relation on $\alpha$ gives the reversed relation on `αᵒᵖ`. The reversed relation is the shadow of the opposite category: Volume 24 builds the category `Cᵒᵖ` by the same rule. The previous section listed the lemmas of the module `Mathlib.Basic.Opposite`. This section proves them and explains why the library uses a structure and not a new name for $\alpha$.

### Definitions

**Definition (Opposite type).** Let $\alpha$ be a type. The *opposite* of $\alpha$ is the structure $\alpha^{\mathrm{op}}$ with one field $\mathrm{unop} : \alpha$. Its constructor is $\mathrm{op} : \alpha \to \alpha^{\mathrm{op}}$. So each term of $\alpha^{\mathrm{op}}$ is $\mathrm{op}(a)$ for a term $a : \alpha$, and $\mathrm{unop}(\mathrm{op}(a)) = a$.

The motivation is the reversal of structure. A structure on $\alpha$, such as an order or a category, is found by instance search from the name $\alpha$. The type $\alpha^{\mathrm{op}}$ has a different name, so instance search finds none of the structure of $\alpha$ on it. The library then gives $\alpha^{\mathrm{op}}$ the reversed structure.

The first properties are these. The two maps $\mathrm{op}$ and $\mathrm{unop}$ are inverse to each other, and both rules hold by definition. So $\alpha$ and $\alpha^{\mathrm{op}}$ have the same number of terms, and $\mathrm{op}$ is an equivalence. Properties that do not depend on a structure pass from $\alpha$ to $\alpha^{\mathrm{op}}$: if $\alpha$ is nonempty, inhabited or a subsingleton, then so is $\alpha^{\mathrm{op}}$. The theorems below prove these properties.

::: mathlib
`Opposite` · `Mathlib.Basic.Opposite`

`Opposite α` is a structure with the constructor `Opposite.op` and the field `Opposite.unop`, and the notation is `αᵒᵖ`. It accepts any sort `α : Sort u`, so a proposition also has an opposite, and the result lies in `Sort (max 1 u)`. Both cancellation rules hold by `rfl`, because Lean has the eta rule for structures.

<?decl Opposite?>
:::

**Definition (Reversed relation).** Let $r$ be a relation on $\alpha$. The *reversed relation* $r^{\mathrm{op}}$ on $\alpha^{\mathrm{op}}$ is
$$r^{\mathrm{op}}(x, y) \iff r(\mathrm{unop}(y), \mathrm{unop}(x)).$$

The definition exchanges the two arguments. For $r = {\le}$ on $\mathbb{N}$, the relation $r^{\mathrm{op}}(\mathrm{op}(a), \mathrm{op}(b))$ states $b \le a$. Mathlib does not define this relation on `αᵒᵖ`: it reverses orders with the type `OrderDual`, and it uses `Opposite` for categories. The reversed relation is the simplest case of the opposite category, and so this section uses it to show the method.

### Theorems and proofs

**Theorem (The two maps are inverse).** For every $a : \alpha$, $\mathrm{unop}(\mathrm{op}(a)) = a$. For every $x : \alpha^{\mathrm{op}}$, $\mathrm{op}(\mathrm{unop}(x)) = x$.

*Proof.* The first equation is the projection rule of a structure: the field of the structure built from $a$ is $a$. For the second equation, the term $x$ is a structure with the one field $\mathrm{unop}(x)$. The eta rule of structures states that a structure is equal to the structure built from its fields. So $x = \mathrm{op}(\mathrm{unop}(x))$. $\square$

::: mathlib
`Opposite.unop_op` · `Mathlib.Basic.Opposite`

The statement is `unop (op x) = x` for `x : α`, and `Opposite.op_unop` states `op (unop x) = x` for `x : αᵒᵖ`. Both proofs are `rfl`. Only `Opposite.op_unop` is a simp lemma.

<?decl Opposite.unop_op?>
:::

**Theorem (The opposite is a copy).** The map $\mathrm{op} : \alpha \to \alpha^{\mathrm{op}}$ is bijective, and so is $\mathrm{unop}$. The pair $(\mathrm{op}, \mathrm{unop})$ is an equivalence $\alpha \simeq \alpha^{\mathrm{op}}$.

*Proof.* Injectivity of $\mathrm{op}$: let $\mathrm{op}(a) = \mathrm{op}(b)$. Apply $\mathrm{unop}$ to both sides. The first rule of the previous theorem gives $a = b$. Surjectivity of $\mathrm{op}$: let $x : \alpha^{\mathrm{op}}$. The second rule gives $x = \mathrm{op}(\mathrm{unop}(x))$, so $x$ is the image of $\mathrm{unop}(x)$. The proofs for $\mathrm{unop}$ are the same with the two rules exchanged. The two rules state that $\mathrm{unop}$ is a left inverse and a right inverse of $\mathrm{op}$. These are the four fields of an equivalence. $\square$

::: mathlib
`Opposite.op_injective` · `Mathlib.Basic.Opposite`

The four parts are `Opposite.op_injective`, `Opposite.op_surjective`, `Opposite.unop_injective` and `Opposite.unop_surjective`. The equivalence is `Opposite.equivToOpposite : α ≃ αᵒᵖ`, and `Opposite.equivToOpposite_coe` states that its function is `Opposite.op`. Chapter 3 treats equivalences.

<?decl Opposite.op_injective?>
:::

**Theorem (Moving op across an equation).** For $a : \alpha$ and $y : \alpha^{\mathrm{op}}$, $\mathrm{op}(a) = y$ if and only if $a = \mathrm{unop}(y)$.

*Proof.* Assume $\mathrm{op}(a) = y$. Apply $\mathrm{unop}$ to both sides. The left side becomes $\mathrm{unop}(\mathrm{op}(a)) = a$, so $a = \mathrm{unop}(y)$. Conversely, assume $a = \mathrm{unop}(y)$. Apply $\mathrm{op}$ to both sides. The right side becomes $\mathrm{op}(\mathrm{unop}(y)) = y$, so $\mathrm{op}(a) = y$. $\square$

::: mathlib
`Opposite.op_eq_iff_eq_unop` · `Mathlib.Basic.Opposite`

The statement is `op x = y ↔ x = unop y`. The twin `Opposite.unop_eq_iff_eq_op` moves `unop` across an equation. A proof uses them with `rw` to bring a goal on `αᵒᵖ` back to a goal on `α`.

<?decl Opposite.op_eq_iff_eq_unop?>
:::

**Theorem (Properties that pass to the opposite).** Let $\alpha$ be a type.

1. If $\alpha$ is nonempty, then $\alpha^{\mathrm{op}}$ is nonempty.
2. If $\alpha$ is a subsingleton, then $\alpha^{\mathrm{op}}$ is a subsingleton.

*Proof.* 1. Let $a : \alpha$. Then $\mathrm{op}(a)$ is a term of $\alpha^{\mathrm{op}}$. 2. Let $x, y : \alpha^{\mathrm{op}}$. The terms $\mathrm{unop}(x)$ and $\mathrm{unop}(y)$ of $\alpha$ are equal, because $\alpha$ is a subsingleton. The map $\mathrm{unop}$ is injective by the previous theorem, so $x = y$. $\square$

The proof of part 2 is the general rule: the domain of an injective map into a subsingleton is a subsingleton. Mathlib states these facts as the instances `Opposite.instNonempty`, `Opposite.instSubsingleton` and `Opposite.instInhabited`. The instance `Opposite.small` states that the opposite of a small type is small, by the equivalence of the previous theorem.

**Theorem (The reversed relation).** Let $r$ be a relation on $\alpha$.

1. For $a, b : \alpha$, $r^{\mathrm{op}}(\mathrm{op}(a), \mathrm{op}(b))$ holds if and only if $r(b, a)$.
2. If $r$ is reflexive, then $r^{\mathrm{op}}$ is reflexive.
3. If $r$ is transitive, then $r^{\mathrm{op}}$ is transitive.
4. If $r$ is antisymmetric, then $r^{\mathrm{op}}$ is antisymmetric.

So the opposite of a partial order is a partial order.

*Proof.* 1. By definition, $r^{\mathrm{op}}(\mathrm{op}(a), \mathrm{op}(b))$ is $r(\mathrm{unop}(\mathrm{op}(b)), \mathrm{unop}(\mathrm{op}(a)))$. The rule $\mathrm{unop}(\mathrm{op}(c)) = c$ makes this $r(b, a)$.

2. Let $x : \alpha^{\mathrm{op}}$. The statement $r^{\mathrm{op}}(x, x)$ is $r(\mathrm{unop}(x), \mathrm{unop}(x))$, which holds because $r$ is reflexive.

3. Let $r^{\mathrm{op}}(x, y)$ and $r^{\mathrm{op}}(y, z)$. By definition, $r(\mathrm{unop}(y), \mathrm{unop}(x))$ and $r(\mathrm{unop}(z), \mathrm{unop}(y))$. Take the second statement first. Transitivity of $r$ gives $r(\mathrm{unop}(z), \mathrm{unop}(x))$. This is $r^{\mathrm{op}}(x, z)$.

4. Let $r^{\mathrm{op}}(x, y)$ and $r^{\mathrm{op}}(y, x)$. By definition, $r(\mathrm{unop}(y), \mathrm{unop}(x))$ and $r(\mathrm{unop}(x), \mathrm{unop}(y))$. Antisymmetry of $r$ gives $\mathrm{unop}(x) = \mathrm{unop}(y)$. The map $\mathrm{unop}$ is injective, so $x = y$. $\square$

The proof of part 3 shows the order of the steps. The chain $x$, $y$, $z$ in $\alpha^{\mathrm{op}}$ becomes the chain $\mathrm{unop}(z)$, $\mathrm{unop}(y)$, $\mathrm{unop}(x)$ in $\alpha$. In a category, this reversal is the rule $(f \circ g)^{\mathrm{op}} = g^{\mathrm{op}} \circ f^{\mathrm{op}}$ for the composition of arrows.

::: mathlib
`Quiver.opposite` · `Mathlib.Combinatorics.Quiver.Basic`

The instance gives `Vᵒᵖ` the arrows `a ⟶ b := (unop b ⟶ unop a)ᵒᵖ`, the reversed relation with arrows in place of proofs. `Quiver.Hom.op` sends `f : X ⟶ Y` to an arrow `op Y ⟶ op X`. In a category, `CategoryTheory.op_comp` states that `op` reverses the order of a composite. Volume 24 treats the opposite category.

<?decl Quiver.opposite?>
:::

### Examples

**Example (Divisibility reversed).** Let $r$ be divisibility $a \mid b$ on $\mathbb{N}$. By part 1 of the last theorem, $r^{\mathrm{op}}(\mathrm{op}(a), \mathrm{op}(b))$ holds if and only if $b \mid a$. So $r^{\mathrm{op}}(\mathrm{op}(6), \mathrm{op}(2))$ holds, since $2 \mid 6$, and $r^{\mathrm{op}}(\mathrm{op}(2), \mathrm{op}(6))$ fails, since $6 \nmid 2$. For $r$, the number $1$ is a least element, because $1 \mid a$ for every $a$. For $r^{\mathrm{op}}$, the term $\mathrm{op}(1)$ is a greatest element: $r^{\mathrm{op}}(\mathrm{op}(a), \mathrm{op}(1))$ is $1 \mid a$, which holds. In the same way $0$ is a greatest element for $r$, since $a \mid 0$ for every $a$, and $\mathrm{op}(0)$ is a least element for $r^{\mathrm{op}}$. Divisibility on $\mathbb{N}$ is reflexive, transitive and antisymmetric, so the theorem makes $r^{\mathrm{op}}$ a partial order on $\mathbb{N}^{\mathrm{op}}$.

**Example (No structure passes through).** The type $\mathbb{N}$ has an addition, and $2 + 3 = 5$. The module `Mathlib.Basic.Opposite` gives `ℕᵒᵖ` no addition. With this module alone, the term `op 2 + op 3` does not elaborate: instance search looks for an addition on `ℕᵒᵖ` and finds none. To compute, a proof goes back to $\mathbb{N}$: `unop (op 2) + unop (op 3)` is a term of $\mathbb{N}$, and it equals $2 + 3 = 5$ by `rfl`, because `unop (op a) = a` holds by definition.

**Example (The opposite of a finite type).** The type $\mathrm{Bool}$ has the two terms $\mathrm{true}$ and $\mathrm{false}$. The type $\mathrm{Bool}^{\mathrm{op}}$ has the two terms $\mathrm{op}(\mathrm{true})$ and $\mathrm{op}(\mathrm{false})$. They are different, because $\mathrm{op}$ is injective and $\mathrm{true} \neq \mathrm{false}$. Every term $x$ is one of them: $x = \mathrm{op}(\mathrm{unop}(x))$, and $\mathrm{unop}(x)$ is $\mathrm{true}$ or $\mathrm{false}$. So $\mathrm{Bool}^{\mathrm{op}}$ has exactly two terms. In general, `Opposite.equivToOpposite` carries a count of the terms of $\alpha$ to $\alpha^{\mathrm{op}}$.

**Counterexample (A new name is not a new type).** A first idea for the reversed order is a definition `def Rev (α : Type) : Type := α`, with an instance of the order $\ge$ on `Rev α`. A definition of this kind is a *type synonym*. Lean can unfold it when it checks that two terms are equal by definition, so `Rev ℕ` and `ℕ` are the same type up to unfolding. Then a lemma about the order of $\mathbb{N}$ can apply to terms of `Rev ℕ`, and a proof can mix the two orders without a warning. The structure `Opposite` closes this gap. The type `ℕᵒᵖ` does not unfold to `ℕ`, so a lemma about $\mathbb{N}$ never applies to a term of `ℕᵒᵖ`, and the only instances on `ℕᵒᵖ` are the instances that the library declares for it. Mathlib uses a type synonym for `OrderDual` and controls the instances on it with care. For categories it uses the structure.

### The library around it

The module `Mathlib.Basic.Opposite` is short. It defines `Opposite`, the notation `αᵒᵖ`, the lemmas `Opposite.op_injective`, `Opposite.unop_injective`, `Opposite.op_inj_iff`, `Opposite.unop_inj_iff`, `Opposite.op_surjective` and `Opposite.unop_surjective`, the equivalence `Opposite.equivToOpposite`, and the instances for `Inhabited`, `Nonempty`, `Subsingleton` and `Small`. The previous section lists the same lemmas with the other wrappers of this chapter.

The structure carries the category theory of Mathlib. The instances `Quiver.opposite`, `CategoryTheory.CategoryStruct.opposite` and `CategoryTheory.Category.opposite` make `Cᵒᵖ` a category, with `CategoryTheory.op_id`, `CategoryTheory.op_comp` and `CategoryTheory.unop_comp` as the rules for identities and composites. A presheaf on $C$ is a functor on `Cᵒᵖ`.

Three other wrappers reverse other structures. `MulOpposite α`, written `αᵐᵒᵖ`, reverses a multiplication: $\mathrm{op}(a b) = \mathrm{op}(b)\,\mathrm{op}(a)$. `AddOpposite α` reverses an addition. `OrderDual α`, written `αᵒᵈ`, reverses an order, with the equivalence `OrderDual.toDual : α ≃ αᵒᵈ`. Each of them has its own maps and lemmas, with the same pattern of names as `Opposite`.

#### Common errors

1. A learner applies a lemma about $\alpha$ to a term of `αᵒᵖ`. The types differ, and the lemma does not apply. Write the term as `op a`, or apply the lemma to `unop x`.
2. A learner expects `op` to be the identity function. It is a constructor of a new type. The equation `unop (op a) = a` holds by `rfl`, but `op a = a` is not a well typed statement.
3. A learner confuses `Opposite` with `MulOpposite` or `OrderDual`. Each wrapper has its own `op` map: `MulOpposite.op` is not `Opposite.op`.

### Exercises

1. (A) Prove that $\mathrm{unop} : \alpha^{\mathrm{op}} \to \alpha$ is injective, from the rule $\mathrm{op}(\mathrm{unop}(x)) = x$.
2. (A) Let $r$ be a relation on $\alpha$. Prove that $(r^{\mathrm{op}})^{\mathrm{op}}(\mathrm{op}(\mathrm{op}(a)), \mathrm{op}(\mathrm{op}(b)))$ holds if and only if $r(a, b)$.
3. (B) A relation $r$ is *total* if $r(a, b)$ or $r(b, a)$ for all $a, b$. Prove that $r^{\mathrm{op}}$ is total when $r$ is total.
4. (B) Let $m : \alpha$ satisfy $r(m, a)$ for every $a$. Prove that $r^{\mathrm{op}}(x, \mathrm{op}(m))$ for every $x : \alpha^{\mathrm{op}}$. Apply the result to the order $\le$ on $\mathbb{N}$ and $m = 0$.
5. (B) Let $f : \alpha \to \beta$, and define $f^{\mathrm{op}} : \alpha^{\mathrm{op}} \to \beta^{\mathrm{op}}$ by $f^{\mathrm{op}}(x) = \mathrm{op}(f(\mathrm{unop}(x)))$. Prove that $f^{\mathrm{op}}$ is injective if and only if $f$ is injective.
6. (C) Let $r$ be a relation on $\alpha$ and $s$ a relation on $\beta$. A map $f : \alpha \to \beta$ is *monotone* if $r(a, b)$ implies $s(f(a), f(b))$. Prove that $f$ is monotone for $r$ and $s$ if and only if $f^{\mathrm{op}}$ of Exercise 5 is monotone for $r^{\mathrm{op}}$ and $s^{\mathrm{op}}$. Then show that a map $g : \alpha \to \beta$ with $r(a, b) \Rightarrow s(g(b), g(a))$ gives a monotone map $\alpha \to \beta^{\mathrm{op}}$ for $r$ and $s^{\mathrm{op}}$.

### Notes and history

The opposite category is a standard tool of category theory, and every textbook of the subject defines it, for example the book of Mac Lane on categories. It gives the *principle of duality*: each theorem about all categories gives a dual theorem, with each arrow reversed. The reversed order of a partial order is the special case of a category with at most one arrow between two objects.

### Reference

<?reference?>

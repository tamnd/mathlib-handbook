---
title: to_additive and to_dual
kind: api
modules:
  - Mathlib.Tactic.Translate.Attributes
  - Mathlib.Tactic.Translate.Core
  - Mathlib.Tactic.Translate.Expr
  - Mathlib.Tactic.Translate.GuessName
  - Mathlib.Tactic.Translate.Reorder
  - Mathlib.Tactic.Translate.TagUnfoldBoundary
  - Mathlib.Tactic.Translate.ToAdditive
  - Mathlib.Tactic.Translate.ToDual
  - Mathlib.Tactic.Translate.UnfoldBoundary
  - Mathlib.Tactic.ToAdditive
  - Mathlib.Tactic.ToDual
explains:
  E2: [Mathlib.Tactic.Translate.TranslateData, Mathlib.Tactic.Translate.Config, Mathlib.Tactic.Translate.RelevantArg, Mathlib.Tactic.ToAdditive.nameDict, Mathlib.Tactic.ToDual.nameDict, Mathlib.Tactic.GuessName.guessName, Mathlib.Tactic.Translate.ArgReorder, "Mathlib.Tactic.Translate.Permutation.permute!", Mathlib.Tactic.UnfoldBoundary.UnfoldBoundaries]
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

## to_additive and to_dual

### Overview

Many theorems of Mathlib come in pairs. A theorem about groups written with $\cdot$ has a twin about additive groups written with $+$: `mul_comm` and `add_comm`, `Finset.prod_range_succ` and `Finset.sum_range_succ`. A theorem about orders has a dual with the order reversed: `min_le_left` and `le_max_left`, the top element and the bottom element. Mathlib writes only one theorem of each pair. The attribute `@[to_additive]` makes the additive twin, and the attribute `@[to_dual]` makes the dual. Both translate the statement and the proof term, and the kernel checks the result as a new theorem.

This section explains how the translation works, the options that the user can give, and the faults that need a fix by hand. A reader who only uses Mathlib needs one fact from it: the additive name of a lemma is a translation of the multiplicative name, so `Finset.prod_le_prod` has the twin `Finset.sum_le_sum`, and a search for one finds the other.

### The library around it

#### The attribute to_additive

```lean
@[to_additive]
theorem mul_comm' {α} [CommSemigroup α] (x y : α) : x * y = y * x := mul_comm x y
```

This code makes a second theorem `add_comm'` with the statement `x + y = y + x` in an `AddCommSemigroup`. The attribute reads each constant in the name, the type and the proof. It replaces `CommSemigroup` with `AddCommSemigroup`, the product `x * y` with the sum `x + y`, and each constant that already has an additive twin with this twin. The new proof is the old proof with these replacements, so it is correct when the replacement maps each structure to a structure with the same axioms.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.Translate.TranslateData` | the data of one translation: the attribute, the dictionary, the table of known pairs |
| `Mathlib.Tactic.ToAdditive.data` | the data for `to_additive` |
| `Mathlib.Tactic.ToDual.data` | the data for `to_dual` |
| `Mathlib.Tactic.Translate.Config` | the options of one use of the attribute |
| `Mathlib.Tactic.Translate.addTranslationAttr` | the function that runs the translation and adds the new declaration |

The module `Mathlib.Tactic.Translate.Core` has the common code. One function, `Mathlib.Tactic.Translate.transformDeclRec`, translates a declaration and the auxiliary declarations that it uses, such as the equation lemmas. The modules `Mathlib.Tactic.Translate.ToAdditive` and `Mathlib.Tactic.Translate.ToDual` give the two instances of `Mathlib.Tactic.Translate.TranslateData`. The modules `Mathlib.Tactic.ToAdditive` and `Mathlib.Tactic.ToDual` put the attributes on the basic constants of the core of Lean, such as `Mul` and the relation `≤`, so that the translation knows them.

#### When a constant is not translated

A product of natural numbers must stay a product: a theorem about $(n \cdot m : \mathbb{N})$ does not become a theorem about $n + m$. The translation uses a rule. Each constant has a relevant argument, the type of its structure, usually the first argument. The constant is translated only if this argument contains no fixed type such as `ℕ` or `ℝ`. So `x * y` with `x y : α` becomes an addition, and `n * m` with `n m : ℕ` stays a product. The type `Mathlib.Tactic.Translate.RelevantArg` records the position of this argument.

The options change the rule. With `(dont_translate := α)`, the operations on $\alpha$ stay as they are. With `(relevant_arg := n)`, the relevant argument of a constant becomes the argument with index $n$. The attribute `@[to_additive_dont_translate]` on a type turns off the translation of this type, and `@[to_additive_do_translate]` turns it on for a fixed type that has no structure to translate. The variant `@[to_additive?]` prints the new declaration and the value of `relevant_arg`, which is useful when the result has an error of type.

#### Names

The new name comes from the old name. The function `Mathlib.Tactic.GuessName.guessName` splits the name at each `_` and at each change of case, translates each part with a dictionary, and fixes some abbreviations. The dictionary `Mathlib.Tactic.ToAdditive.nameDict` maps `mul` to `add`, `one` to `zero`, `inv` to `neg`, `div` to `sub`, `prod` to `sum` and `finprod` to `finsum`. The dictionary `Mathlib.Tactic.ToDual.nameDict` maps `top` to `bot`, `inf` to `sup`, `min` to `max`, `liminf` to `limsup`, and the reverse. A name can also be given in full: `@[to_additive add_foo]`.

The command `insert_to_additive_translation QuotientGroup QuotientAddGroup` adds a translation of a namespace. The command `to_additive_name_hint` adds a hint for a part of a name that the dictionary does not know. The documentation string of the old declaration is not copied, so a theorem with a documentation string must give the new string in the attribute: `@[to_additive /-- Addition is commutative. -/]`.

#### Options for existing declarations and other attributes

| Option | Effect |
|---|---|
| `existing` | use a declaration that exists already as the twin, and record the pair |
| `self` | the declaration is its own twin, up to a reorder of the arguments |
| `none` | the declaration has no twin |
| `(attr := simp)` | put the attribute `simp` on both declarations |
| `(reorder := 3 4)` | reorder the arguments of the new declaration |
| `(rename := x → a)` | rename the bound variables of the new declaration |

The form `attribute [to_additive foo_add_bar] foo_bar` records a pair of two theorems that already exist. Then later translations replace `foo_bar` with `foo_add_bar`. The option `(attr := simps)` passes the lemmas that `@[simps]` makes to the translation too. The module `Mathlib.Tactic.Translate.Attributes` lets other attributes that make declarations join in this way, with `Mathlib.Tactic.registerGeneratingAttr`.

#### Reorder of arguments

Some pairs differ in the order of the arguments. The power $a^n$ is `HPow.hPow a n`, and its additive twin $n \bullet a$ is `HSMul.hSMul n a`. The dual of $a \le b$ is $b \le a$, so the relation `≤` has the attribute `to_dual self (reorder := 3 4)`, which swaps its third and fourth arguments. A reorder is a permutation in the notation of disjoint cycles: `1 2 3, 4 5` moves the first argument to the second place, the second to the third, the third to the first, and swaps the fourth and the fifth.

The type `Mathlib.Tactic.Translate.ArgReorder` stores a reorder, and `Mathlib.Tactic.Translate.Permutation.permute!` applies it to an array of arguments. With `existing` or `self`, the function `Mathlib.Tactic.Translate.guessReorder` compares the two types and finds the reorder, so the user rarely writes it. For example `le_total : ∀ a b, a ≤ b ∨ b ≤ a` is its own dual after a swap of $a$ and $b$, and `@[to_dual self]` finds this swap.

#### Definitions that are not their own dual

Some definitions have a dual that is not the dual of their value. The interval `Set.Ico a b` is $\{x \mid a \le x \land x < b\}$, and its dual is `Set.Ioc b a`. The predicate `Monotone f` is its own dual, but its value is not. A proof that unfolds such a definition gives a translated term of the wrong type. The module `Mathlib.Tactic.Translate.UnfoldBoundary` fixes this. It checks the translated term and, at each mismatch of types, inserts a cast: an equation for a proposition, or a function for a type. The structure `Mathlib.Tactic.UnfoldBoundary.UnfoldBoundaries` holds the casts. The commands `to_dual_insert_cast` and `to_dual_insert_cast_fun` of the module `Mathlib.Tactic.Translate.TagUnfoldBoundary` declare them.

#### Common errors

1. The new theorem of `@[to_additive]` has an error of type, because a constant stayed multiplicative. Its relevant argument contains a fixed type. Run `set_option trace.translate_detail true` and search for the fixed type, then give it `@[to_additive]` or `@[to_additive_do_translate]`.
2. `@[to_additive]` on a structure fails. The additive structure must be written by hand first. Then the attribute records the pairs of the fields.
3. The attribute warns that the name of the twin does not differ from the old name. The name has no part in the dictionary. Give the name in full, as in `@[to_additive add_foo]`.

### Exercises

1. (A) Give the name that `@[to_additive]` makes from `Finset.prod_mul_distrib`, and check it with `#check`.
2. (A) Give the name that `@[to_dual]` makes from `inf_le_left`, and state the dual theorem.
3. (B) Explain why the theorem `(2 : ℕ) * n = n + n` is not translated to a statement about $2 + n$.
4. (B) Write the reorder of the arguments that turns `HPow.hPow a n` into `HSMul.hSMul n a`, and explain why `to_additive` needs it.
5. (B) Write a lemma about `Monoid` with `@[to_additive (attr := simp)]`, and check that both lemmas have the attribute `simp`.
6. (C) The dual of `Set.Ico a b` is `Set.Ioc b a`. Prove `Set.Ico a b = {x | a ≤ x ∧ x < b}` and the dual statement, and explain why the translated proof needs a cast.

### Reference

<?reference?>

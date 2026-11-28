---
title: Generators of declarations and terms
kind: api
modules:
  - Mathlib.Tactic.MkIffOfInductiveProp
  - Mathlib.Tactic.ProxyType
  - Mathlib.Tactic.ProdAssoc
  - Mathlib.Tactic.TermCongr
  - Mathlib.Tactic.ToExpr
  - Mathlib.Tactic.ToLevel
  - Mathlib.Tactic.ToFun
  - Mathlib.Tactic.OfNat
  - Mathlib.Tactic.WithoutCDot
  - Mathlib.Tactic.SetNotationForOrder
  - Mathlib.Tactic.Spread
explains:
  E2: [Mathlib.Tactic.MkIff.mkIffOfInductivePropImpl, Mathlib.Tactic.MkIff.Shape, Mathlib.ProxyType.ProxyEquivConfig, Mathlib.ProxyType.ensureProxyEquiv, Lean.Expr.ProdTree, Lean.Expr.mkProdEquiv, Mathlib.Tactic.TermCongr.cHole, Mathlib.Tactic.TermCongr.CongrResult, UsesSetNotationForOrder]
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

## Generators of declarations and terms

### Overview

Some declarations of Mathlib are not written by hand. The characterization of an inductive predicate as a disjunction, the equivalence between an inductive type and a sum of products, the equivalence between two ways to group a product of types: each one follows from the form of a definition, so a program can write it. This section explains the commands, attributes and term elaborators that write such declarations and terms.

The section has three parts. The first part is the generators of declarations: `mk_iff`, `proxy_equiv%`, `prod_assoc%` and `to_fun`. The second part is the quotation `congr(...)`, which builds an equation from a pattern. The third part is the small notations that make statements readable: `ofNat()`, the set notation on orders, `without_cdot()` and the spread syntax of structures.

### The library around it

#### mk_iff for inductive predicates

An inductive predicate is defined by its constructors. A proof often needs the converse: if the predicate holds, then one of the constructors applies. The attribute `@[mk_iff]` writes this as a theorem with $\leftrightarrow$.

```lean
@[mk_iff]
inductive Even' : ℕ → Prop
  | zero : Even' 0
  | add_two (n : ℕ) : Even' n → Even' (n + 2)
```

This adds the theorem `even'_iff : Even' a ↔ a = 0 ∨ ∃ n, Even' n ∧ a = n + 2`. The name is the name of the predicate with a small first letter and the end `_iff`, unless the user gives one. The command `mk_iff_of_inductive_prop List.IsChain List.isChain_iff` does the same for a predicate that is already declared.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.MkIff.mkIffOfInductivePropImpl` | builds the statement and the proof |
| `Mathlib.Tactic.MkIff.constrToProp` | the disjunct for one constructor: an $\exists$ over its arguments and a conjunction of its hypotheses and equations |
| `Mathlib.Tactic.MkIff.Shape` | the form of one disjunct: which variables stay and how many equations it has |
| `Mathlib.Tactic.MkIff.toCases` | the proof of the direction $\to$, by cases on the predicate |
| `Mathlib.Tactic.MkIff.toInductive` | the proof of the direction $\leftarrow$, by the constructors |

When an index of a constructor is a variable, the disjunct uses this variable and has no equation for it. The function `Mathlib.Tactic.MkIff.compactRelation` makes this simplification, so the result has no trivial equation such as `n = n`.

#### Proxy types and the products of types

The term `proxy_equiv% α` gives an equivalence between an inductive type $\alpha$ and a proxy type built from `Unit`, `PLift`, `Sigma`, `Empty` and `Sum`. The type must not be recursive and must have no indices. For a type with the constructors `a`, `b : Bool → T` and `c : (x : Fin n) → Fin x → T`, the proxy type is `Unit ⊕ Bool ⊕ (x : Fin n) × Fin x`. The use is to move instances along the equivalence: if the proxy type has an instance of `Fintype` or `DecidableEq`, then the type has one too. The handlers of `deriving Fintype` use this. The structure `Mathlib.ProxyType.ProxyEquivConfig` holds the names and the builders of the proxy type, and `Mathlib.ProxyType.ensureProxyEquiv` defines the type and the equivalence if they do not exist yet.

The term `prod_assoc%` gives the evident equivalence between two products of types that differ only in the brackets.

```lean
example {α β γ δ : Type*} : (α × β) × (γ × δ) ≃ α × (β × γ) × δ := prod_assoc%
```

The type `Lean.Expr.ProdTree` is the tree of a product, with the factors at the leaves. The function `Lean.Expr.mkProdEquiv` reads the two trees, checks that they have the same leaves in the same order, and builds the two maps from the two projections and pairs. The two maps are inverse by `rfl`.

The attribute `@[to_fun]` on a lemma `foo` makes a lemma `fun_foo`. Its statement is the result of `pull fun _ ↦ _` on the type of `foo`. A typical use is the applied form of a lemma of continuity: from a statement about `f + g` it makes the statement about `fun x ↦ f x + g x`.

The module `Mathlib.Tactic.ToExpr` gives instances that turn values into terms of Lean. A tactic needs them to write a numeral or a list into a proof term. The module `Mathlib.Tactic.ToLevel` gives the class that does the same for universe levels.

#### Congruence quotations

The term `congr($hf $hx)`, with `hf : f = f'` and `hx : x = x'`, is a proof of `f x = f' x'`. In general, the term inside `congr(...)` is a pattern, and each `$h` in it is a hole that is filled by an equation $h$. The result is the equation between the pattern with the left sides and the pattern with the right sides.

```lean
example (a b c d : ℕ) (h₁ : a = b) (h₂ : c = d) : a * c + 1 = b * d + 1 :=
  congr($h₁ * $h₂ + 1)
```

The elaborator works in three steps. It elaborates the pattern twice, once with each hole replaced by the left side of its equation and once with the right side. The function `Mathlib.Tactic.TermCongr.cHole` marks the holes in both terms. Then it unifies the two terms with the two sides of the goal, if the goal is known. Last, it walks the two terms at the same time and builds the proof. At an application it uses a congruence lemma that proves the equality of instance arguments, such as `Decidable` or `Fintype`, by the fact that these types have at most one element.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.TermCongr.cHole` | a hole with its value and its proof, used during elaboration |
| `Mathlib.Tactic.TermCongr.CongrResult` | the two sides and a proof of $=$ or of heterogeneous equality |
| `Mathlib.Tactic.TermCongr.CongrResult.iff` | the result as an $\leftrightarrow$, for a goal between propositions |
| `Mathlib.Tactic.TermCongr.mkCongrOf` | the walk that builds the proof |

The quotation does more than `congr_arg` and `congr_fun`: the function can have implicit arguments and dependent types. A hole can also hold a proof of $\leftrightarrow$ or of heterogeneous equality.

#### Notations for statements

The macro `ofNat(n)` stands for `no_index (OfNat.ofNat n)`. A lemma about all numerals must state the numeral in this form, or `simp` does not find it. For example, a lemma states `(ofNat(n) : R) = n` with the hypothesis `[n.AtLeastTwo]`.

The notation of sets on orders lets `⊆`, `⊂`, `⊇` and `⊃` mean `≤`, `<`, `≥` and `>` on a type with the attribute `@[use_set_notation_for_order]`, and lets `∪` and `∩` mean the binary supremum and infimum. The types `Set α` and `Finset α` have it. Thus `s ⊆ t` for sets is the order of the lattice, and a lemma about `≤` applies to it with no rewrite. The attribute makes an instance of the class `UsesSetNotationForOrder`, and the elaborator looks for this instance after it knows the type of the two sides. If the type is still unknown, a linter warns and asks for a type annotation such as `(_ : Set _) ⊆ _`. The types `Multiset α` and `List α` do not have the attribute, because there `≤` and `⊆` are different relations. The attribute `@[to_set_notation]` makes the version of an order lemma for these types, with a translated name: it makes `subset_trans` from `le_trans`. The linter `Mathlib.Meta.SetNotationForOrder.subsetDotNotationLinter` warns when a lemma in the namespace `Subset` is about `≤`, because then the dot notation needs the namespace of `≤`.

The term `without_cdot(e)` is a pair of brackets that does not read `·` as a function. A macro uses it to quote the syntax of the user, so that a `·` of the user does not become a function inside the macro. The module `Mathlib.Tactic.Spread` keeps the syntax `__ := inst` in a structure instance, which copies the fields of the instance `inst`.

#### Common errors

1. `@[mk_iff]` gives a statement with an equation `a = n + 2` where the user wants `Even' (a - 2)`. The command follows the form of the constructors. State the other form by hand and prove it from the generated theorem.
2. `proxy_equiv%` fails on a recursive type such as a type of trees. The proxy type is defined for types that are not recursive only. Write the equivalence by hand, or derive the instance with another handler.
3. A lemma about `(2 : R)` is not used by `simp` on `(5 : R)`. The lemma names one numeral. State it with `ofNat(n)` and the hypothesis `[n.AtLeastTwo]`, so that it applies to each numeral.

### Exercises

1. (A) Write the statement that `@[mk_iff]` makes for an inductive predicate with the constructors `refl : R a a` and `step : R a b → R b c → R a c`.
2. (A) Prove `a + c = b + d` from `h₁ : a = b` and `h₂ : c = d` with `congr($h₁ + $h₂)`.
3. (B) Give the proxy type of an inductive type with the constructors `none` and `some : α → T`, and explain why it has an instance of `Fintype` when $\alpha$ has one.
4. (B) Give the equivalence `(α × β) × γ ≃ α × β × γ` with `prod_assoc%`, and write the two maps by hand.
5. (B) Explain why `s ⊆ t` and `s ≤ t` are the same term for `s t : Set α`, and why this fails for lists.
6. (C) Prove `List.isChain_iff` by hand by cases on the list, and compare the proof with the two directions that `Mathlib.Tactic.MkIff.mkIffOfInductivePropImpl` builds.

### Reference

<?reference?>

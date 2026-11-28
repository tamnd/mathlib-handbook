---
title: Deriving Countable, Encodable, Fintype and Traversable
kind: api
modules:
  - Mathlib.Tactic.DeriveCountable
  - Mathlib.Tactic.DeriveEncodable
  - Mathlib.Tactic.DeriveFintype
  - Mathlib.Tactic.DeriveTraversable
explains:
  E2: [Mathlib.Deriving.Countable.mkCountableInstance, Mathlib.Deriving.Countable.encode_injective, Mathlib.Deriving.Countable.cons_eq_imp, Mathlib.Deriving.Countable.pair_encode_step, Mathlib.Deriving.Encodable.mkEncodableInstance, Mathlib.Deriving.Fintype.mkFintype, Mathlib.Deriving.Fintype.mkFintypeEnum, Mathlib.Deriving.Traversable.deriveTraversable, Mathlib.Deriving.Traversable.deriveLawfulTraversable, Mathlib.Deriving.Traversable.higherOrderDeriveHandler]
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

## Deriving Countable, Encodable, Fintype and Traversable

### Overview

A `deriving` clause after an inductive type asks Lean to write an instance of a class for the type. Lean has handlers for some classes, for example `DecidableEq` and `Repr`. The four modules of this section add handlers for classes of Mathlib. After `deriving Countable`, Lean proves that the new type is countable. After `deriving Encodable`, it builds an explicit injection into $\mathbb{N}$ with a partial inverse. After `deriving Fintype`, it builds the finite set of all elements. After `deriving Traversable`, it builds the functions `map` and `traverse` for a type of containers, and with `deriving LawfulTraversable` it also proves their laws.

Each handler writes ordinary declarations: functions, theorems and an instance. So a derived instance is not a new axiom. It is a proof that the handler writes for the user, and Lean checks it like any other proof. This section gives the mathematics of each construction, the shapes of types that each handler accepts, and the errors that a user sees.

The main idea for `Countable` and `Encodable` is the same. A value of an inductive type is a tree: a constructor with its arguments. The handler writes the tree as a natural number with the pairing function `Nat.pair`. The section proves that this code is injective, which is the property that both classes need.

### The library around it

#### The countable handler

The module `Mathlib.Tactic.DeriveCountable` registers the function `Mathlib.Deriving.Countable.mkCountableInstance` as the handler for `Countable`. A type `α` is countable if there is an injective function `α → ℕ`. The class `Countable` stores only the existence of such a function, so the handler can use a code that is not computable.

For each type `α` with an instance of `Countable`, the definition `Mathlib.Deriving.Countable.encode` chooses an injection into $\mathbb{N}$ with the theorem `Countable.exists_injective_nat`. The theorem `Mathlib.Deriving.Countable.encode_injective` states that this choice is injective. For a new type `T`, the handler writes a function `T.toNat`. A value with constructor number $k$ and arguments $x_1, \dots, x_m$ goes to the number

$$\mathrm{pair}(k, \mathrm{pair}(c_1, \mathrm{pair}(c_2, \dots \mathrm{pair}(c_m, 0)\dots))),$$

where $c_i$ is `encode x_i` for an argument of another type, and $c_i$ is `T.toNat x_i` for a recursive argument. This is a list of numbers, tagged with the number of the constructor.

The handler then writes the theorem `T.toNat_injective`. Its proof takes two values, compares their constructors, and peels the pairs one at a time. The lemma `Mathlib.Deriving.Countable.cons_eq_imp` is one step: from $\mathrm{pair}(a, b) = \mathrm{pair}(a', b')$ it gives $a = a'$ and $b = b'$, by the theorem `Nat.pair_eq_pair`. The lemma `Mathlib.Deriving.Countable.pair_encode_step` is the same step for a head of the form `encode x`. It uses `Mathlib.Deriving.Countable.encode_injective` to get $x = x'$ from the equal codes. For two values with the same constructor, the lemma `Mathlib.Deriving.Countable.cons_eq_imp_init` is the first step: it removes the common tag. For two different constructors, `Mathlib.Deriving.Countable.cons_eq_imp` gives an equation of two different tags, which is false, so the case closes. A recursive argument uses the theorem `T.toNat_injective` itself, by recursion. Last, the handler writes the instance from `T.toNat` and its injectivity.

The handler accepts structures, recursive types, types with indices and mutual types. It rejects a nested type, such as a type with a constructor `mk (xs : List T)`, and a reflexive type, such as a type with a constructor `mk (f : ℕ → T)`. For these, the clause `deriving Countable` fails with the message `None of the deriving handlers for class Countable applied to T`. For some reflexive types, no handler can succeed: the type of the well-founded trees with $\mathbb{N}$-branching is uncountable.

#### The encodable handler

The class `Encodable` asks for more: a function `Encodable.encode : α → ℕ` and a function `Encodable.decode : ℕ → Option α` with the law `Encodable.encodek`, which states that `decode (encode a) = some a`. Both functions must be computable. The module `Mathlib.Tactic.DeriveEncodable` registers the handler `Mathlib.Deriving.Encodable.mkEncodableInstance`.

The handler goes through an auxiliary type of trees. A tree is either a leaf that holds a natural number, or a node with two subtrees. The code of a leaf $n$ is $\mathrm{pair}(0, n)$. The code of a node with subtrees $a$ and $b$ is $\mathrm{pair}(\mathrm{code}(a) + 1, \mathrm{code}(b))$.

**Theorem.** The code of trees is injective.

*Proof.* Let $s$ and $t$ be trees with the same code. The proof is by induction on $s$. By `Nat.pair_eq_pair`, the two pairs have the same first component and the same second component. If $s$ is a leaf $n$, the first component is $0$. A node has a first component of the form $m + 1$, which is not $0$, so $t$ is also a leaf $n'$. Then $n = n'$ from the second components. If $s$ is a node with subtrees $a$ and $b$, then $t$ is also a node, with subtrees $a'$ and $b'$, by the same argument. The first components give $\mathrm{code}(a) + 1 = \mathrm{code}(a') + 1$, so $\mathrm{code}(a) = \mathrm{code}(a')$, and the second components give $\mathrm{code}(b) = \mathrm{code}(b')$. By the hypothesis of induction, $a = a'$ and $b = b'$. So $s = t$. $\square$

The source of the module also builds the inverse function, with `Nat.unpair`, so the code is a bijection from the trees to $\mathbb{N}$. For a new type `T`, the handler writes a function to trees. It sends a constructor with number $k$ and arguments $x_1, \dots, x_m$ to a list of trees tagged with the leaf $k$, as in the countable handler. It also writes a function back, from trees to `Option T`. This function returns `none` on a tree of the wrong shape, and it uses `Encodable.decode` on each argument. Then it proves that the function back undoes the function to trees, by cases and `Encodable.encodek`. Last, it applies `Encodable.ofLeftInjection`.

**Fact.** Let $f : \beta \to \alpha$ and $g : \alpha \to \mathrm{Option}\ \beta$ with $g(f(b)) = \mathrm{some}\ b$ for each $b$. If $\alpha$ is encodable, then $\beta$ is encodable.

*Reason.* Put $\mathrm{encode}(b) = \mathrm{encode}(f(b))$, and let $\mathrm{decode}(n)$ be $g(a)$ if $\mathrm{decode}(n) = \mathrm{some}\ a$ in $\alpha$, and $\mathrm{none}$ otherwise. Then $\mathrm{decode}(\mathrm{encode}(b))$ is $g(f(b))$ by the law of $\alpha$, and this is $\mathrm{some}\ b$. This is the definition `Encodable.ofLeftInjection`. $\square$

The encodable handler accepts structures, recursive types and mutual types. It rejects nested types, reflexive types and types with indices. The code is computable, so `#eval Encodable.encode x` gives a number. The tests of Mathlib show this with a value of a small recursive type, and the number has 14 digits. The codes grow fast, because $\mathrm{pair}(a, b)$ is at least the square of the larger of $a$ and $b$. So the codes are good for proofs and not for storage.

#### The finite type handler

The module `Mathlib.Tactic.DeriveFintype` registers a handler for `Fintype`. The function `Mathlib.Deriving.Fintype.mkFintype` chooses one of two methods.

If all constructors have no arguments, the type is an enumeration. Then `Mathlib.Deriving.Fintype.mkFintypeEnum` writes the list `T.enumList` of all constructors in their order. It proves that the list has no duplicates and that it contains each element, by a computation with the index of each constructor. The proof has a length that is linear in the number of constructors.

Otherwise, the handler uses a proxy type, as in the second section of this chapter. For the type

```lean
inductive MyOption (α : Type*)
  | none
  | some (x : α)
  deriving Fintype
```

the proxy type is `Unit ⊕ α`. Each constructor becomes a summand, and the arguments of a constructor become a product or a dependent pair. The elaborator `proxy_equiv%` gives the equivalence of the type with its proxy, and `Fintype.ofEquiv` moves the instance of the proxy to the type. The handler adds an argument `[Fintype α]` for each type parameter and an argument of `Decidable` for each parameter that is a proposition. So the result is `Fintype (MyOption α)` under `[Fintype α]`.

The handler does not accept recursive types or types with indices. A recursive type with a constructor that has an argument, such as the lists, is infinite, so no handler can succeed there. When an instance needs more hypotheses than the handler adds, for example `DecidableEq α`, write the instance by hand with the term `derive_fintype%`. It runs the same construction for the given statement.

#### The traversable handlers

The module `Mathlib.Tactic.DeriveTraversable` registers handlers for four classes: `Functor`, `LawfulFunctor`, `Traversable` and `LawfulTraversable`. A type `T α` of containers gets the function `map f`, which applies `f` to each value of type `α` in the container and keeps the shape. The function `Mathlib.Deriving.Traversable.mkMap` writes it, and `Mathlib.Deriving.Traversable.mkTraverse` writes the function `traverse`, which does the same with an effect in an applicative functor. The function `Mathlib.Deriving.Traversable.deriveTraversable` builds the instance.

The handlers for the laws prove the equations of the classes, such as `map id = id`, by induction on the container and simplification. The functions `Mathlib.Deriving.Traversable.deriveLawfulTraversable` and `Mathlib.Deriving.Traversable.traversableLawStarter` do this. The function `Mathlib.Deriving.Traversable.higherOrderDeriveHandler` turns each of these functions into a deriving handler, with a list of the classes that it needs first. So `deriving LawfulTraversable` alone gives all four instances.

#### Common errors

1. The clause `deriving Countable` or `deriving Encodable` fails on a nested or reflexive type with the message that no handler applied. Write the instance by hand. For a nested type, an equivalence with a simpler type and `Countable.of_equiv` or `Encodable.ofEquiv` is often short.
2. The clause `deriving Fintype` fails on a recursive type, or when a parameter lacks an instance. Check that the type is finite. If it needs a hypothesis such as `DecidableEq α`, state the instance with this hypothesis and give `derive_fintype%` as its proof.
3. A derived `Encodable` instance gives a code that differs from a code that the user expects, for example in a computation with `#eval`. The code is a detail of the handler. A proof must use only the law `Encodable.encodek` and not the value of the code.

### Exercises

1. (A) Compute $\mathrm{pair}(0, 0)$, $\mathrm{pair}(1, 0)$ and $\mathrm{pair}(0, 1)$ with the formula of `Nat.pair`: it is $b^2 + a$ if $a < b$, and $a^2 + a + b$ otherwise. Then compute the code of the constructor with tag $1$ and no arguments in the countable handler.
2. (A) For the type with constructors `zero` and `succ (n : T)`, write the function `T.toNat` that the countable handler makes. Compute the codes of `zero` and `succ zero`.
3. (B) Prove the lemma `Mathlib.Deriving.Countable.cons_eq_imp` on paper from `Nat.pair_eq_pair`. Then prove `Mathlib.Deriving.Countable.pair_encode_step` from it and `Mathlib.Deriving.Countable.encode_injective`.
4. (B) Give the proxy type that the finite type handler makes for a structure with two fields of types `Bool` and `Fin 3`, and for a type with three constructors with no arguments. Which of the two methods does the handler use for each?
5. (B) Let $\alpha$ be encodable and let $p$ be a decidable predicate on $\alpha$. Use the fact on `Encodable.ofLeftInjection` with $f$ the inclusion of the subtype $\{a \mid p\,a\}$ into $\alpha$. Write the function $g$ and check its law.
6. (C) Let $T$ be the type of trees with a leaf and a node that takes a function $\mathbb{N} \to T$. Prove that $T$ is uncountable. Hint: for a function $e : \mathbb{N} \to T$, take the node with children $e(0), e(1), \dots$, and show that it is not a value of $e$. Then show that the type with a leaf and a node that takes a function from `Bool` is countable. Explain what this says about a handler for reflexive types.

### Reference

<?reference?>

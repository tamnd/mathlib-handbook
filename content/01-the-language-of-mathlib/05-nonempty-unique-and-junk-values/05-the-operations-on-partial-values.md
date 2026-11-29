---
title: The operations on partial values
kind: theory
modules:
  - Mathlib.Data.Part
  - Mathlib.Data.Option.NAry
explains:
  E2: [Part.none, Part.ofOption, Part.toOption, Part.equivOption, Part.assert, Part.bind, Part.map, Part.restrict, Part.unwrap, Option.map₂]
  E1: auto
lower:
  Part.none: "the bottom element of Part, the partial value with the empty domain; its use is one rule per operation, such as Part.bind_none and Part.map_none"
  Part.ofOption: "the coercion from Option to Part; its content is the two rules Part.coe_none and Part.coe_some"
  Part.toOption: "the converse of the coercion from Option, defined by a case split on a decidable domain"
  Part.equivOption: "a classical repackaging of Part.toOption and Part.ofOption as an Equiv; it is noncomputable and holds no new mathematics"
  Part.assert: "a technical step in the definition of Part.bind that adds a condition to a domain"
  Part.bind: "the monad bind of Part; its theory is the membership rule Part.mem_bind_iff and the three monad laws"
  Part.map: "the functor map of Part; it keeps the domain and applies the function to the value"
  Part.restrict: "a technical operation that replaces a domain by a stronger proposition and keeps the value"
  Part.unwrap: "an unsafe function for programs only; it forges a proof of the domain, so no theorem can use it"
  Option.map₂: "the binary map of Option; it is some of the value when both arguments are some and none otherwise"
families: []
requires: [V01.C02, V01.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The operations on partial values

### Overview

A textbook function $f : A \to B$ can be *partial*: it has a value only on a part of $A$, and the text says "$f(x)$ is defined" for the points of that part. Section 3 of this chapter introduced the Mathlib type `Part α` for a value that can be absent. A term $o$ of `Part α` is a proposition $o.\mathrm{Dom}$, the condition that the value exists, and a function $o.\mathrm{get}$ that gives the value from a proof of the condition. The condition is a proposition and not a Boolean, so Lean does not have to decide it. This is the difference from `Option α`, where the absence of the value is visible to computation.

This section gives the operations on partial values and their rules. It defines the undefined value, the passage between `Part α` and `Option α`, the bind and map operations that compose partial computations, and two operations that change the domain. It proves that a partial value has at most one value, that `Part α` and `Option α` are equivalent with classical logic, and that bind obeys the three laws of a monad. It also explains why the function `Part.unwrap`, which ignores the domain, cannot be part of the logic. The last part treats `Option.map₂`, which applies a function of two arguments to two optional values.

### Definitions

**Definition (Partial value and membership).** Let $\alpha$ be a type. A *partial value* $o$ of $\alpha$ is a pair of a proposition $o.\mathrm{Dom}$ and a function $o.\mathrm{get} : o.\mathrm{Dom} \to \alpha$. For $a : \alpha$, the statement $a \in o$ means $\exists h : o.\mathrm{Dom},\ o.\mathrm{get}(h) = a$, that is, $o$ is defined and its value is $a$.

**Definition (Undefined and defined values).** The *undefined value* $\bot$ is the partial value with domain $\mathrm{False}$. For $a : \alpha$, the *defined value* $\mathrm{some}(a)$ is the partial value with domain $\mathrm{True}$ and value $a$. The undefined value is the result of a computation that does not stop or of a search that does not find a point, so it is the base case of every operation below.

**Definition (From options to partial values).** For $x : \mathrm{Option}\ \alpha$, the partial value $\uparrow x$ is $\bot$ when $x = \mathrm{none}$, and $\mathrm{some}(a)$ when $x = \mathrm{some}(a)$. Its domain is the proposition that $x$ is a $\mathrm{some}$. This map is a coercion, so an option can be used where a partial value is expected.

**Definition (From partial values to options).** Let $o$ be a partial value whose domain is decidable. The option of $o$ is $\mathrm{some}(o.\mathrm{get}(h))$ when there is a proof $h$ of $o.\mathrm{Dom}$, and $\mathrm{none}$ otherwise. This map needs the decision procedure, because an option must state by computation whether the value is present.

**Definition (Classical equivalence).** With the classical decision procedure for every proposition, the two maps above are inverse to each other, and they form an equivalence $\mathrm{Part}\ \alpha \simeq \mathrm{Option}\ \alpha$. The equivalence is noncomputable. It lets a proof move a statement from partial values to options and back.

**Definition (Assertion).** Let $p$ be a proposition and $f : p \to \mathrm{Part}\ \alpha$. The *assertion* of $p$ with $f$ is the partial value with domain $\exists h : p,\ (f(h)).\mathrm{Dom}$ and with the value $(f(h)).\mathrm{get}$ at a proof of this domain. It adds the condition $p$ to the domain of a partial value that can depend on a proof of $p$.

**Definition (Bind).** Let $o : \mathrm{Part}\ \alpha$ and $g : \alpha \to \mathrm{Part}\ \beta$. The *bind* $o \mathbin{>\!\!>\!\!=} g$ is the assertion of $o.\mathrm{Dom}$ with $h \mapsto g(o.\mathrm{get}(h))$. So it is defined when $o$ is defined with a value $a$ and $g(a)$ is defined, and then its value is the value of $g(a)$. Bind is the composite of two partial computations, where the second one uses the result of the first.

**Definition (Map).** Let $f : \alpha \to \beta$ and $o : \mathrm{Part}\ \alpha$. The partial value $\mathrm{map}\ f\ o$ has the domain $o.\mathrm{Dom}$ and the value $f(o.\mathrm{get}(h))$. It applies a total function to a partial value and keeps the domain.

**Definition (Restriction).** Let $p$ be a proposition, $o : \mathrm{Part}\ \alpha$ and $H : p \to o.\mathrm{Dom}$. The *restriction* of $o$ to $p$ is the partial value with domain $p$ and value $o.\mathrm{get}(H(h))$ at $h : p$. It replaces the domain by a stronger condition and keeps the value where it is defined.

**Definition (Unwrap).** The function `Part.unwrap` takes $o : \mathrm{Part}\ \alpha$ and returns $o.\mathrm{get}$ applied to a proof of $o.\mathrm{Dom}$ that it does not have. It is marked `unsafe`, so only programs can use it, and a definition or a theorem in the logic cannot refer to it.

**Definition (Binary map of options).** Let $f : \alpha \to \beta \to \gamma$, $x : \mathrm{Option}\ \alpha$ and $y : \mathrm{Option}\ \beta$. Then $\mathrm{map}_2\ f\ x\ y$ is $\mathrm{some}(f(a, b))$ when $x = \mathrm{some}(a)$ and $y = \mathrm{some}(b)$, and $\mathrm{none}$ in the other three cases. It lifts an operation such as addition to optional values, and a missing argument gives a missing result.

### Theorems and proofs

**Proposition (At most one value).** Let $o : \mathrm{Part}\ \alpha$. If $a \in o$ and $b \in o$, then $a = b$. If two partial values $o$ and $o'$ have the same members, then $o = o'$.

*Proof.* Let $a \in o$ with the proof $h$ of the domain, and $b \in o$ with the proof $h'$. Any two proofs of a proposition are equal by proof irrelevance, so $h = h'$ and $a = o.\mathrm{get}(h) = o.\mathrm{get}(h') = b$. For the second statement, $o.\mathrm{Dom}$ holds if and only if $o$ has a member, and the same is true for $o'$. So the two domains are equivalent propositions, and they are equal by propositional extensionality. For a proof $h$ of the domain, $o.\mathrm{get}(h)$ is a member of $o$, so it is a member of $o'$, and by the first statement it equals $o'.\mathrm{get}(h)$. By function extensionality the two pairs are equal. $\square$

**Proposition (Undefined or defined).** Every $o : \mathrm{Part}\ \alpha$ is $\bot$ or $\mathrm{some}(a)$ for some $a$. Also $\mathrm{some}(a) \neq \bot$, and $\mathrm{some}(a) = \mathrm{some}(b)$ implies $a = b$.

*Proof.* By excluded middle, $o.\mathrm{Dom}$ holds or fails. If it fails, then $o$ and $\bot$ have no members, so $o = \bot$ by the proposition above. If $h$ proves it, then $o$ and $\mathrm{some}(o.\mathrm{get}(h))$ have the single member $o.\mathrm{get}(h)$, so they are equal. The domain of $\mathrm{some}(a)$ is $\mathrm{True}$ and the domain of $\bot$ is $\mathrm{False}$, and these propositions differ, so $\mathrm{some}(a) \neq \bot$. Last, $a \in \mathrm{some}(a) = \mathrm{some}(b)$ gives $a = b$, because the only member of $\mathrm{some}(b)$ is $b$. $\square$

The first statement uses excluded middle, and it does not give a procedure that finds which case holds. A partial value whose domain is "the search for a counterexample to a conjecture stops" is $\bot$ or a $\mathrm{some}$, but Lean cannot compute which.

**Theorem (Partial values and options).** For every $x : \mathrm{Option}\ \alpha$, the option of the partial value $\uparrow x$ is $x$. For every $o : \mathrm{Part}\ \alpha$ with a decidable domain, $\uparrow(\text{option of } o) = o$. So with classical logic, $\mathrm{Part}\ \alpha \simeq \mathrm{Option}\ \alpha$.

*Proof.* Let $x = \mathrm{none}$. Then $\uparrow x = \bot$, whose domain $\mathrm{False}$ fails, so its option is $\mathrm{none}$. Let $x = \mathrm{some}(a)$. Then $\uparrow x = \mathrm{some}(a)$, whose domain holds and whose value is $a$, so its option is $\mathrm{some}(a)$. For the second statement, let $o$ have a decidable domain. If $h$ proves $o.\mathrm{Dom}$, then the option of $o$ is $\mathrm{some}(o.\mathrm{get}(h))$, and its image is the partial value $\mathrm{some}(o.\mathrm{get}(h))$, which is $o$ by the proof of the proposition above. If $o.\mathrm{Dom}$ fails, the option of $o$ is $\mathrm{none}$, its image is $\bot$, and $o = \bot$ because $o$ has no members. The classical decision procedure makes every domain decidable, so the two maps are inverse to each other on all of $\mathrm{Part}\ \alpha$. $\square$

The proof also gives two facts that the library states apart: $a$ is in the option of $o$ if and only if $a \in o$, and the option of $o$ is $\mathrm{none}$ if and only if $o.\mathrm{Dom}$ fails.

**Proposition (Assertion).** Let $p$ be a proposition and $f : p \to \mathrm{Part}\ \alpha$. Then $a$ is a member of the assertion of $p$ with $f$ if and only if there is $h : p$ with $a \in f(h)$. If $h : p$, the assertion equals $f(h)$. If $p$ fails, the assertion equals $\bot$.

*Proof.* A member $a$ of the assertion comes with a proof $\langle h, h' \rangle$ of $\exists h : p,\ (f(h)).\mathrm{Dom}$ and the equation $(f(h)).\mathrm{get}(h') = a$, and this is the statement $a \in f(h)$. The converse puts the same data together. If $h : p$, then every proof of $p$ equals $h$, so the members of the assertion are the members of $f(h)$, and the two partial values are equal. If $p$ fails, the domain $\exists h : p, \ldots$ fails, so the assertion has no members and equals $\bot$. $\square$

**Theorem (Bind).** Let $o : \mathrm{Part}\ \alpha$ and $g : \alpha \to \mathrm{Part}\ \beta$. Then $b \in o \mathbin{>\!\!>\!\!=} g$ if and only if there is $a \in o$ with $b \in g(a)$. The bind satisfies the three laws of a monad:
$$\mathrm{some}(a) \mathbin{>\!\!>\!\!=} g = g(a), \qquad o \mathbin{>\!\!>\!\!=} \mathrm{some} = o, \qquad (o \mathbin{>\!\!>\!\!=} g) \mathbin{>\!\!>\!\!=} k = o \mathbin{>\!\!>\!\!=} (a \mapsto g(a) \mathbin{>\!\!>\!\!=} k).$$
Also $\bot \mathbin{>\!\!>\!\!=} g = \bot$.

*Proof.* By the proposition on the assertion, $b \in o \mathbin{>\!\!>\!\!=} g$ if and only if there is $h : o.\mathrm{Dom}$ with $b \in g(o.\mathrm{get}(h))$. Put $a = o.\mathrm{get}(h)$, so that $a \in o$. Conversely, if $a \in o$ with the proof $h$, then $a = o.\mathrm{get}(h)$, and $b \in g(a)$ is the condition above. Each law now follows from the proposition on members. For the first law, the only member of $\mathrm{some}(a)$ is $a$, so $b$ is a member of the left side if and only if $b \in g(a)$. For the second law, $b$ is a member of the left side if and only if $b = a$ for some $a \in o$, that is, $b \in o$. For the third law, both sides have the member $c$ if and only if there are $a \in o$ and $b \in g(a)$ with $c \in k(b)$. For the last statement, $\bot$ has no member, so neither has the bind. $\square$

So `Part` is a monad, and Mathlib gives it the instance `Part.instMonad`, where the unit is $\mathrm{some}$ and the notation `>>=` is the bind. A proof can then write a chain of partial computations in `do` notation.

**Proposition (Map).** Let $f : \alpha \to \beta$ and $o : \mathrm{Part}\ \alpha$. Then $b \in \mathrm{map}\ f\ o$ if and only if there is $a \in o$ with $f(a) = b$. Also $\mathrm{map}\ f\ o = o \mathbin{>\!\!>\!\!=} (a \mapsto \mathrm{some}(f(a)))$, and $\mathrm{map}\ g\ (\mathrm{map}\ f\ o) = \mathrm{map}\ (g \circ f)\ o$.

*Proof.* A member of $\mathrm{map}\ f\ o$ is $f(o.\mathrm{get}(h))$ for a proof $h$ of $o.\mathrm{Dom}$, and $o.\mathrm{get}(h)$ is a member of $o$. This gives the first statement. By the theorem on bind, the members of $o \mathbin{>\!\!>\!\!=} (a \mapsto \mathrm{some}(f(a)))$ are the $f(a)$ with $a \in o$, which are the members of $\mathrm{map}\ f\ o$, so the two are equal. The last equation holds by definition: both sides have the domain $o.\mathrm{Dom}$ and the value $g(f(o.\mathrm{get}(h)))$. $\square$

**Proposition (Restriction).** Let $p$ be a proposition, $o : \mathrm{Part}\ \alpha$ and $H : p \to o.\mathrm{Dom}$. Then $a$ is a member of the restriction of $o$ to $p$ if and only if $p$ holds and $a \in o$.

*Proof.* A member $a$ of the restriction comes with $h : p$ and the equation $o.\mathrm{get}(H(h)) = a$, which gives $p$ and $a \in o$. Conversely, from $h : p$ and $a \in o$ the proposition on members gives $o.\mathrm{get}(H(h)) = a$. $\square$

**Proposition (No total value function).** There is no function $u$ that gives, for every type $\alpha$, a map $\mathrm{Part}\ \alpha \to \alpha$.

*Proof.* Take $\alpha$ to be the empty type. The undefined value $\bot$ is a term of $\mathrm{Part}\ \alpha$ for every $\alpha$, so $u(\bot)$ is a term of the empty type, which is a contradiction. $\square$

This proposition is the reason that `Part.unwrap` is `unsafe`. If the logic accepted it, it would give a term of the empty type and so a proof of $\mathrm{False}$. A program can use it when the programmer knows that the value is defined, because the compiled code does not look at the proof.

**Proposition (Binary map of options).** Let $f : \alpha \to \beta \to \gamma$. Then $\mathrm{map}_2\ f\ x\ y = \mathrm{some}(c)$ if and only if there are $a$ and $b$ with $x = \mathrm{some}(a)$, $y = \mathrm{some}(b)$ and $f(a, b) = c$. Also $\mathrm{map}_2\ f\ x\ y = \mathrm{map}_2\ f'\ y\ x$, where $f'(b, a) = f(a, b)$.

*Proof.* There are four cases for the pair $(x, y)$. In the three cases with a $\mathrm{none}$, the binary map is $\mathrm{none}$, and the right side of the first statement fails. In the case $x = \mathrm{some}(a)$, $y = \mathrm{some}(b)$, the binary map is $\mathrm{some}(f(a, b))$, and it equals $\mathrm{some}(c)$ if and only if $f(a, b) = c$. The second statement holds in each of the four cases by the definition. $\square$

### Examples

**Example (The predecessor).** On $\mathbb{N}$, the predecessor is partial in a textbook, because $0$ has no predecessor. As a partial value, $\mathrm{pred}(n)$ is the assertion of $n \neq 0$ with $h \mapsto \mathrm{some}(n - 1)$. By the proposition on the assertion, $\mathrm{pred}(0) = \bot$ and $\mathrm{pred}(n + 1) = \mathrm{some}(n)$. Then $\mathrm{pred}(n) \mathbin{>\!\!>\!\!=} \mathrm{pred}$ is defined if and only if $n \geq 2$, by the theorem on bind.

**Example (An unbounded search).** Let $P$ be a decidable predicate on $\mathbb{N}$. The partial value $o$ with domain $\exists n, P(n)$ and value `Nat.find` at a proof of the domain is the least $n$ with $P(n)$, when there is one. Its domain is not decidable in general, so $o$ has no option by computation. With the classical equivalence, $o$ still has an option, but Lean cannot evaluate it. This is the case for which `Part` exists: the partial recursive functions of `Mathlib.Computability.Partrec` take values in `Part`, because the domain of such a function is not decidable.

**Example (Options as partial values).** The option $\mathrm{some}(3) : \mathrm{Option}\ \mathbb{N}$ gives the partial value $\mathrm{some}(3)$, and $\mathrm{none}$ gives $\bot$, by `Part.coe_some` and `Part.coe_none`. The option of the partial value $\mathrm{some}(3)$ is $\mathrm{some}(3)$, because the domain $\mathrm{True}$ is decidable.

**Example (Binary map).** With $f = (+)$ on $\mathbb{N}$, $\mathrm{map}_2\ f\ (\mathrm{some}(2))\ (\mathrm{some}(3)) = \mathrm{some}(5)$, and $\mathrm{map}_2\ f\ \mathrm{none}\ (\mathrm{some}(3)) = \mathrm{none}$. The lemma `Option.map₂_comm` turns the commutativity of $f$ into the equation $\mathrm{map}_2\ f\ x\ y = \mathrm{map}_2\ f\ y\ x$.

**Counterexample (Map keeps the domain).** The partial value $\mathrm{map}\ (a \mapsto 0)\ \bot$ is $\bot$ and not $\mathrm{some}(0)$, even though the function is constant. The map applies the function only where the value exists, so it cannot make an undefined value defined.

### The library around it

The definitions of this section are these declarations in `Mathlib.Data.Part` and `Mathlib.Data.Option.NAry`.

- `Part.none`: the undefined value $\bot$, with `Part.notMem_none`, `Part.some_ne_none` and `Part.ne_none_iff`; it is the bottom element of the order on `Part α`.
- `Part.ofOption`: the coercion from `Option α`, with `Part.coe_none`, `Part.coe_some`, `Part.mem_ofOption` and `Part.ofOption_dom`.
- `Part.toOption`: the option of a partial value with a decidable domain, with `Part.mem_toOption`, `Part.toOption_isSome`, `Part.toOption_eq_none_iff`, `Part.to_ofOption` and `Part.of_toOption`.
- `Part.equivOption`: the classical equivalence `Part α ≃ Option α`, built from the two maps above.
- `Part.assert`: the assertion, with `Part.mem_assert_iff`, `Part.assert_pos`, `Part.assert_neg` and `Part.assert_defined`.
- `Part.bind`: the bind, with `Part.mem_bind_iff`, `Part.bind_dom`, `Part.bind_some`, `Part.bind_none`, `Part.bind_some_right` and `Part.bind_assoc`; `Part.bind_eq_bind` relates it to the notation `>>=`.
- `Part.map`: the map, with `Part.mem_map_iff`, `Part.map_none`, `Part.map_some`, `Part.map_map`, `Part.map_id'` and `Part.bind_some_eq_map`; `Part.map_eq_map` relates it to the notation `<$>`.
- `Part.restrict`: the restriction to a stronger domain, with `Part.mem_restrict`.
- `Part.unwrap`: the `unsafe` value of a partial value that ignores the domain; only programs can use it.
- `Option.map₂`: the binary map of options, with `Option.map₂_some_some`, `Option.map₂_none_left`, `Option.map₂_none_right`, `Option.mem_map₂_iff`, `Option.map₂_eq_some_iff`, `Option.map₂_swap`, `Option.map₂_comm` and `Option.map₂_assoc`.

The basic rules on members are `Part.mem_unique`, `Part.ext`, `Part.get_mem`, `Part.get_eq_of_mem`, `Part.mem_some_iff` and `Part.some_injective`. The value with a default is `Part.getOrElse`, which needs a decidable domain. The partial functions `α →. β` of `Mathlib.Data.PFun` are functions into `Part β`, so the operations of this section give their composition and their domain, and `PFun.fix` gives the partial value of a loop.

### Exercises

1. (A) Compute $\mathrm{map}\ (n \mapsto 2n)\ (\mathrm{some}(4))$ and $\mathrm{some}(4) \mathbin{>\!\!>\!\!=} \mathrm{pred}$, with $\mathrm{pred}$ as in the examples.
2. (A) Prove that $\mathrm{map}_2\ f\ x\ \mathrm{none} = \mathrm{none}$ for every $x$.
3. (A) Prove that the restriction of $o$ to $o.\mathrm{Dom}$, with $H$ the identity, equals $o$.
4. (B) Prove that $o \mathbin{>\!\!>\!\!=} g$ is defined if and only if there is $a \in o$ such that $g(a)$ is defined.
5. (B) Prove that $\mathrm{map}\ f\ (o \mathbin{>\!\!>\!\!=} g) = o \mathbin{>\!\!>\!\!=} (a \mapsto \mathrm{map}\ f\ (g(a)))$.
6. (B) For $o, o' : \mathrm{Part}\ \alpha$, write $o \leq o'$ when every member of $o$ is a member of $o'$. Prove that this is a partial order with least element $\bot$, and that $\mathrm{some}(a) \leq o$ if and only if $o = \mathrm{some}(a)$.
7. (B) Let $o$ have a decidable domain and let $d : \alpha$. Define the value of $o$ with the default $d$, and prove that it is the value of $o$ when $o$ is defined.
8. (C) Prove that $\mathrm{Part}\ \alpha$ with the order of exercise 6 has the property: if $x \leq z$ and $y \leq z$, then $x \leq y$ or $y \leq x$. Explain why the proof uses excluded middle.

### Notes and history

A partial value is the lift of a type in domain theory: $\mathrm{Part}\ \alpha$ with the order of exercise 6 is the flat domain over $\alpha$, with $\bot$ below the other elements and no order among the defined values. The monad structure is the partiality monad of programming language theory, where bind runs the second computation only when the first one gives a value. The choice of a proposition, and not a Boolean, as the domain makes partial values fit for computability theory, where the domain of a function is in general not decidable. The cost is that the passage to options needs a decision procedure, as the theorem on partial values and options shows.

### Reference

<?reference?>

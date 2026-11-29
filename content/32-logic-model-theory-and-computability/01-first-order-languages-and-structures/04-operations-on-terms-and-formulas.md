---
title: Operations on terms and formulas
kind: theory
modules:
  - Mathlib.ModelTheory.Syntax
  - Mathlib.ModelTheory.LanguageMap
  - Mathlib.ModelTheory.Encoding
explains:
  E3: []
  E2: [FirstOrder.Language.Formula.relabel, FirstOrder.Language.BoundedFormula.castLE, FirstOrder.Language.BoundedFormula.liftAt, FirstOrder.Language.BoundedFormula.mapTermRel, FirstOrder.Language.Term.substFunc, FirstOrder.Language.LEquiv, FirstOrder.Language.Term.constantsVarsEquiv, FirstOrder.Language.BoundedFormula.constantsVarsEquiv, FirstOrder.Language.Term.encoding, FirstOrder.Language.BoundedFormula.encoding]
  E1: auto
lower:
  FirstOrder.Language.Formula.relabel: "the case of FirstOrder.Language.BoundedFormula.relabel at level zero"
  FirstOrder.Language.BoundedFormula.castLE: "a change of level used to state and prove facts about FirstOrder.Language.BoundedFormula"
  FirstOrder.Language.BoundedFormula.liftAt: "a shift of bound variables, used by FirstOrder.Language.BoundedFormula.toPrenex"
  FirstOrder.Language.BoundedFormula.mapTermRel: "the general recursion behind FirstOrder.Language.BoundedFormula.relabel and FirstOrder.Language.LHom.onBoundedFormula"
  FirstOrder.Language.Term.substFunc: "a change of function symbols, a relative of FirstOrder.Language.Term.subst"
  FirstOrder.Language.LEquiv: "a pair of inverse FirstOrder.Language.LHom maps, used to transport syntax"
  FirstOrder.Language.Term.constantsVarsEquiv: "a technical bijection between constants of FirstOrder.Language.withConstants and variables"
  FirstOrder.Language.BoundedFormula.constantsVarsEquiv: "the form of FirstOrder.Language.Term.constantsVarsEquiv for bounded formulas"
  FirstOrder.Language.Term.encoding: "FirstOrder.Language.Term.listEncode packaged as a Computability.Encoding"
  FirstOrder.Language.BoundedFormula.encoding: "FirstOrder.Language.BoundedFormula.listEncode packaged as a Computability.Encoding"
families: []
requires: [V01.C01, V01.C04, V03.C02, V03.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Operations on terms and formulas

### Overview

Section 1 built terms and bounded formulas as inductive types, and it defined relabeling and substitution. Proofs in model theory change formulas in more ways. A proof can rename the free variables, add bound variables, replace each function symbol by a term of another language, or turn a constant into a variable. This section collects these operations, and for each one it states how the truth of the new formula relates to the truth of the old formula. These statements are the tools that let a proof move between formulas without a new induction each time.

Most operations come from one recursion, `BoundedFormula.mapTermRel`. It changes each term and each relation symbol of a formula and keeps the logical form. Relabeling, the action of a language map and the exchange of constants and variables are cases of it. The section also defines equivalences of languages, and it ends with the encodings of terms and formulas as lists, in the form that the theory of computability uses. Chapter 7 uses encodings of the same kind for the inputs of Turing machines.

### Definitions

Fix a language $L$. For a function $g : \alpha \to M$ and a tuple $x : \mathrm{Fin}\, n \to M$, the function $g \oplus x$ on $\alpha \oplus \mathrm{Fin}\, n$ is $g$ on the left part and $x$ on the right part, as in Section 2.

**Definition (Relabeling of a formula).** For $g : \alpha \to \beta$ and a formula $\varphi$ over $\alpha$, the formula $\varphi[g]$ over $\beta$ replaces each free variable $a$ by $g(a)$. It is the relabeling of bounded formulas of Section 1 at level $0$, along the map $a \mapsto \mathrm{inl}(g(a))$.

The relabeling renames variables, and it can identify two variables when $g$ is not injective. Mathlib writes `Formula.relabel g φ`.

**Definition (Change of level).** Let $\varphi$ be a bounded formula at level $m$. For $m \le n$, the formula $\varphi^{\uparrow n}$ at level $n$ is $\varphi$ with the same bound variables `&i` for $i < m$; the new bound variables do not occur. For $n'$ and $k$, the formula $\mathrm{lift}^{n'}_k(\varphi)$ at level $m + n'$ replaces each bound variable `&i` with $i \ge k$ by `&(i + n')`, and keeps the variables `&i` with $i < k$.

The first operation lets two formulas at different levels be combined, as in $\varphi \Rightarrow \psi$. The second makes room for $n'$ new bound variables at the positions $k$ to $k + n' - 1$. Mathlib writes `castLE h φ` and `liftAt n' k φ`.

**Definition (Map on terms and relations).** Let $g : \mathbb{N} \to \mathbb{N}$. Suppose that for each $n$ there are a map $t \mapsto t'$ from `L.Term (α ⊕ Fin n)` to `L'.Term (β ⊕ Fin (g n))`, a map $R \mapsto R'$ from the relation symbols of $L$ to those of $L'$ with the same arity, and a map $h_n$ from level $g(n + 1)$ to level $g(n) + 1$ of $L'$. The map on terms and relations sends $\bot$ to $\bot$, `equal t₁ t₂` to `equal t₁' t₂'`, `rel R ts` to `rel R' (fun i ↦ (ts i)')`, $\varphi \Rightarrow \psi$ to the implication of the images, and $\forall' \varphi$ to $\forall' h_n(\varphi')$.

The map $h_n$ is a correction of the level at each quantifier. In most uses $g$ is the identity or $n \mapsto k + n$, and $h_n$ is the identity or a cast. Mathlib writes `BoundedFormula.mapTermRel ft fr h`.

**Definition (Substitution of function symbols).** Let $L$ and $L'$ be two languages. Suppose that each $n$-ary function symbol $f$ of $L$ has a term $\tau_f$ of $L'$ over $\mathrm{Fin}\, n$. For a term $t$ of $L$, the term $t^\tau$ of $L'$ is defined by recursion: a variable stays a variable, and `func f ts` becomes $\tau_f$ with the term $(ts\ i)^\tau$ substituted for the variable $i$.

This operation defines a function symbol by a term of another language, as in the definition of subtraction by $x - y := x + (-y)$. Mathlib writes `Term.substFunc`.

**Definition (Equivalence of languages).** An equivalence of languages $L \simeq L'$ is a pair of language maps $\phi : L \to L'$ and $\psi : L' \to L$ with $\psi \circ \phi = \mathrm{id}$ and $\phi \circ \psi = \mathrm{id}$.

An equivalence of languages is a renaming of the symbols. Its action on terms, formulas and sentences is a bijection, by the proposition below. Mathlib writes `L ≃ᴸ L'`, with `LEquiv.toLHom` and `LEquiv.invLHom` for the two maps.

**Definition (Constants as variables).** Let $\gamma$ be a type. The bijection $\kappa$ from `L[[γ]].Term α` to `L.Term (γ ⊕ α)` replaces each constant symbol $c_x$ of $x \in \gamma$ by the variable $\mathrm{inl}(x)$, and each variable $a$ by the variable $\mathrm{inr}(a)$. It keeps the symbols of $L$. On bounded formulas, $\kappa$ is the map on terms and relations with this map on terms.

The constants of $L[[\gamma]]$ name elements of a structure, and free variables name elements through an assignment. The bijection $\kappa$ says that the two methods are the same. Mathlib writes `Term.constantsVarsEquiv` and `BoundedFormula.constantsVarsEquiv`.

**Definition (Encoding).** An encoding of a type $X$ in an alphabet $\Gamma$ is a pair of maps $\mathrm{enc} : X \to \mathrm{List}\ \Gamma$ and $\mathrm{dec} : \mathrm{List}\ \Gamma \to \mathrm{Option}\ X$ with $\mathrm{dec}(\mathrm{enc}(x)) = \mathrm{some}\ x$ for each $x$. The encoding of terms uses the alphabet $\alpha \oplus \Sigma_l F_l$ and the Polish code of Section 1. The encoding of bounded formulas uses the alphabet $(\Sigma_k\, \text{L.Term}(\alpha \oplus \mathrm{Fin}\, k)) \oplus ((\Sigma_n R_n) \oplus \mathbb{N})$, with whole terms as letters.

An encoding is injective, because $\mathrm{dec}$ recovers $x$ from $\mathrm{enc}(x)$. So it bounds the cardinality of $X$ by that of the lists over $\Gamma$. Mathlib writes `Term.encoding` and `BoundedFormula.encoding`, both of type `Computability.Encoding`.

### Theorems and proofs

**Proposition (Relabeling and truth).** Let $g : \alpha \to \beta$, let $\varphi$ be a formula over $\alpha$ and let $v : \beta \to M$. Then $\varphi[g]$ is true at $v$ if and only if $\varphi$ is true at $v \circ g$.

*Proof.* For a term $t$ over $\alpha$, the value of the relabeled term at $v$ is the value of $t$ at $v \circ g$, by induction on $t$: a variable $a$ has the value $v(g(a))$ on both sides, and the step for `func f ts` applies $f^M$ to equal arguments. The formula case is an induction on $\varphi$ over all levels. The atomic cases follow from the term case, and the cases of $\bot$ and implication are direct. For $\forall' \psi$, the bound variables are not relabeled, so the induction hypothesis applies at each tuple. $\square$

**Proposition (Change of level and truth).** Let $\varphi$ be at level $m$ and let $x : \mathrm{Fin}(m + n') \to M$. If $k \le m$, then $\mathrm{lift}^{n'}_k(\varphi)$ is true at $v, x$ if and only if $\varphi$ is true at $v$ and the tuple $y$ with $y_i = x_i$ for $i < k$ and $y_i = x_{i + n'}$ for $k \le i < m$.

*Proof idea.* The same induction as for relabeling. The term case says that the value of the lifted term at $v \oplus x$ is the value of the term at $v \oplus y$. At a quantifier, the new bound variable gets the index $m$, which is at least $k$, so it moves to $m + n'$, the last position of the larger tuple. Mathlib proves this as `BoundedFormula.realize_liftAt`. $\square$

**Proposition (Maps on terms and relations preserve truth).** Let $M$ be a structure for $L$ and $L'$. Consider a map on terms and relations with $g = \mathrm{id}$ and each $h_n = \mathrm{id}$. Suppose that $t'$ has the value of $t$, at $v' \oplus x$ and $v \oplus x$ respectively, for each $t$ and $x$, and that $R'^M = R^M$ for each relation symbol. Then $\varphi'$ is true at $v', x$ if and only if $\varphi$ is true at $v, x$.

*Proof.* Induction on $\varphi$, for all tuples $x$ at once. For $\bot$ both sides are false. For an equation or a relation, the values of the terms agree by hypothesis, and so do the relations. Implication follows from the two induction hypotheses. For $\forall' \varphi$, the image is $\forall' \varphi'$, and the hypothesis on terms holds at each level, so the induction hypothesis applies at each tuple $x \frown a$. $\square$

**Proposition (Substitution of function symbols).** Let $M$ be a structure for $L$ and $L'$, and suppose that $\tau_f$ has the value $f^M(y)$ at each tuple $y$, for each function symbol $f$ of $L$. Then $t^\tau$ and $t$ have the same value at each assignment $v$. Also, if $\tau_f$ is the term $f(x_0, \ldots, x_{n-1})$ for each $f$, then $t^\tau = t$.

*Proof.* Induction on $t$. A variable has the same value on both sides. For `func f ts`, the value of $t^\tau$ is the value of $\tau_f$ at the tuple of values of $(ts\ i)^\tau$, by the lemma on substitution of terms (`Term.realize_subst`). By the induction hypothesis these values are those of $ts\ i$, and by the hypothesis on $\tau_f$ the result is $f^M$ of these values. For the second claim, the substitution of the terms $(ts\ i)^\tau = ts\ i$ into $f(x_0, \ldots, x_{n-1})$ gives `func f ts`. $\square$

**Proposition (Constants as variables).** Let $M$ be an $L[[\gamma]]$-structure whose $L$-part is an expansion along $L \to L[[\gamma]]$, and let $c : \gamma \to M$ send $x$ to $c_x^M$. For each bounded formula $\varphi$ of $L[[\gamma]]$ over $\alpha$, the formula $\kappa(\varphi)$ is true at $c \oplus v, x$ if and only if $\varphi$ is true at $v, x$.

*Proof.* For terms, induction on $t$. A variable $a$ becomes $\mathrm{inr}(a)$, with the value $v(a)$ on both sides. A constant $c_x$ becomes $\mathrm{inl}(x)$, with the value $c_x^M$ on both sides. A symbol of $L$ has the same interpretation in both languages, since $M$ is an expansion. The formula case is the proposition on maps on terms and relations, since $\kappa$ keeps each relation symbol of $L$ and the structure interprets it in the same way. $\square$

**Proposition (Equivalent languages).** Let $(\phi, \psi)$ be an equivalence of languages $L \simeq L'$. Then $\phi$ induces a bijection from the bounded formulas of $L$ over $\alpha$ at level $n$ to those of $L'$, with inverse induced by $\psi$.

*Proof.* The action of a language map on formulas respects composition and identities: the action of $\psi \circ \phi$ is the action of $\psi$ after the action of $\phi$, and the identity map acts as the identity. Both facts follow by induction on formulas. So the action of $\psi$ after $\phi$ is the action of $\mathrm{id}$, which is the identity, and the same holds in the other order. $\square$

**Theorem (Decoding of formulas).** For each list $\ell$ of bounded formulas, with arbitrary levels, the decoder of formulas applied to the concatenation of the codes of the elements of $\ell$ gives $\ell$. In particular $\mathrm{dec}(\mathrm{enc}(\varphi)) = \mathrm{some}\ \varphi$, and the code of formulas is injective.

*Proof idea.* The code of $\bot$ at level $n$ is the marker $n + 2$. The code of an equation is the two terms. The code of `rel R ts` is the letter $R$, the marker $n$ and the $l$ terms. The code of $\varphi \Rightarrow \psi$ is the marker $0$ followed by the two codes, and the code of $\forall' \varphi$ is the marker $1$ followed by the code of $\varphi$. The proof is an induction on the length of $\ell$ and on the structure of its first formula. In each case the first letter decides the constructor, the decoder reads the arguments from the front, and the induction hypothesis decodes the rest. Mathlib proves this as `BoundedFormula.listDecode_encode_list`. $\square$

### Examples

**Example (Relabeling identifies variables).** In the language of orders, let $\varphi(x, y)$ be $x \le y \Rightarrow y \le x$, over $\alpha = \{x, y\}$. Let $g$ send both $x$ and $y$ to $z$. Then $\varphi[g]$ is $z \le z \Rightarrow z \le z$, which is true at each assignment. The proposition agrees: $\varphi$ at $v \circ g$ gives both variables the value $v(z)$, and the formula $a \le a \Rightarrow a \le a$ is true. Relabeling along a function that is not injective can turn a formula that is not always true into one that is.

**Example (Lifting a formula).** Let $\varphi$ be `&0 ≤ &1` at level $2$. Then $\mathrm{lift}^1_1(\varphi)$ is `&0 ≤ &2` at level $3$: the index $0$ is less than $1$ and stays, and the index $1$ moves to $2$. For a tuple $x = (x_0, x_1, x_2)$, the proposition gives $y = (x_0, x_2)$, and $\mathrm{lift}^1_1(\varphi)$ holds at $x$ if and only if $x_0 \le x_2$. The bound variable `&1` of the new formula is free for a new quantifier.

**Example (Subtraction as a defined symbol).** Let $L$ have one binary function symbol $s$, and let $L'$ be the language of rings. Put $\tau_s = x_0 + (-x_1)$, a term of $L'$ over $\mathrm{Fin}\, 2$. The term $s(x, s(y, z))$ becomes $x + (-(y + (-z)))$. In $\mathbb{Z}$ with $s^{\mathbb{Z}}(a, b) = a - b$, the hypothesis of the proposition holds, and both terms have the value $x - (y - z)$ at each assignment. At $x = 5$, $y = 3$ and $z = 1$, both values are $3$.

**Example (A constant becomes a variable).** In the language of orders with constants for $\mathbb{Q}$, the sentence $c_{1/2} \le c_1$ is true in $\mathbb{Q}$. The bijection $\kappa$ sends it to the formula $\mathrm{inl}(1/2) \le \mathrm{inl}(1)$ of the language of orders over $\mathbb{Q} \oplus \varnothing$. At the assignment $c$, which sends the variable $\mathrm{inl}(q)$ to $q$, this formula states $1/2 \le 1$, which is true, as the proposition predicts.

**Example (The code of a formula).** Over $\alpha = \{x, y\}$, let $\varphi$ be the formula $x = y \Rightarrow \bot$ at level $0$. Its code is the list $[0, x, y, 2]$ of four letters, where $0$ and $2$ are markers and $x$ and $y$ are letters for the terms `var x` and `var y`. The decoder reads the marker $0$, so the formula is an implication. It decodes the rest: the two term letters give the equation $x = y$, and the marker $2 = 0 + 2$ gives $\bot$ at level $0$. It combines the first two formulas into $x = y \Rightarrow \bot$.

### The library around it

- `FirstOrder.Language.Formula.relabel`: relabeling at level $0$, with `Formula.realize_relabel` for the first proposition.
- `FirstOrder.Language.BoundedFormula.castLE`: the change of level along `m ≤ n`, with `castLE_rfl`, `castLE_castLE` and `realize_castLE_of_eq`.
- `FirstOrder.Language.BoundedFormula.liftAt`: the shift of bound variables, with `Term.liftAt` for terms and `realize_liftAt` and `realize_liftAt_one` for the second proposition.
- `FirstOrder.Language.BoundedFormula.mapTermRel`: the general map, with `mapTermRelEquiv` for bijections, `mapTermRel_id_id_id` for the identity and `realize_mapTermRel_id` for the third proposition.
- `FirstOrder.Language.Term.substFunc`: the substitution of function symbols, with `Term.realize_substFunc` and `Term.substFunc_term` for the fourth proposition.
- `FirstOrder.Language.LEquiv`: equivalences of languages, with `LEquiv.refl`, `LEquiv.symm`, `LEquiv.trans` and the actions `LEquiv.onTerm`, `LEquiv.onBoundedFormula`, `LEquiv.onFormula` and `LEquiv.onSentence`.
- `FirstOrder.Language.Term.constantsVarsEquiv`: the bijection on terms, built from `Term.constantsToVars` and `Term.varsToConstants`, with `Term.realize_constantsToVars` and `Term.realize_varsToConstants`.
- `FirstOrder.Language.BoundedFormula.constantsVarsEquiv`: the bijection on bounded formulas, with `realize_constantsVarsEquiv` for the fifth proposition.
- `FirstOrder.Language.Term.encoding`: the encoding of terms by `Term.listEncode`, whose correctness is `Term.listDecode_encode_list` from Section 1.
- `FirstOrder.Language.BoundedFormula.encoding`: the encoding of the sigma type of bounded formulas by `BoundedFormula.listEncode`, with the theorem as `listDecode_encode_list` and injectivity as `listEncode_sigma_injective`.

The bounds on the number of terms and formulas in Section 1 use `Computability.Encoding.card_le_card_list`. The lemma `LHom.comp_onBoundedFormula` and the lemma `LHom.id_onBoundedFormula` are the two facts in the proof on equivalent languages.

Common errors of a learner: The first error is to use `castLE` to add a bound variable at the front; it adds new positions only at the end, and `liftAt` is the tool for a shift. The second error is to forget the expansion hypothesis for constants; `realize_constantsVarsEquiv` needs the instance `(L.lhomWithConstants γ).IsExpansionOn M`. The third error is to expect `Formula.relabel` to change bound variables; it acts only on free variables.

### Exercises

1. (A) In the language of orders, compute $\varphi[g]$ for $\varphi(x, y, z) = (x \le y \Rightarrow (y \le z \Rightarrow x \le z))$ and $g$ with $g(x) = g(z) = a$ and $g(y) = b$. Decide whether the result is true in $(\mathbb{Z}, \le)$ at each assignment.
2. (A) Show that $\mathrm{lift}^0_k(\varphi) = \varphi$ for each $k$, and that $\varphi^{\uparrow m} = \varphi$ at level $m$. Hint: compare `castLE_rfl`.
3. (B) Show that $\mathrm{lift}^{n'}_k(\varphi)$ with $k = m$ is true at $x$ if and only if $\varphi$ is true at the first $m$ entries of $x$. Show that the same holds for $\varphi^{\uparrow (m + n')}$.
4. (B) Let $L$ have a unary function symbol $d$, and let $\tau_d = x_0 + x_0$ in the language of rings. Compute $t^\tau$ for $t = d(d(x))$, and its value in $\mathbb{Z}$ at $x = 3$. Hint: the result has the value $4x$.
5. (B) Let $(\phi, \psi)$ be an equivalence of languages. Show that $\phi$ and $\psi$ are injective on symbols, and that $L$ and $L'$ have the same cardinality. Hint: use $\psi \circ \phi = \mathrm{id}$.
6. (B) Write the code of the formula $\forall' (\texttt{\&0} = x)$ at level $0$ over $\alpha = \{x\}$, and decode it step by step. Hint: the body is at level $1$, and the term letters carry the level $1$.
7. (C) Use the bijection $\kappa$ to show that a sentence of $L[[\gamma]]$ is true in $M$ if and only if the formula $\kappa(\varphi)$ of $L$ is true at the assignment $c$. Conclude that the number of sentences of $L[[\gamma]]$ is at most $\max(\aleph_0, \#\gamma + \#L)$.

### Notes and history

The operations of this section are standard in proof theory and in the formalization of logic, where a formula is a data structure. Relabeling and lifting are the operations of de Bruijn levels, and they replace the informal rule that bound variables can be renamed. The exchange of constants and variables is the method of new constants in the proof of the completeness theorem and in the elementary diagram of Chapter 2.

The Mathlib files are by these authors, read from their headers: `Syntax` (under `Mathlib.ModelTheory`) and `LanguageMap` by Aaron Anderson, Jesse Michael Han and Floris van Doorn; `Encoding` by Aaron Anderson.

### Reference

<?reference?>

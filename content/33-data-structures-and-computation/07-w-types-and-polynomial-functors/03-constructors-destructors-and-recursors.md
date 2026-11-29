---
title: Constructors, destructors and recursors of fixed points
kind: theory
modules:
  - Mathlib.Data.PFunctor.Multivariate.M
  - Mathlib.Data.QPF.Multivariate.Constructions.Cofix
  - Mathlib.Data.QPF.Multivariate.Constructions.Fix
explains:
  E3: []
  E2: [MvQPF.Fix.mk, MvQPF.Fix.dest, MvQPF.Fix.rec, MvQPF.Fix.drec, MvQPF.Fix.ind, MvQPF.Cofix.mk, MvQPF.Cofix.dest, MvQPF.Cofix.corec, MvPFunctor.M.mk, MvPFunctor.M.dest, MvPFunctor.M.corec, MvPFunctor.M.bisim]
  E1: auto
lower:
  MvQPF.Fix.mk: "the constructor of MvQPF.Fix, the structure map that MvQPF.Fix.rec_eq of Section 2 is about"
  MvQPF.Fix.dest: "the destructor of MvQPF.Fix, defined by MvQPF.Fix.rec and inverse to MvQPF.Fix.mk by MvQPF.Fix.dest_mk and MvQPF.Fix.mk_dest"
  MvQPF.Fix.rec: "the recursor of MvQPF.Fix: its content is the equation MvQPF.Fix.rec_eq, which Section 2 treats in full"
  MvQPF.Fix.drec: "the dependent form of MvQPF.Fix.rec, built from MvQPF.Fix.rec and MvQPF.Fix.ind_rec"
  MvQPF.Fix.ind: "the induction principle of MvQPF.Fix, one step from the induction on W trees MvPFunctor.wInd through MvQPF.Fix.ind_aux"
  MvQPF.Cofix.mk: "the constructor of MvQPF.Cofix, defined by MvQPF.Cofix.corec and inverse to MvQPF.Cofix.dest"
  MvQPF.Cofix.dest: "the destructor of MvQPF.Cofix, the coalgebra map that MvQPF.Cofix.bisim of Section 2 is about"
  MvQPF.Cofix.corec: "the corecursor of MvQPF.Cofix: its content is the equation MvQPF.Cofix.dest_corec"
  MvPFunctor.M.mk: "the constructor of MvPFunctor.M, defined by MvPFunctor.M.corec"
  MvPFunctor.M.dest: "the destructor of MvPFunctor.M, the map that MvPFunctor.M.dest_corec of Section 2 is about"
  MvPFunctor.M.corec: "the corecursor of MvPFunctor.M: its content is MvPFunctor.M.dest_corec, which Section 2 treats in full"
  MvPFunctor.M.bisim: "the form of PFunctor.M.bisim of Section 1 for several variables: the shapes agree by PFunctor.M.bisim and the data agree path by path"
families: []
requires: [V01.C03, V24.C02, V33.C05, V33.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Constructors, destructors and recursors of fixed points

### Overview

Section 2 builds the least fixed point $\mathrm{Fix}\ F\ \alpha$ as a quotient of W trees and the greatest fixed point $\mathrm{Cofix}\ F\ \alpha$ as a quotient of M trees. A user of these types does not work with trees or quotients. The user works with a small interface. For $\mathrm{Fix}$, the interface is a constructor, a destructor, a recursor, a dependent recursor and an induction principle. For $\mathrm{Cofix}$, it is a constructor, a destructor, a corecursor and bisimulation. The M type of a polynomial functor has the same interface as $\mathrm{Cofix}$, and the construction of $\mathrm{Cofix}$ uses it.

This section states each part of the interface and proves the equations that link the parts. The two main facts are in Section 2: the recursion equation of $\mathrm{Fix.rec}$ and bisimulation for $\mathrm{Cofix}$. Here they become the tools of daily work. The constructor and the destructor are inverse. Two functions on $\mathrm{Fix}$ are equal when they agree on each constructor. Two values of $\mathrm{Cofix}$ are equal when they have the same destructs.

The section uses the notation of Section 2. $F$ is a QPF of arity $n + 1$ with polynomial functor $P$, and $\alpha$ is a type vector of length $n$. For a function $h : X \to Y$, write $\bar h$ for the arrow $\mathrm{appendFun}\ \mathrm{id}\ h : (\alpha ::: X) \Rightarrow (\alpha ::: Y)$. It is the identity on the parameters and $h$ on the recursive slot. So $\bar h \mathbin{<\$\$>} x$ applies $h$ to each child of $x$ and keeps the data.

### Definitions

**Definition (Constructor of Fix).** The constructor $\mathrm{Fix.mk} : F(\alpha ::: \mathrm{Fix}\ F\ \alpha) \to \mathrm{Fix}\ F\ \alpha$ takes $x$, writes $\mathrm{repr}\ x = \langle a, f \rangle$, replaces each child class by a fixed W tree in it, and returns the class of the W tree with root $a$ and these children.

The constructor builds a value from one layer of $F$ whose children are values already built. It is the structure map of $\mathrm{Fix}\ F\ \alpha$ as an algebra of $F$.

**Definition (Recursor of Fix).** Let $\beta$ be a type and $g : F(\alpha ::: \beta) \to \beta$. The recursor $\mathrm{Fix.rec}\ g : \mathrm{Fix}\ F\ \alpha \to \beta$ is the map on classes that $\mathrm{recF}\ g$ induces, where $\mathrm{recF}\ g$ sends a W tree with shape $a$, data $f'$ and children $f$ to $g(\mathrm{abs}\langle a, \mathrm{splitFun}\ f'\ (\mathrm{recF}\ g \circ f) \rangle)$.

The recursor is the fold of $\mathrm{Fix}$: it replaces each layer by $g$, from the leaves up. Theorem (Recursion on Fix) of Section 2 gives its equation $\mathrm{Fix.rec}\ g\ (\mathrm{Fix.mk}\ x) = g(\overline{\mathrm{Fix.rec}\ g} \mathbin{<\$\$>} x)$.

**Definition (Destructor of Fix).** The destructor is $\mathrm{Fix.dest} = \mathrm{Fix.rec}(x \mapsto \overline{\mathrm{Fix.mk}} \mathbin{<\$\$>} x) : \mathrm{Fix}\ F\ \alpha \to F(\alpha ::: \mathrm{Fix}\ F\ \alpha)$.

The destructor exposes the top layer of a value. It is the tool for a definition by cases on the top layer.

**Definition (Dependent recursor of Fix).** Let $\beta$ be a family of types over $\mathrm{Fix}\ F\ \alpha$, and let $\pi_1 : \Sigma_x \beta\,x \to \mathrm{Fix}\ F\ \alpha$ be the first projection. Let $g$ give, for each $y : F(\alpha ::: \Sigma_x \beta\,x)$, an element $g\,y$ of $\beta(\mathrm{Fix.mk}(\bar\pi_1 \mathbin{<\$\$>} y))$. Let $g'\,y = \langle \mathrm{Fix.mk}(\bar\pi_1 \mathbin{<\$\$>} y), g\,y \rangle$. The dependent recursor $\mathrm{Fix.drec}\ g$ sends $x$ to the second component of $\mathrm{Fix.rec}\ g'\ x$, read in $\beta\,x$ by the proposition on the dependent recursor below.

The dependent recursor defines a function whose type of values depends on the argument. Each layer receives the children together with the values already computed on them.

**Definition (Interface of Cofix).** Let $g : \beta \to F(\alpha ::: \beta)$. The corecursor $\mathrm{Cofix.corec}\ g : \beta \to \mathrm{Cofix}\ F\ \alpha$ sends $b$ to the class of the M tree that unfolds $\mathrm{repr} \circ g$ from $b$. The destructor $\mathrm{Cofix.dest}$ sends the class of an M tree $t$ to $\overline{[\cdot]} \mathbin{<\$\$>} \mathrm{abs}(\mathrm{M.dest}\ t)$, where $[\cdot]$ is the quotient map. The constructor is $\mathrm{Cofix.mk} = \mathrm{Cofix.corec}(x \mapsto \overline{\mathrm{Cofix.dest}} \mathbin{<\$\$>} x)$.

The corecursor defines a possibly infinite value by a rule that produces one layer from a state. The destructor is well defined because two congruent M trees have the same abs image of their destructs, up to the quotient. The constructor is defined by corecursion, dual to the destructor of $\mathrm{Fix}$, which is defined by recursion.

**Definition (Interface of M types).** Let $P$ be a polynomial functor of arity $n + 1$. The destructor $\mathrm{M.dest} : P.M\,\alpha \to P(\alpha ::: P.M\,\alpha)$ reads the root shape $a$ of a tree, the data at the root positions, and for each position $j$ of the last index the subtree at $j$ with the data on its paths. For $g : \beta \to P(\alpha ::: \beta)$, the corecursor $\mathrm{M.corec}\ g : \beta \to P.M\,\alpha$ builds the shape by univariate corecursion and the data by recursion on paths. The constructor is $\mathrm{M.mk} = \mathrm{M.corec}(x \mapsto \overline{\mathrm{M.dest}} \mathbin{<\$\$>} x)$.

These maps are the interface of the M type, the final coalgebra of $P$. $\mathrm{Cofix}$ is built on them.

### Theorems and proofs

**Lemma (Equal on constructors).** Let $h_1, h_2 : \mathrm{Fix}\ F\ \alpha \to \beta$. Suppose that, for each $x : F(\alpha ::: \mathrm{Fix}\ F\ \alpha)$, the equation $\bar h_1 \mathbin{<\$\$>} x = \bar h_2 \mathbin{<\$\$>} x$ implies $h_1(\mathrm{Fix.mk}\ x) = h_2(\mathrm{Fix.mk}\ x)$. Then $h_1 = h_2$.

*Proof.* Each value is the class $[w]$ of a W tree $w$, so it is enough to prove $h_1[w] = h_2[w]$ by induction on $w$. Let $w$ have shape $a$, data $f'$ and children $f_j$, with $h_1[f_j] = h_2[f_j]$ for each $j$. Let $x = \mathrm{abs}\langle a, \mathrm{appendContents}\ f'\ (j \mapsto [f_j]) \rangle$. The constructor takes $\mathrm{repr}\ x$, which has the same abs image as this element, and replaces each child $[f_j]$ by a W tree in the class, which is equivalent to $f_j$. W trees with equal abs images and equivalent children are equivalent, so $\mathrm{Fix.mk}\ x = [w]$. By naturality of abs, $\bar h_k \mathbin{<\$\$>} x$ is abs of the same element with children $h_k[f_j]$. The induction hypothesis makes these two equal, so the assumption gives $h_1[w] = h_1(\mathrm{Fix.mk}\ x) = h_2(\mathrm{Fix.mk}\ x) = h_2[w]$. $\square$

**Proposition (Induction on Fix).** Let $p$ be a predicate on $\mathrm{Fix}\ F\ \alpha$. Suppose that $p(\mathrm{Fix.mk}\ x)$ holds for each $x$ with $\mathrm{LiftP}(\mathrm{PredLast}\ \alpha\ p)\ x$, that is, for each $x$ whose children all satisfy $p$. Then $p$ holds for each value.

*Proof.* As in the lemma, induct on a W tree $w$ with shape $a$, data $f'$ and children $f_j$, with $p[f_j]$ for each $j$. Take $x$ as in the lemma, so that $\mathrm{Fix.mk}\ x = [w]$. The predicate $\mathrm{PredLast}\ \alpha\ p$ is true at the first $n$ indices and is $p$ at the last index. The children of $x$ in its representation are the classes $[f_j]$, so the lifting in a QPF gives $\mathrm{LiftP}(\mathrm{PredLast}\ \alpha\ p)\ x$. The hypothesis gives $p(\mathrm{Fix.mk}\ x) = p[w]$. $\square$

**Proposition (Constructor and destructor of Fix are inverse).** For each $x$, $\mathrm{Fix.dest}(\mathrm{Fix.mk}\ x) = x$, and for each value $t$, $\mathrm{Fix.mk}(\mathrm{Fix.dest}\ t) = t$.

*Proof.* For the second equation, apply the lemma to $h_1 = \mathrm{Fix.mk} \circ \mathrm{Fix.dest}$ and $h_2 = \mathrm{id}$. By the recursion equation, $h_1(\mathrm{Fix.mk}\ x) = \mathrm{Fix.mk}(\overline{\mathrm{Fix.mk}} \mathbin{<\$\$>} \overline{\mathrm{Fix.dest}} \mathbin{<\$\$>} x) = \mathrm{Fix.mk}(\bar h_1 \mathbin{<\$\$>} x)$. If $\bar h_1 \mathbin{<\$\$>} x = \bar h_2 \mathbin{<\$\$>} x = x$, this is $\mathrm{Fix.mk}\ x = h_2(\mathrm{Fix.mk}\ x)$. For the first equation, the same computation gives $\mathrm{Fix.dest}(\mathrm{Fix.mk}\ x) = \bar h_1 \mathbin{<\$\$>} x$. Now $h_1 = \mathrm{id}$, and the identity law of the functor gives $x$. $\square$

So $\mathrm{Fix}\ F\ \alpha \cong F(\alpha ::: \mathrm{Fix}\ F\ \alpha)$. This is the lemma of Lambek for this initial algebra.

**Proposition (Dependent recursor).** With the notation of the definition, the first component of $\mathrm{Fix.rec}\ g'\ x$ is $x$, for each $x$.

*Proof.* Apply the lemma to $h_1 = \pi_1 \circ \mathrm{Fix.rec}\ g'$ and $h_2 = \mathrm{id}$. By the recursion equation, $h_1(\mathrm{Fix.mk}\ x) = \pi_1(g'(\overline{\mathrm{Fix.rec}\ g'} \mathbin{<\$\$>} x)) = \mathrm{Fix.mk}(\bar\pi_1 \mathbin{<\$\$>} \overline{\mathrm{Fix.rec}\ g'} \mathbin{<\$\$>} x) = \mathrm{Fix.mk}(\bar h_1 \mathbin{<\$\$>} x)$. If $\bar h_1 \mathbin{<\$\$>} x = x$, this is $\mathrm{Fix.mk}\ x$. $\square$

So the second component lies in $\beta\,x$, and $\mathrm{Fix.drec}\ g\ x : \beta\,x$ is well typed.

**Proposition (Constructor and destructor of Cofix are inverse).** For each value $t$ of $\mathrm{Cofix}\ F\ \alpha$, $\mathrm{Cofix.mk}(\mathrm{Cofix.dest}\ t) = t$. For each $x$, $\mathrm{Cofix.dest}(\mathrm{Cofix.mk}\ x) = x$. So two values with the same destruct are equal.

*Proof.* Let $c = x \mapsto \overline{\mathrm{Cofix.dest}} \mathbin{<\$\$>} x$, so that $\mathrm{Cofix.mk} = \mathrm{Cofix.corec}\ c$, and let $m = \mathrm{Cofix.mk} \circ \mathrm{Cofix.dest}$. The equation $\mathrm{Cofix.dest}(\mathrm{Cofix.corec}\ c\ y) = \overline{\mathrm{Cofix.corec}\ c} \mathbin{<\$\$>} c\,y$ of Section 2 and the composition law give $\mathrm{Cofix.dest}(\mathrm{Cofix.mk}\ y) = \overline{m} \mathbin{<\$\$>} y$ for each $y$. With $y = \mathrm{Cofix.dest}\ t$, this is $\mathrm{Cofix.dest}(m\,t) = \overline{m} \mathbin{<\$\$>} \mathrm{Cofix.dest}\ t$. Let $r\ s\ t$ hold when $s = m\,t$. If $r\ s\ t$, each child of $\mathrm{Cofix.dest}\ s$ is $m$ of the child of $\mathrm{Cofix.dest}\ t$ at the same place, and the data agree. This is $\mathrm{LiftR}(\mathrm{Eq} \oplus r)$ of the two destructs. Theorem (Bisimulation for Cofix) of Section 2 gives $m\,t = t$ for each $t$. Then $m = \mathrm{id}$, and $\mathrm{Cofix.dest}(\mathrm{Cofix.mk}\ x) = \overline{m} \mathbin{<\$\$>} x = x$ by the identity law. If $\mathrm{Cofix.dest}\ s = \mathrm{Cofix.dest}\ t$, apply $\mathrm{Cofix.mk}$ to both sides. $\square$

**Proposition (Bisimulation for M types in several variables).** Let $R$ be a relation on $P.M\,\alpha$. Suppose that $R\ x\ y$ implies that there are a shape $a$, data $f$ at the first $n$ indices and children $f_1, f_2$ with $\mathrm{M.dest}\ x = \langle a, \mathrm{splitFun}\ f\ f_1 \rangle$, $\mathrm{M.dest}\ y = \langle a, \mathrm{splitFun}\ f\ f_2 \rangle$ and $R(f_1\,i)(f_2\,i)$ for each $i$. Then $R\ x\ y$ implies $x = y$.

*Proof.* An element of $P.M\,\alpha$ is a pair of a shape $s$, which is a tree of the univariate M type of $\mathrm{last}\ P$, and data on the paths of $s$. Relate two shapes when they are the shapes of two elements related by $R$. By the hypothesis, related shapes have the same root and related children, so Theorem (Bisimulation for M types) of Section 1 makes them equal. For the data, induct on a path. A path at the root reads $f$ for both trees. A path through the child $i$ reads the data of $f_1\,i$ and of $f_2\,i$, which agree by the induction hypothesis, because $R(f_1\,i)(f_2\,i)$. $\square$

### Examples

**Example (Length by recursion).** Let $F$ be the QPF of lists of Section 2, with $F(\alpha ::: X) \cong 1 + A \times X$, where $A$ is the single type of the parameter vector. Write $\mathrm{nil}$ and $\mathrm{cons}(a, t)$ for its elements, so that the list $[5, 7]$ is $\mathrm{Fix.mk}(\mathrm{cons}(5, \mathrm{Fix.mk}(\mathrm{cons}(7, \mathrm{Fix.mk}\ \mathrm{nil}))))$. Let $g : F(\alpha ::: \mathbb{N}) \to \mathbb{N}$ send $\mathrm{nil}$ to $0$ and $\mathrm{cons}(a, k)$ to $k + 1$. The map $\bar h$ applies $h$ to the tail and keeps $a$. By the recursion equation, $\mathrm{Fix.rec}\ g\ (\mathrm{Fix.mk}\ \mathrm{nil}) = g(\mathrm{nil}) = 0$. Then $\mathrm{Fix.rec}\ g\ [7] = g(\mathrm{cons}(7, 0)) = 1$, and $\mathrm{Fix.rec}\ g\ [5, 7] = g(\mathrm{cons}(5, 1)) = 2$. So $\mathrm{Fix.rec}\ g$ is the length.

**Example (The destructor on a list).** By the first equation of the proposition on inverse maps, $\mathrm{Fix.dest}\ [5, 7] = \mathrm{Fix.dest}(\mathrm{Fix.mk}(\mathrm{cons}(5, [7]))) = \mathrm{cons}(5, [7])$. A definition by cases reads this layer. For example, the head of a list is the function that sends $t$ to $\mathrm{none}$ if $\mathrm{Fix.dest}\ t = \mathrm{nil}$ and to $\mathrm{some}\ a$ if $\mathrm{Fix.dest}\ t = \mathrm{cons}(a, t')$. It does not recurse.

**Example (A stream by corecursion).** Let $F(\alpha ::: X) = A \times X$ with $A = \mathbb{N}$. Then $\mathrm{Cofix}\ F\ \alpha$ is the type of streams of natural numbers. Let $g : \mathbb{N} \to A \times \mathbb{N}$ be $g\,k = (k^2, k + 1)$. The equation of the corecursor gives $\mathrm{Cofix.dest}(\mathrm{Cofix.corec}\ g\ 0) = (0, \mathrm{Cofix.corec}\ g\ 1)$ and $\mathrm{Cofix.dest}(\mathrm{Cofix.corec}\ g\ 1) = (1, \mathrm{Cofix.corec}\ g\ 2)$. So $\mathrm{Cofix.corec}\ g\ 0$ is the stream $0, 1, 4, 9, \dots$ of squares.

**Example (Two equal streams).** With the same $F$ and a number $c$, let $u = \mathrm{Cofix.corec}\ g_1\ ()$ with $g_1\,() = (c, ())$ on the state type $\mathrm{Unit}$, and let $v_k = \mathrm{Cofix.corec}\ g_2\ k$ with $g_2\,k = (c, k + 1)$ on $\mathbb{N}$. Let $r\ s\ t$ hold when $s = u$ and $t = v_k$ for some $k$. Then $\mathrm{Cofix.dest}\ u = (c, u)$ and $\mathrm{Cofix.dest}\ v_k = (c, v_{k + 1})$. The data agree and the children are related by $r$. So bisimulation gives $u = v_k$ for each $k$: both are the constant stream $c, c, c, \dots$, although their states differ.

**Counterexample (No finite stream).** For the same $F$, the type $\mathrm{Fix}\ F\ \alpha$ is empty. Apply the induction principle to the predicate $p = \mathrm{False}$. Each $x = (a, t)$ has exactly one child $t$, so $\mathrm{LiftP}(\mathrm{PredLast}\ \alpha\ p)\ x$ says $p\,t$, which is false. The hypothesis of the induction principle holds because its premise never holds. So $p$ holds for each value, and no value exists. This shows that $\mathrm{Fix}$ and $\mathrm{Cofix}$ differ: the same functor has no finite values and many infinite ones.

### The library around it

::: mathlib
`MvQPF.Fix.ind` · `Mathlib.Data.QPF.Multivariate.Constructions.Fix`

Mathlib states the hypothesis with `MvFunctor.LiftP` and `TypeVec.PredLast`, as in the proposition. The lemma on maps that are equal on constructors is `MvQPF.Fix.ind_rec`, and its key step is `MvQPF.Fix.ind_aux`.

<?decl MvQPF.Fix.ind?>
:::

- `MvQPF.Fix.mk`: the constructor `F (α ::: Fix F α) → Fix F α` of the definition.
- `MvQPF.Fix.dest`: the destructor, defined as `MvQPF.Fix.rec` of the map of `MvQPF.Fix.mk`, with `MvQPF.Fix.dest_mk` and `MvQPF.Fix.mk_dest`.
- `MvQPF.Fix.rec`: the recursor `(F (α ::: β) → β) → Fix F α → β`, with the equation `MvQPF.Fix.rec_eq` of Section 2 and the uniqueness `MvQPF.Fix.rec_unique`.
- `MvQPF.Fix.drec`: the dependent recursor for a family `β : Fix F α → Type u`, built from `MvQPF.Fix.rec` as in the definition.

::: mathlib
`MvQPF.Cofix.corec` · `Mathlib.Data.QPF.Multivariate.Constructions.Cofix`

The corecursor takes `g : β → F (α ::: β)`. Its equation is `MvQPF.Cofix.dest_corec`. The variants `MvQPF.Cofix.corec'` and `MvQPF.Cofix.corec₁` allow the rule to return a finished value of `Cofix F α` in place of a new state.

<?decl MvQPF.Cofix.corec?>
:::

- `MvQPF.Cofix.dest`: the destructor `Cofix F α → F (α ::: Cofix F α)`, defined on representatives by `MvPFunctor.M.dest`.
- `MvQPF.Cofix.mk`: the constructor, defined by `MvQPF.Cofix.corec`, with `MvQPF.Cofix.mk_dest`, `MvQPF.Cofix.dest_mk`, `MvQPF.Cofix.ext` and `MvQPF.Cofix.ext_mk`.

::: mathlib
`MvPFunctor.M.bisim` · `Mathlib.Data.PFunctor.Multivariate.M`

The hypothesis asks for one shape `a` and one data arrow `f` with `M.dest P x = ⟨a, splitFun f f₁⟩` and `M.dest P y = ⟨a, splitFun f f₂⟩`. The variants `MvPFunctor.M.bisim₀` and `MvPFunctor.M.bisim'` take an equivalence relation and compare the destructs after the quotient.

<?decl MvPFunctor.M.bisim?>
:::

- `MvPFunctor.M.dest`: the destructor `P.M α → P (α ::: P.M α)`, read through `MvPFunctor.M.Path`.
- `MvPFunctor.M.corec`: the corecursor `(β → P (α ::: β)) → β → P.M α`, with the equation `MvPFunctor.M.dest_corec` of Section 2.
- `MvPFunctor.M.mk`: the constructor `P (α ::: P.M α) → P.M α`, defined by `MvPFunctor.M.corec`.

Common errors of a learner: The first error is to define a function on `MvQPF.Fix` by pattern matching on a W tree; use `MvQPF.Fix.rec` or `MvQPF.Fix.dest`, which respect the quotient. The second error is to expect `MvQPF.Cofix.mk` to be the definition of `MvQPF.Cofix`; it is a derived map, and the destructor is primary.

### Exercises

1. (A) For the QPF of lists, define the sum of a list of natural numbers with $\mathrm{Fix.rec}$ and compute it on $[2, 3]$ with the recursion equation. Hint: send $\mathrm{cons}(a, k)$ to $a + k$.
2. (A) Prove that $\mathrm{Fix.mk}$ is injective and that $\mathrm{Fix.dest}$ is injective. Hint: use the proposition on inverse maps.
3. (B) Prove $\mathrm{Fix.rec}\ \mathrm{Fix.mk} = \mathrm{id}$ with the lemma on maps that are equal on constructors. Hint: compare with the proof of $\mathrm{Fix.mk} \circ \mathrm{Fix.dest} = \mathrm{id}$.
4. (B) Show that $\mathrm{Fix}\ F\ \alpha$ is empty when each shape of $P$ has a position at the last index. Hint: follow the counterexample, with the lifting in a QPF.
5. (B) For the stream functor, define the stream $1, 2, 4, 8, \dots$ with $\mathrm{Cofix.corec}$, and compute its first two destructs. Hint: let the state be the next value.
6. (B) Show that the relation that holds for all pairs of M trees satisfies the hypothesis of the bisimulation for M types if the condition on the data $f$ is removed. Conclude that the condition is needed when some $\alpha_i$ has two elements.
7. (C) Let $\beta$ be a constant family with value $Y$, and let $g : F(\alpha ::: \mathrm{Fix}\ F\ \alpha \times Y) \to Y$. Prove that $d = \mathrm{Fix.drec}\ g$ satisfies $d(\mathrm{Fix.mk}\ x) = g(\overline{t \mapsto (t, d\,t)} \mathbin{<\$\$>} x)$. Hint: use the recursion equation for $g'$ and the proposition on the dependent recursor.

### Notes and history

In the language of category theory, $\mathrm{Fix.mk}$ is the structure map of an initial algebra and $\mathrm{Cofix.dest}$ is the structure map of a final coalgebra. The recursor is also called a catamorphism or a fold, and the corecursor an anamorphism or an unfold. The fact that the structure map of an initial algebra is an isomorphism is the lemma of Lambek. The dependent recursor gives a paramorphism when the family is constant, as in Exercise 7.

The construction of these maps through W trees, M trees and quotients is the method of Avigad, Carneiro and Hudon in "Data Types as Quotients of Polynomial Functors". The Mathlib files give the interface names in their docstrings: `mk`, `dest`, `rec`, `drec` and `ind` for `MvQPF.Fix`, `mk`, `dest`, `corec` and `bisim` for `MvQPF.Cofix` and for `MvPFunctor.M`.

### Reference

<?reference?>

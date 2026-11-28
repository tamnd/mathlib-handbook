---
title: The order tactic and SAT certificates
kind: api
modules:
  - Mathlib.Tactic.Order
  - Mathlib.Tactic.Order.CollectFacts
  - Mathlib.Tactic.Order.Graph.Basic
  - Mathlib.Tactic.Order.Graph.Tarjan
  - Mathlib.Tactic.Order.Preprocessing
  - Mathlib.Tactic.Order.ToInt
  - Mathlib.Tactic.Sat.FromLRAT
explains:
  E2: [Mathlib.Tactic.Order.AtomicFact, Mathlib.Tactic.Order.Graph.findSCCs, Mathlib.Tactic.Order.le_of_not_lt_le, Mathlib.Tactic.Order.ToInt.exists_translation, Sat.Fmla.refute, Sat.Valuation.satisfies_fmla, Mathlib.Tactic.Sat.fromLRAT]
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

## The order tactic and SAT certificates

### Overview

The tactic `order` decides the goals that follow from the axioms of a preorder, a partial order, a linear order or a lattice. It proves `a ≤ b → b < c → a < c` in any preorder, and `a ≤ b → b ≤ a → a = b` in a partial order, with no lemma named by the user. Unlike `linarith`, it needs no ring: it works in a type of sets, of filters or of ordinals. This section explains the algorithm and the theorem that makes it complete, and the modules that implement each step.

The second part of the section is about the command `lrat_proof`. It turns the output of an external SAT solver into a theorem of Lean. The kernel checks the proof in linear time, step by step. The two parts share one idea: a search outside the kernel, and a check of a certificate inside.

### The library around it

#### The facts

The tactic first negates the goal, so that it must derive `False`. Then it collects the facts of the context about the order. The type `Mathlib.Tactic.Order.AtomicFact` has one constructor for each form.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.Order.AtomicFact.le` | a fact $x \le y$ |
| `Mathlib.Tactic.Order.AtomicFact.lt` | a fact $x < y$ |
| `Mathlib.Tactic.Order.AtomicFact.nle` | a fact $\lnot (x \le y)$ |
| `Mathlib.Tactic.Order.AtomicFact.ne` | a fact $x \ne y$ |
| `Mathlib.Tactic.Order.AtomicFact.isTop` | a fact that $x$ is the top element |
| `Mathlib.Tactic.Order.AtomicFact.isInf` | a fact $z = x \sqcap y$ |

The function `Mathlib.Tactic.Order.collectFacts` reads the hypotheses and gives each term an index as an atom. It sorts the facts by type, so one call of `order` can work in several types at once.

#### Preprocessing and the graph of ≤

The step `Mathlib.Tactic.Order.preprocessFacts` rewrites the facts in a form that depends on the order. In a preorder, $x < y$ becomes the two facts $x \le y$ and $\lnot (y \le x)$, and $x = y$ becomes $x \le y$ and $y \le x$. In a partial order, $x < y$ becomes $x \le y$ and $x \ne y$. The function `Mathlib.Tactic.Order.findBestOrderInstance` finds the strongest order structure on the type, so that the strongest rules apply.

Then `Mathlib.Tactic.Order.Graph.constructLeGraph` builds a directed graph. The vertices are the atoms, and there is an edge from $x$ to $y$ for each fact $x \le y$. A path from $x$ to $y$ gives a proof of $x \le y$ by transitivity, with `Mathlib.Tactic.Order.Graph.buildTransitiveLeProof`.

A fact $\lnot (x < y)$ adds edges. In a preorder it says $x \le y \to y \le x$, by the lemma `Mathlib.Tactic.Order.le_of_not_lt_le`. So if $y$ is reachable from $x$, the tactic adds the edge from $y$ to $x$, and it repeats this until no new edge appears.

#### The contradiction

In a preorder, the tactic looks for a fact $\lnot (x \le y)$ with a path from $x$ to $y$. In a partial order, it looks for a fact $x \ne y$ where $x$ and $y$ are in the same strongly connected component of the graph. Then $x \le y$ and $y \le x$, so $x = y$ by antisymmetry. The function `Mathlib.Tactic.Order.Graph.findSCCs` finds the components with the algorithm of Tarjan, in time linear in the size of the graph. The state of the algorithm is `Mathlib.Tactic.Order.Graph.TarjanState`.

The method is complete for partial orders. The proof builds a model when the search finds no contradiction. Take as points the strongly connected components $[x]$ of the graph, with $[x] \le [y]$ when $[y]$ is reachable from $[x]$. This relation is a partial order. Each fact $x \le y$ holds, because there is an edge. Each fact $x \ne y$ holds, because otherwise the search finds a contradiction. Each fact $\lnot (x < y)$ holds, because of the edges of the previous step. So the facts have a model, and the goal does not follow from the axioms.

For preorders the method is complete except for facts with only $=$ and $\ne$. The goal $x = y \to y \ne z \to x \ne z$ is true, but the preprocessing of a preorder removes the facts $x \ne y$.

#### Linear orders and lattices

In a linear order, the tactic first tries the procedure of the graph. If it finds no contradiction, it translates the facts to `ℤ` and calls `omega`. The theorem behind the translation is `Mathlib.Tactic.Order.ToInt.exists_translation`: for a finite list of elements $v_1, \dots, v_n$ of a linear order, there is a map $t$ to `ℤ` with $v_i \le v_j \iff t_i \le t_j$. The map preserves the order, so it also preserves $<$, $=$, $\min$ and $\max$, with the lemmas `Mathlib.Tactic.Order.ToInt.toInt_lt_toInt` and `Mathlib.Tactic.Order.ToInt.toInt_sup_toInt_eq_toInt`. In a linear order, a fact $\lnot (x = y)$ gives $x < y$ or $y < x$, so the problem needs case splits, and the translation hands this hard part to `omega`.

In a lattice, the tactic adds the facts $x \sqcap y \le x$, $x \sqcap y \le y$ and the dual facts, and the rule that a lower bound of $x$ and $y$ is below $x \sqcap y$. The step `Mathlib.Tactic.Order.updateGraphWithNltInfSup` adds the edges for these rules.

#### SAT proofs in the LRAT format

The command `lrat_proof` takes a name, a formula in conjunctive normal form in the format DIMACS, and a proof in the format LRAT. It makes a theorem that says the formula is false for all values of the variables.

```lean
lrat_proof foo
  "p cnf 2 4  1 2 0  -1 2 0  1 -2 0  -1 -2 0"
  "5 -2 0 4 3 0  5 d 3 4 0  6 1 0 5 1 0  6 d 1 0  7 0 5 2 6 0"
```

The formula has two variables $a$, $b$ and the four clauses $a \lor b$, $\lnot a \lor b$, $a \lor \lnot b$, $\lnot a \lor \lnot b$. Each line of the proof adds a clause and names the clauses that give it by unit propagation, or deletes clauses. The last line adds the empty clause. The theorem `foo` is the negation of the formula, as a statement about all propositions $a$ and $b$.

| Lean name | Statement |
|---|---|
| `Sat.Literal` | a variable or its negation |
| `Sat.Clause` | a list of literals, read as a disjunction |
| `Sat.Fmla` | a list of clauses, read as a conjunction |
| `Sat.Valuation.satisfies_fmla` | a valuation makes each clause of the formula true |
| `Sat.Fmla.refute` | if the formula has a proof of the empty clause, then the goal $p$ holds |
| `Mathlib.Tactic.Sat.fromLRAT` | reads the two strings and adds the theorem |

The function `Mathlib.Tactic.Sat.fromLRAT` parses the input with `Mathlib.Tactic.Sat.Parser.parseDimacs` and `Mathlib.Tactic.Sat.Parser.parseLRAT`. Then `Mathlib.Tactic.Sat.buildProof` makes one step of proof for each line. Each step is a short proof by unit propagation, so the check is linear in the size of the certificate. The format LRAT records the propagation steps, which the format DRAT does not. The term `from_lrat` gives the same proof as a term, with no new theorem.

#### Common errors

1. `order` fails on a goal that needs arithmetic, such as `x < x + 1`. The tactic sees $x$ and $x + 1$ as two unrelated atoms. Use `linarith` or `omega` for such goals.
2. `order` fails in a preorder on a goal with only $=$ and $\ne$, such as `x = y → x ≠ z → y ≠ z`. Use `subst` and then `assumption`, or `grind`.
3. `lrat_proof` fails with an error of parsing when the DIMACS text has comment lines that start with `c`. The parser expects the text to start with the header `p cnf`. Remove the comment lines first. Then the text can come from a file with `include_str`.

### Exercises

1. (A) Prove `a < b → b ≤ c → c ≤ d → a < d` in a preorder with `order`, and give the graph that the tactic builds.
2. (A) Prove `a ≤ b → b ≤ c → c ≤ a → a = c` in a partial order with `order`, and name the component that contains $a$, $b$ and $c$.
3. (B) Give a model of the facts $x \le y$, $\lnot (y \le x)$, $y \le z$ in a partial order, and explain why `order` fails on the goal $z \le x$.
4. (B) Prove `min a b ≤ max a b` in a linear order with `order`, and explain the role of the translation to `ℤ`.
5. (B) Write the clauses of the formula $(a \lor b) \land \lnot a \land \lnot b$ in the format DIMACS.
6. (C) Prove `Mathlib.Tactic.Order.ToInt.exists_translation` for $n = 3$ by hand: sort the three values and give the map.

### Reference

<?reference?>

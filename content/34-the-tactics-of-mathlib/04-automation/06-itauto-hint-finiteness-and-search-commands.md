---
title: itauto, hint, finiteness and the search commands
kind: api
modules:
  - Mathlib.Tactic.ITauto
  - Mathlib.Tactic.Hint
  - Mathlib.Tactic.Finiteness
  - Mathlib.Tactic.Finiteness.Attr
  - Mathlib.Tactic.GrindAttrs
  - Mathlib.Tactic.ErwQuestion
  - Mathlib.Tactic.Find
  - Mathlib.Tactic.FindSyntax
explains:
  E2: [Mathlib.Tactic.ITauto.IProp, Mathlib.Tactic.ITauto.Proof, Mathlib.Tactic.ITauto.prove, Mathlib.Tactic.ITauto.Context.add, Mathlib.Tactic.Hint.hint, Mathlib.Tactic.Hint.addHint, Mathlib.Tactic.Find.findType, "Mathlib.Tactic.Erw?.extractRewriteEq"]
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

## itauto, hint, finiteness and the search commands

### Overview

This section collects several tools of automation that the earlier sections do not cover. The tactic `itauto` is a complete decision procedure for intuitionistic propositional logic. The tactic `hint` runs a list of registered tactics and reports those that succeed. The tactic `finiteness` proves that a value in `ℝ≥0∞` is finite. The tactics `compactness`, `closedness` and `membership` call `grind` with a special set of lemmas. The last group helps a user find things: `#find` searches for lemmas by the shape of their type, `#find_syntax` searches for syntax, and `erw?` explains why `rw` fails where `erw` succeeds.

Of these, only `itauto` has a real algorithm, so most of the section is about it.

### The library around it

#### What itauto proves

The tactic `itauto` proves a goal when it is a tautology of intuitionistic propositional logic. Its atoms are arbitrary propositions, and its connectives are `True`, `False`, `∧`, `∨`, `→`, `¬`, `↔`, `Xor` and `=` and `≠` between propositions. It does not handle `∀`, `∃` or definitions, so a user must simplify or instantiate these first. The proof uses no axiom, except `propext` when the goal has an equality of propositions. For example, `itauto` proves $\neg (p \leftrightarrow \neg p)$. Proof: assume $p \leftrightarrow \neg p$. If $p$ holds, then $\neg p$ holds, a contradiction, so $\neg p$. Then $p$ holds by the other direction, a contradiction again. No step uses the excluded middle.

The tactic does not prove $p \lor \neg p$, which is not an intuitionistic tautology. The variant `itauto [a, b]` splits on $a \lor \neg a$ and $b \lor \neg b$ when it can find instances of `Decidable a` and `Decidable b`. With `itauto *` it splits on each atom that is decidable. With `itauto!` it may use the excluded middle for any atom, so it works as a classical solver, but the method is slow for this use.

#### Propositions and proofs as data

The module `Mathlib.Tactic.ITauto` first reads the goal into the type `Mathlib.Tactic.ITauto.IProp`, by `Mathlib.Tactic.ITauto.reify`. Its constructors are `var n` for the atom with index $n$, `true`, `false`, `and'`, `or` and `imp`. The constructor `and'` carries an `Mathlib.Tactic.ITauto.AndKind`: `and` for a conjunction, `iff` for a biconditional and `eq` for an equality of propositions. The algorithm treats the three in the same way, as $(p \to q) \land (q \to p)$ for the last two, but it must remember which lemmas to use when it builds the proof. The negation `Mathlib.Tactic.ITauto.IProp.not` is $p \to \bot$, and `Mathlib.Tactic.ITauto.IProp.xor` is unfolded at once.

The search returns a term of the type `Mathlib.Tactic.ITauto.Proof`, a small language of proofs. Its constructors include `hyp` for a hypothesis, `triv` for the proof of `True`, `intro` and `app` for implication, `andIntro`, `andLeft` and `andRight` for conjunction, `orInL`, `orInR` and `orElim'` for disjunction, `curry` and `curry₂` for the rewriting of implications, and `em` and `decidableElim` for the case splits. The function `Mathlib.Tactic.ITauto.applyProof` turns this term into a Lean proof of the goal.

#### The algorithm G4ip

The prover uses the calculus G4ip of Dyckhoff. A naive search for intuitionistic proofs can loop: the left rule for $A \to B$ keeps the hypothesis $A \to B$, and the search may use it again forever. G4ip replaces this rule by rules that depend on the form of $A$. Each rule makes the sequent smaller in a well-founded order, so the search ends with no check for loops. The prover sorts its rules into three levels.

1. Level 1 rules keep validity and do not split. The function `Mathlib.Tactic.ITauto.Context.add` applies the left rules when it adds a hypothesis: it drops $\top$, closes the goal on $\bot$, splits $A \land B$ into $A$ and $B$, drops $\bot \to A$, replaces $\top \to A$ by $A$, replaces $A \land B \to C$ by $A \to B \to C$, and replaces $A \lor B \to C$ by $A \to C$ and $B \to C$. The function `Mathlib.Tactic.ITauto.prove` applies the right rules: it closes $\top$ and turns the goal $A \to B$ into the goal $B$ with the new hypothesis $A$. The search also uses $P$ and $P \to A$ with an atom $P$ to get $A$.
2. Level 2 rules keep validity but split the goal in two. A goal $A \land B$ becomes two goals, and a hypothesis $A \lor B$ gives two cases.
3. Level 3 rules may lose validity, so the function `Mathlib.Tactic.ITauto.search` tries them only when nothing else applies, with backtracking. The goal $A \lor B$ follows from $A$ or from $B$. A hypothesis $(A_1 \to A_2) \to C$ gives the goal $B$ if $A_2$ follows from $A_2 \to C$ and $A_1$, and $B$ follows from $C$.

The last rule is the key rule of G4ip. It is sound: assume $(A_1 \to A_2) \to C$. From $A_2 \to C$ and $A_1$ one gets $A_2$, so $A_1 \to A_2$ holds under the hypothesis $A_2 \to C$. And $A_2 \to C$ holds since $A_2$ implies $A_1 \to A_2$, which implies $C$. So $A_1 \to A_2$ holds, then $C$, then $B$.

When `Context.add` finds a proof of $\bot$, it returns a function that gives a proof of any proposition, and the search ends at once. Completeness of G4ip means that `itauto` proves each intuitionistic tautology. The entry point of the tactic is `Mathlib.Tactic.ITauto.itautoCore`.

#### hint

The module `Mathlib.Tactic.Hint` keeps a list of tactics with priorities in the extension `Mathlib.Tactic.Hint.hintExtension`. The command `register_hint 1000 ring` adds a tactic, through `Mathlib.Tactic.Hint.addHint`. Other modules of Mathlib register tactics such as `ring`, `norm_num`, `positivity`, `linarith`, `omega`, `grind`, `fun_prop`, `exact?` and `aesop`. The function `Mathlib.Tactic.Hint.hint` runs the tactics in the order of priority, from high to low, and keeps each one that succeeds without an error. It stops at the first tactic that closes the goal. It then shows a suggestion for each success, with the tactics that leave fewer goals first. If no tactic closes the goal, the goal is closed by `sorry`, so `hint` must not stay in a finished proof.

#### finiteness

The tactic `finiteness` proves goals $x < \infty$ and $x \ne \infty$ in `ℝ≥0∞`. It is a call of `aesop` with the rule set `finiteness`, declared in the module `Mathlib.Tactic.Finiteness.Attr`, and with the rules of `simp` turned off. It also uses `assumption`, `intros` and `positivity`. A lemma joins the rule set with the attribute `@[aesop (rule_sets := [finiteness]) safe]`, as `MeasureTheory.measure_union_ne_top` does. A lemma should state $x \ne \infty$, not $x < \infty$: the step from $\ne$ to $<$ is the safe rule `Ne.lt_top`, and the converse step is not safe. The variant `finiteness?` shows the proof, `finiteness [h]` adds $h$ to the context first, and `finiteness_nonterminal` may leave goals. Section 7 of this chapter treats `finiteness` in full, with the arithmetic of `ℝ≥0∞` behind its rules.

#### Special sets of grind lemmas

The module `Mathlib.Tactic.GrindAttrs` declares three attributes for `grind`: `compactness`, `closedness` and `membership`. The tactic `compactness` is `grind only [compactness]`, and the same holds for the other two. So `compactness` proves that a set is compact from the lemmas with this attribute, `closedness` proves that a set is closed, and `membership` proves that an element is in a substructure by backward reasoning. Lemmas that pass from one property to another, such as `Set.Finite.isCompact`, are also tagged, so that hypotheses of a different kind can be used. The tactics also serve as dischargers, as in `fun_prop (disch := compactness)`, and the sets combine, as in `grind only [compactness, closedness]`.

#### Search commands

The command `#find` of the module `Mathlib.Tactic.Find` finds the declarations whose conclusion matches a pattern, such as `#find _ + _ = _ + _`. The function `Mathlib.Tactic.Find.findType` does the search. It keeps a cache, `Mathlib.Tactic.Find.findDeclsPerHead`, from the head symbol of each conclusion to the declarations, so only the declarations with the right head are matched. It shows at most 20 results. Inside a proof, the tactic `#find` has the same syntax, and the tactic `find` lists the lemmas that `apply` can use on the goal.

The command `#find_syntax "∘"` of the module `Mathlib.Tactic.FindSyntax` lists the syntax declarations that contain the string. It also makes a rough attempt to show the form of each syntax, through `Mathlib.FindSyntax.extractSymbols`, and this form need not be exact.

The tactic `erw? [h]` of the module `Mathlib.Tactic.ErwQuestion` runs `erw [h]`. Then `Mathlib.Tactic.Erw?.extractRewriteEq` reads the proof to find the term that the rule matched and the left side of the rule. These are equal by definition but not at reducible transparency, which is why `rw` fails. The function `Mathlib.Tactic.Erw?.logDiffs` searches the two terms for the first subterms that differ at reducible transparency, and reports them. With the option `tactic.erw?.verbose`, it reports more steps.

#### Common errors

1. `itauto` fails on a goal with `∀` or with a definition such as `Set.Subset`. These are atoms or are not supported. Introduce the variables and unfold the definition first, for example with `intro` and `simp only`.
2. `itauto` fails on $p \lor \neg p$ or on $\neg \neg p \to p$. These are not intuitionistic tautologies. Use `itauto [p]` with a `Decidable p` instance, or `itauto!`.
3. `hint` seems to close the goal, but the file still has a warning. If no registered tactic closes the goal, `hint` closes it by `sorry`. Replace `hint` by one of the suggestions.

### Exercises

1. (A) Prove $\neg (p \leftrightarrow \neg p)$ by hand in a calculus of natural deduction, and check that the proof uses no excluded middle.
2. (A) Give the `Mathlib.Tactic.ITauto.IProp` term for $(p \land q) \to (q \lor r)$, with $p, q, r$ the atoms 0, 1 and 2.
3. (B) Apply the level 1 rules of `Mathlib.Tactic.ITauto.Context.add` to the hypothesis $(p \lor q) \to (r \land s)$, and give the hypotheses that remain.
4. (B) Show that the rule for $(A_1 \to A_2) \to C$ loses validity: give a sequent that is valid but whose premise $A_2 \to C, A_1 \vdash A_2$ is not.
5. (C) Show that the excluded middle $p \lor \neg p$ is not provable in G4ip, by a search that tries each rule on the empty context.

### Reference

<?reference?>

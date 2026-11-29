---
title: Normal forms and recursive normalization
kind: theory
modules:
  - Mathlib.Lean.Expr.Rat
  - Mathlib.Util.AtomM.Recurse
  - Mathlib.Util.VersoRoles
explains:
  E2: [Lean.Expr.isExplicitNumber, Mathlib.Tactic.AtomM.RecurseM, Mathlib.Tactic.AtomM.RecurseM.run, Mathlib.Tactic.AtomM.recurse, code]
  E1: auto
lower:
  Lean.Expr.isExplicitNumber: "a Boolean test on expressions for tactic code; its mathematics is the uniqueness of the reduced fraction, which this section proves on paper"
  Mathlib.Tactic.AtomM.RecurseM: "a monad abbreviation for tactic code, a reader over AtomM with a simp context and a cleanup function; it has no theorems"
  Mathlib.Tactic.AtomM.RecurseM.run: "a partial def that runs tactic code; it has no theorems and no proof of termination"
  Mathlib.Tactic.AtomM.recurse: "a metaprogram that runs a normalizer from the leaves to the root; its correctness is the congruence argument of this section and not a Lean theorem"
  code: "a code block for Verso docstrings that records a language and renders the listing verbatim; it has no mathematical content"
families: []
requires: [V01.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Normal forms and recursive normalization

### Overview

Many tactics of Mathlib prove an equation $s = t$ in the same way: they compute a *normal form* of each side and compare the two results. The tactic `norm_num` writes a numerical expression as a number in a fixed form, and `ring_nf` writes a polynomial expression as a sum of monomials in a fixed order. The method is correct only when the normal form has two properties: each term equals its normal form, and two equal terms have the same normal form. This section gives the mathematics behind these two properties for the cases that Mathlib uses.

The section has three parts. The first part treats the normal form of rational numbers, which the test `Lean.Expr.isExplicitNumber` recognizes, and proves that each rational number has exactly one normal form. The second part treats the normalization of a term with *atoms*, the subterms that a normalizer does not parse, and proves that a normalization from the leaves of the term to the root gives a correct proof. The functions `Mathlib.Tactic.AtomM.recurse` and `Mathlib.Tactic.AtomM.RecurseM.run` implement it. The last part is short: the docstrings of these tactics show code in the form the author writes it, and the code block `code` keeps the text verbatim.

The section uses the vocabulary of the first two sections of this chapter: expressions, the local context, and the atoms of `Mathlib.Tactic.AtomM`. It does not need any knowledge of how to write a tactic.

### Definitions

**Definition (Normal form function).** Let $T$ be a set of terms and let $\sim$ be an equivalence relation on $T$, for example "the two terms denote the same number". A *normal form function* for $\sim$ is a map $N : T \to T$ with $t \sim N(t)$ for each $t$, and with $N(s) = N(t)$ whenever $s \sim t$. A term $t$ is *in normal form* when $N(t) = t$. A normal form function turns the question $s \sim t$, which can be hard, into the comparison of two terms, which a program does by inspection.

**Definition (Rational in normal form).** A *natural number in normal form* is a numeral $n$, written with the digits of a literal, in any type. An *integer in normal form* is $n$ or $-n$ for a natural number $n$ in normal form. A *rational in normal form* is an integer in normal form, or a quotient $n / d$ where $n$ is an integer in normal form, $d$ is a natural number in normal form, $d \neq 1$, and $\gcd(|n|, d) = 1$ with $d \geq 1$. The test `Lean.Expr.isExplicitNumber` returns true exactly on these expressions, and on raw literals. The function `Lean.Expr.rat?` returns the rational number that such an expression denotes. The tactic `norm_num` writes its results in this form, so the test lets other tactics see that a term is already a finished number.

**Definition (Atoms).** Let a normalizer handle some operations, for example $+$, $\cdot$ and the numerals for `ring`. An *atom* of a term is a maximal subterm whose head is not one of these operations, for example $\sin(x + y)$ or a variable $x$. The monad `Mathlib.Tactic.AtomM` keeps a list of the atoms it has seen and gives each one an index. Two atoms get the same index when they are equal up to the reducibility setting of the configuration.

**Definition (Recursive normalization).** Let `eval` be a normalizer that takes a term $t$ and returns a term $t'$ with a proof of $t = t'$, or fails. The *recursive normalization* of a term $t$ applies `eval` to the maximal subterms on which it does not fail, and when `eval` meets an atom, it first applies the recursive normalization to the arguments of the atom. The monad `Mathlib.Tactic.AtomM.RecurseM` is `Mathlib.Tactic.AtomM` with a read only context: a `simp` context for the traversal and a cleanup function that puts each result in a form for a human reader. Its role is to carry these data through the recursion.

**Definition (Run and recurse).** The function `Mathlib.Tactic.AtomM.RecurseM.run` runs a computation in `Mathlib.Tactic.AtomM.RecurseM` from a reference to the state of `Mathlib.Tactic.AtomM`, a configuration, the normalizer `eval` and the cleanup function. Inside the run, each new atom is evaluated by a recursive call on its subterms. The function `Mathlib.Tactic.AtomM.recurse` is the main use: it runs `Mathlib.Tactic.AtomM.onSubexpressions` on one target term, and so normalizes the term from the leaves to the root. The tactics `ring_nf`, `abel_nf` and `field_simp` call it.

**Definition (Verbatim code block).** In a docstring in the Verso format, a fence of three backquotes followed by the word `code` and a language name, such as `python`, opens a code listing. The code block `code` of `Mathlib.Util.VersoRoles` records the language name in a `Mathlib.VersoRoles.CodeWithLanguage` and renders the listing verbatim, with no change to the text. A docstring can then show code in a language other than Lean, such as the shell command that runs a script, exactly as a reader must type it.

### Theorems and proofs

**Proposition (A normal form decides the equivalence).** Let $N$ be a normal form function for $\sim$ on $T$. Then $s \sim t$ if and only if $N(s) = N(t)$. If $N(t) = t$ for each $t$ in a set $F$ of terms, and each class of $\sim$ meets $F$, then each class contains exactly one element of $F$.

*Proof.* If $s \sim t$, then $N(s) = N(t)$ by definition. Conversely, if $N(s) = N(t)$, then $s \sim N(s) = N(t) \sim t$, and $s \sim t$ because $\sim$ is symmetric and transitive. For the second statement, let $f, f' \in F$ be in the same class. Then $f = N(f) = N(f') = f'$. $\square$

**Theorem (Uniqueness of the reduced fraction).** Each rational number $q$ can be written as $q = n / d$ with $n \in \mathbb{Z}$, $d \in \mathbb{N}$, $d \geq 1$ and $\gcd(|n|, d) = 1$, and the pair $(n, d)$ is unique.

*Proof.* Existence. Write $q = a / b$ with $a, b \in \mathbb{Z}$ and $b \neq 0$. If $b < 0$, replace $(a, b)$ by $(-a, -b)$, so that $b \geq 1$. Let $g = \gcd(|a|, b)$, which is at least $1$ because $b \geq 1$. Put $n = a / g$ and $d = b / g$, which are integers. Then $q = n / d$, $d \geq 1$, and $\gcd(|n|, d) = 1$, because a common divisor $c > 1$ of $|n|$ and $d$ would make $cg$ a common divisor of $|a|$ and $b$ that is larger than $g$.

Uniqueness. Let $n / d = n' / d'$ with both pairs as in the statement. Then $n d' = n' d$, so $d$ divides $n d'$. As $\gcd(|n|, d) = 1$, the lemma of Euclid gives that $d$ divides $d'$. In the same way $d'$ divides $d$. Both are at least $1$, so $d = d'$. Then $n d = n' d$ and $d \neq 0$ give $n = n'$. $\square$

**Corollary (Numbers in normal form).** The map that sends a rational in normal form to the rational number it denotes is a bijection onto $\mathbb{Q}$. So two rationals in normal form denote the same number if and only if they are the same expression.

*Proof.* Let $q \in \mathbb{Q}$, with the unique pair $(n, d)$ of the theorem. If $d = 1$, the only rational in normal form that denotes $q$ is the integer $n$ in normal form, because the form $n / 1$ is excluded by $d \neq 1$. If $d \neq 1$, then $q$ is not an integer, so the only rational in normal form that denotes $q$ is $n / d$. In both cases the expression exists and is unique, because the integer $n$ and the natural number $d$ have unique numerals. $\square$

This corollary is the reason for the conditions $d \neq 1$ and $\gcd(|n|, d) = 1$ in the test. Without $d \neq 1$, the number $3$ would have the two forms $3$ and $3 / 1$. Without the condition on the gcd, it would have the forms $3$ and $6 / 2$. The test asks that the denominator of the rational $n / d$, computed by Lean, is $d$, and by the theorem this holds exactly when $d \geq 1$ and $\gcd(|n|, d) = 1$. In Mathlib the uniqueness is in the lemmas `Rat.num_div_eq_of_coprime` and `Rat.den_div_eq_of_coprime`, and `Rat.num_div_den` writes each rational as its numerator over its denominator.

**Theorem (Correctness of the normalization from the leaves).** Let the terms be built from function symbols, and let `eval` return, for each term $t$ on which it succeeds, a term $t'$ and a proof of $t = t'$. Let $R(t)$ be the result of the recursive normalization of $t$. Then the recursive normalization gives a proof of $t = R(t)$.

*Proof.* By induction on the term $t$. If `eval` fails on $t$ and $t$ is a variable or a constant, then $R(t) = t$, and the proof is reflexivity. If `eval` fails on $t = f(u_1, \ldots, u_k)$, the traversal goes into the arguments. By the induction hypothesis there are proofs of $u_i = R(u_i)$, and the congruence of equality under the application of $f$ gives a proof of $f(u_1, \ldots, u_k) = f(R(u_1), \ldots, R(u_k)) = R(t)$. If `eval` succeeds on $t$, it treats each atom $a = g(v_1, \ldots, v_m)$ of $t$ in the same way: by the induction hypothesis on the smaller terms $v_j$, there is a proof of $a = g(R(v_1), \ldots, R(v_m))$, and `eval` uses the right side as the atom. Then `eval` gives a proof of $t_1 = t'$, where $t_1$ is $t$ with the new atoms, and the congruence on the atoms gives $t = t_1$. Transitivity gives $t = t'$. Last, the cleanup function returns a term $R(t)$ and a proof of $t' = R(t)$, and transitivity gives $t = R(t)$. $\square$

The traversal is the one of `simp`, which builds the congruence proofs. The normalizer is the first step of this traversal at each term, so `simp` tries it on a term before it goes into the subterms. The function `Mathlib.Tactic.AtomM.RecurseM.run` is a `partial def`, so Lean does not check that the recursion stops. In practice each recursive call is on a proper subterm of an atom, which is a smaller term, and a guard stops a recursive call from applying `eval` again to the atom itself.

**Proposition (A shared order of atoms).** Let a normalizer for commutative rings write each sum in the order of the indices of its atoms. If the two sides of an equation are normalized with two different lists of atoms, two equal sides can have different normal forms.

*Proof.* Let the left side be $x + y$, normalized with the list $[x, y]$, so that its normal form is $x + y$. Let the right side be $y + x$, normalized with a new list, which starts with $y$, so that the list is $[y, x]$. Its normal form is $y + x$. The two sides are equal in every commutative ring, but the normal forms are different terms. $\square$

For this reason `Mathlib.Tactic.AtomM.RecurseM.run` and `Mathlib.Tactic.AtomM.recurse` take a reference to the state of `Mathlib.Tactic.AtomM`, and not a new state. A tactic that normalizes several hypotheses and the goal passes the same reference to each call, so all the calls use the same list of atoms. With the same list, the normal form is a normal form function in the sense of the first definition, and the comparison of the two sides is correct.

### Examples

**Example (Normal forms of numbers).** The expressions $5 / 2$, $-7$, $0$ and $-1 / 3$ are rationals in normal form. The expression $10 / 4$ is not, because $\gcd(10, 4) = 2$, and its normal form is $5 / 2$. The expression $7 / 1$ is not, because its denominator is $1$, and its normal form is $7$. The expression $4 / 0$ is not, because the denominator must be at least $1$. In Lean $4 / 0 = 0$, and its normal form is $0$.

**Example (Normalization inside atoms).** Take the goal $\sin(x + y) + \sin(y + x) = 2 \sin(x + y)$ over $\mathbb{R}$. The ring normalizer sees the two atoms $\sin(x + y)$ and $\sin(y + x)$, which are different terms, so `ring` fails. The tactic `ring_nf` calls `Mathlib.Tactic.AtomM.recurse`: the normalization of the argument $y + x$ gives $x + y$, so both atoms become $\sin(x + y)$, and the left side becomes $2 \sin(x + y)$. The two sides now have the same normal form.

**Example (The configuration).** The configuration `Mathlib.Tactic.AtomM.Recurse.Config` has three fields. The field `Mathlib.Tactic.AtomM.Recurse.Config.red` is the reducibility setting used to compare two atoms. The field for local definitions decides whether a variable of a `let` is unfolded. The field for the context decides whether the hypothesis of an implication is available inside its conclusion. With the default setting, an atom and its unfolding by a definition that is not reducible are two different atoms.

**Example (A code listing in a docstring).** A docstring that explains how to call a script of the Mathlib repository can contain a listing with the language name `bash`. The code block `code` keeps the listing verbatim, so the documentation shows the command exactly, and the language name is available to a later step that colors the code.

### The library around it

The definitions of this section are these declarations.

- `Lean.Expr.isExplicitNumber`: the test for a rational in normal form, with `Lean.Expr.rat?` for the value; it is in `Mathlib.Lean.Expr.Rat`.
- `Mathlib.Tactic.AtomM.RecurseM`: the monad of the recursive normalization, a reader monad over `Mathlib.Tactic.AtomM` with a `Mathlib.Tactic.AtomM.Recurse.Context`.
- `Mathlib.Tactic.AtomM.RecurseM.run`: runs a computation in `Mathlib.Tactic.AtomM.RecurseM` with a shared state of atoms, a configuration, a normalizer and a cleanup function.
- `Mathlib.Tactic.AtomM.recurse`: the normalization of one term from the leaves to the root; it calls `Mathlib.Tactic.AtomM.onSubexpressions` inside `Mathlib.Tactic.AtomM.RecurseM.run`.
- `code`: the Verso code block for verbatim listings, with `Mathlib.VersoRoles.CodeWithLanguage` for the recorded language.

The atoms themselves are the subject of section 2 of this chapter, with `Mathlib.Tactic.AtomM.addAtom`, `Mathlib.Tactic.AtomM.run` and the state `Mathlib.Tactic.AtomM.State`. The module `Mathlib.Util.VersoRoles` also gives the roles `url`, `library_note` and `cite` for docstrings, which section 3 describes.

### Exercises

1. (A) Write the rationals $12 / 18$, $-14 / 7$, $9 / 1$ and $0 / 5$ in normal form.
2. (A) Let $N$ be a normal form function for $\sim$. Prove that $N(N(t)) = N(t)$ for each $t$.
3. (A) List the atoms of the terms $x + 0$, $\sin(x) \cdot 2$ and $\sin(x \cdot y) + \exp(x)$ for the ring normalizer.
4. (B) Prove that the integer $n$ and the natural number $d \geq 1$ satisfy $\gcd(|n|, d) = 1$ if and only if the reduced fraction of $n / d$ has the denominator $d$.
5. (B) Let $\sim$ be the relation "equal as polynomials" on the terms built from $x$, $y$, $+$ and $\cdot$. Describe a normal form function for $\sim$, and explain why it depends on an order of the variables.
6. (B) Find a goal that `ring_nf` closes and `ring` does not close, other than the example of this section, and say which atoms become equal after the normalization of their arguments.
7. (B) In the proof of the correctness of the normalization, say where the congruence of equality is used and where transitivity is used. Explain why a normalizer that returns a term without a proof cannot be used in this method.
8. (C) Let $T$ be the set of terms built from the numerals of $\mathbb{N}$, $+$ and $\cdot$, and let $s \sim t$ mean that $s$ and $t$ denote the same number. Define a normal form function for $\sim$ by recursion on the term, prove its two conditions, and prove that its normal forms are exactly the numerals.

### Notes and history

Normal forms are a basic method of computer algebra and of the theory of rewriting. In a rewriting system that terminates and is confluent, the normal form of a term is the end of every chain of rewrites, and the conditions of the first definition hold. The tactics of Mathlib do not prove such properties in Lean. They produce a proof of $t = N(t)$ for each use, and the kernel checks this proof, so a fault in the normalizer can make a tactic fail but cannot make it prove a false statement. The normalization of the arguments of atoms makes the normal form depend on the whole term, and so extends a normalizer for one theory, such as commutative rings, to terms that mix it with other functions.

### Reference

<?reference?>

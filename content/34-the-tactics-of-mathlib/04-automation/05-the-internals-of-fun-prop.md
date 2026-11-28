---
title: The internals of fun_prop
kind: api
modules:
  - Mathlib.Tactic.FunProp
  - Mathlib.Tactic.FunProp.Attr
  - Mathlib.Tactic.FunProp.Decl
  - Mathlib.Tactic.FunProp.Types
  - Mathlib.Tactic.FunProp.Theorems
  - Mathlib.Tactic.FunProp.FunctionData
  - Mathlib.Tactic.FunProp.Mor
  - Mathlib.Tactic.FunProp.ToBatteries
  - Mathlib.Tactic.FunProp.Elab
explains:
  E2: [Mathlib.Meta.FunProp.LambdaTheoremArgs, Mathlib.Meta.FunProp.TheoremForm, Mathlib.Meta.FunProp.Theorem, Mathlib.Meta.FunProp.getTheoremFromConst, Mathlib.Meta.FunProp.FunctionData, Mathlib.Meta.FunProp.FunctionData.decomposition, Mathlib.Meta.FunProp.Config, Mathlib.Meta.FunProp.Mor.isCoeFun]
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

## The internals of fun_prop

### Overview

Section 2 of this chapter shows how to call `fun_prop` and why its decomposition of a function is correct. This section opens the modules behind the tactic. It describes how a predicate becomes a function property, the four kinds of theorems that the attribute `fun_prop` accepts, the normal form that the tactic gives to a function, and the treatment of bundled morphisms. The main loop itself, `Mathlib.Meta.FunProp.funProp`, is in the module `Mathlib.Tactic.FunProp.Core` and is described in Section 2.

A reader needs this material to state a new lemma in a form that `fun_prop` can use, to add a new function property, and to read the trace of a failure.

### The library around it

#### Function properties

A function property is a predicate on functions, such as `Continuous` or `Measurable`. When the attribute `fun_prop` is put on a definition whose type ends in `Prop`, the definition becomes a function property. The function `Mathlib.Meta.FunProp.addFunPropDecl` records it as a `Mathlib.Meta.FunProp.FunPropDecl`, in the extension `Mathlib.Meta.FunProp.funPropDeclsExt`. The record holds the name, a key for a discrimination tree, and the index of the argument that is the function. For `@Continuous α β _ _ f` this index is 4. The function `Mathlib.Meta.FunProp.getFunProp?` takes a goal and finds its function property and its function, and `Mathlib.Meta.FunProp.isFunPropGoal` tests whether a goal has this form.

When the attribute is put on a theorem, the function `Mathlib.Meta.FunProp.addTheorem` records it. The module `Mathlib.Tactic.FunProp.Attr` holds the attribute, and it chooses between the two cases by the type of the declaration. It has no public declarations.

#### Four kinds of theorems

The function `Mathlib.Meta.FunProp.getTheoremFromConst` reads the statement of a tagged theorem and returns a `Mathlib.Meta.FunProp.Theorem`. This type has four constructors.

1. A lambda theorem (`lam`) is about a basic term of the lambda calculus. The type `Mathlib.Meta.FunProp.LambdaTheoremArgs` lists the five cases: `id` for $x \mapsto x$, `const` for $x \mapsto y$, `apply` for $f \mapsto f(a)$, `comp` for $x \mapsto f(g(x))$, and `pi` for $x \mapsto (a \mapsto f(x, a))$. The function `Mathlib.Meta.FunProp.detectLambdaTheoremArgs` finds the case from the form of the function in the conclusion. For `comp`, it also records which hypotheses are about $f$ and $g$.
2. A function theorem (`function`) is about one function, a constant or a free variable, such as `HAdd.hAdd`. It is a `Mathlib.Meta.FunProp.FunctionTheorem`, with the indices of the arguments that it is about.
3. A morphism theorem (`mor`) is about the coercion of a bundled morphism to a function, such as `DFunLike.coe`.
4. A transition theorem (`transition`) derives one property from another, such as continuity from differentiability. Its conclusion is $P(f)$ for a free variable $f$.

Lambda theorems are kept in a map from a pair (property, `Mathlib.Meta.FunProp.LambdaTheoremType`) to a list, in `Mathlib.Meta.FunProp.lambdaTheoremsExt`. Function theorems are kept in a map from the name of the function to the name of the property, in `Mathlib.Meta.FunProp.functionTheoremsExt`. Morphism and transition theorems are kept in discrimination trees, as values of `Mathlib.Meta.FunProp.GeneralTheorems`, in `Mathlib.Meta.FunProp.morTheoremsExt` and `Mathlib.Meta.FunProp.transitionTheoremsExt`.

#### Uncurried and compositional form

A function theorem can have two forms, given by `Mathlib.Meta.FunProp.TheoremForm`. The uncurried form states the property of the function on the product of its arguments:

$$\mathrm{Continuous}\,\big((x, y) \mapsto x + y\big).$$

The compositional form states it for compositions with arbitrary functions:

$$\mathrm{Continuous}\, f \to \mathrm{Continuous}\, g \to \mathrm{Continuous}\,\big(x \mapsto f(x) + g(x)\big).$$

The two forms are equivalent in the presence of the lambda theorems and the rules for pairs. From the uncurried form, the compositional form follows by composition with $x \mapsto (f(x), g(x))$, which is continuous by the rule for `Prod.mk`. Conversely, the uncurried form is the compositional form with $f = \mathrm{fst}$ and $g = \mathrm{snd}$. So a user can state either form. The rule for `Prod.mk` itself must be in compositional form, since the tactic uses it to build the pairs.

A theorem needs only the largest set of arguments. If addition is continuous in both arguments, then the continuity in the first argument alone follows by the constant and pair rules: $x \mapsto x + c$ is the composition of $(u, v) \mapsto u + v$ with $x \mapsto (x, c)$. The function `Mathlib.Meta.FunProp.DecompositionResult.toTheoremForm` gives the form from the result of a decomposition.

#### The normal form of a function

The structure `Mathlib.Meta.FunProp.FunctionData` stores a function $x \mapsto f(y_1, \ldots, y_n)$ in parts: the head $f$, the arguments $y_i$, the variable $x$, and the indices of the arguments that contain $x$ (`Mathlib.Meta.FunProp.FunctionData.mainArgs`). The function `Mathlib.Meta.FunProp.getFunctionData` builds it. The function `Mathlib.Meta.FunProp.getFunctionData?` returns a `Mathlib.Meta.FunProp.MaybeFunctionData`, which is the data, or a `let` or a lambda body that the tactic must treat first.

The tests `Mathlib.Meta.FunProp.FunctionData.isIdentityFun` and `Mathlib.Meta.FunProp.FunctionData.isConstantFun` detect the two base cases. The main step is `Mathlib.Meta.FunProp.FunctionData.decomposition`. It writes the function as a composition $F \circ G$ of two simpler functions, and returns a `Mathlib.Meta.FunProp.DecompositionResult`: `comp f g` on success, `uncurried` when the function is already in the form of a function theorem, or `failed`. If the head $f$ itself contains $x$, the function `Mathlib.Meta.FunProp.FunctionData.peeloffArgDecomposition` removes the last argument instead:

$$x \mapsto f(y_1, \ldots, y_n) \;=\; (g \mapsto g(y_n)) \circ (x \mapsto f(y_1, \ldots, y_{n-1})).$$

The step needs that $y_n$ does not contain $x$, and it fails otherwise. The function `Mathlib.Meta.FunProp.FunctionData.decompositionOverArgs` decomposes over a chosen set of arguments, to match a function theorem with fewer arguments.

The module `Mathlib.Tactic.FunProp.ToBatteries` holds the helpers for these steps. The function `Mathlib.Meta.FunProp.mkProdElem` builds a tuple, `Mathlib.Meta.FunProp.mkProdProj` builds a projection, and `Mathlib.Meta.FunProp.mkUncurryFun` uncurries a function of $n$ arguments. The function `Lean.Expr.swapBVars` swaps two bound variables, and `Mathlib.Meta.FunProp.betaThroughLet` applies arguments to a function through `let` binders.

#### Bundled morphisms

For a bundled morphism $f$, the term $f(x)$ is `DFunLike.coe f x`, so the syntactic head is the coercion. The module `Mathlib.Tactic.FunProp.Mor` changes the notion of head. The test `Mathlib.Meta.FunProp.Mor.isCoeFun` decides whether a term is a coercion to functions. It accepts each coercion registered with the type `coeFun`, not only `DFunLike.coe`. The function `Mathlib.Meta.FunProp.Mor.withApp` splits a term into its head and its arguments, where each argument of type `Mathlib.Meta.FunProp.Mor.Arg` keeps its coercion. So in `coe (f a) b` the head is $f$, with the arguments $a$ and $b$. The type `Mathlib.Meta.FunProp.MorApplication` tells whether a morphism is applied to too few, the exact number, or too many arguments, and `Mathlib.Meta.FunProp.FunctionData.isMorApplication` computes it.

#### Configuration and state

The structure `Mathlib.Meta.FunProp.Config` has two fields. `Mathlib.Meta.FunProp.Config.maxSteps`, 100000 by default, bounds the number of steps. `Mathlib.Meta.FunProp.Config.maxTransitionDepth`, 1 by default, bounds the number of transition theorems in a chain. The default expects the transition theorems to be closed under composition: a direct theorem from smoothness to continuity, not two steps through differentiability. With the value 0, the tactic uses no transition theorems and fails fast, which helps when `fun_prop` is a discharger of `simp`.

The tactic runs in the monad `Mathlib.Meta.FunProp.FunPropM`. Its `Mathlib.Meta.FunProp.Context` holds the configuration, the constants to unfold and the discharger. The constants unfolded by default are listed in `Mathlib.Meta.FunProp.defaultNamesToUnfold`: `id`, `Function.comp`, `Function.const` and two forms of uncurrying. Its `Mathlib.Meta.FunProp.State` holds a cache of results, a cache of failures, the count of steps and the messages. A transition theorem is applied only to a function that has no nontrivial decomposition. A function that has a decomposition is first split, and the parts are proved one by one.

#### The syntax

The module `Mathlib.Tactic.FunProp.Elab` holds the syntax `fun_prop`, with an optional configuration, discharger and list of constants to unfold, and its elaborator `Mathlib.Meta.FunProp.funPropTac`. With no discharger, the tactic tries `assumption` with reducible transparency and then `infer_param`. With a discharger `tac`, it tries these two first and then `tac`. The function `Mathlib.Meta.FunProp.tacticToDischarge` turns a tactic into a discharger. The command `#print_fun_prop_theorems HAdd.hAdd Continuous` lists the theorems for one function and one property, with their argument indices and priorities. The module `Mathlib.Tactic.FunProp` imports the parts and holds the long documentation of the tactic. It has no declarations.

#### Common errors

1. `fun_prop` fails with the message "No theorems found" for some function. No theorem with the attribute `fun_prop` covers that function and property. Import the module that has the theorem, or tag a new one. Check the form that the attribute detects with `set_option Meta.Tactic.fun_prop.attr true`.
2. A new function property has only an identity and a composition theorem, and `fun_prop` fails on a function of two variables. The tactic needs the rules for `Prod.mk`, `Prod.fst` and `Prod.snd` to build and split pairs. Add them, with the rule for `Prod.mk` in compositional form.
3. `fun_prop` is slow and reaches `maxSteps`. A chain of transition theorems explores many paths. Set `maxTransitionDepth := 0` if no transition is needed, or add a direct function theorem for the property.

### Exercises

1. (A) Give the constructor of `Mathlib.Meta.FunProp.LambdaTheoremArgs` for each of `continuous_id`, `continuous_const` and `Continuous.comp`.
2. (A) Write the uncurried form and the compositional form of the continuity of multiplication, as in `Mathlib.Meta.FunProp.TheoremForm`.
3. (B) Prove that the compositional form of a function theorem for a function of two arguments follows from the uncurried form, the composition theorem and the rule for pairs.
4. (B) Give the result of `Mathlib.Meta.FunProp.FunctionData.decomposition` on $x \mapsto \sin(x) + x^2$, as a composition $F \circ G$ with $G(x) = (\sin x, x^2)$.
5. (C) Let $P(f)$ mean that $f : \mathbb{R} \to \mathbb{R}$ is a polynomial function of degree at most 2. Show that $P$ has an identity theorem and a constant theorem but that the composition rule fails for $P$: give $f$ and $g$ with $P(f)$ and $P(g)$ but not $P(f \circ g)$.

### Reference

<?reference?>

---
title: The widgets
kind: api
modules:
  - Mathlib.Tactic.Widget.Calc
  - Mathlib.Tactic.Widget.CommDiag
  - Mathlib.Tactic.Widget.CongrM
  - Mathlib.Tactic.Widget.Conv
  - Mathlib.Tactic.Widget.GCongr
  - Mathlib.Tactic.Widget.LibraryRewrite
  - Mathlib.Tactic.Widget.SelectInsertParamsClass
  - Mathlib.Tactic.Widget.SelectPanelUtils
  - Mathlib.Tactic.Widget.StringDiagram
explains:
  E2: [SelectInsertParams, SelectInsertParamsClass, mkSelectionPanelRPC, CalcParams, Mathlib.Tactic.Conv.Path, Mathlib.Tactic.LibraryRewrite.Rewrite, Mathlib.Tactic.LibraryRewrite.getImportRewrites, Mathlib.Tactic.Widget.commutativeSquarePresenter, Mathlib.Tactic.Widget.StringDiagram.Node, Mathlib.Tactic.Widget.StringDiagram.mkStringDiagram]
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

## The widgets

### Overview

The infoview of the editor shows the goal of a proof. A widget adds a panel to the infoview that reacts to the mouse. In Mathlib, the widgets have two uses. Some write tactics: the user selects a subterm of the goal with a shift-click, and the panel gives a link that inserts a `conv`, `congrm`, `gcongr`, `calc` or `rw` step in the file. Others draw pictures: a commutative square, a commutative triangle, or the string diagram of a morphism in a monoidal category.

This section explains how to start each widget, what it writes, and the common machinery under them. The widgets need an editor that shows the infoview, such as the Lean extension of VS Code. A widget does not change the proof by itself: it only writes text into the file, and the usual tactic then checks the step.

### The library around it

#### Tactics that write tactics

| Tactic | The panel writes |
|---|---|
| `conv?` | a `conv` block with `enter` steps to the selected subterm |
| `congrm?` | a `congrm` pattern with `?_` at the selected subterms |
| `gcongr?` | a `gcongr` pattern with `?_` at the selected subterms |
| `calc?` | the first line of a `calc` block for the goal |
| `rw??` | a list of `rw` steps that apply to the selected subterm |

Each of these tactics leaves the goal as it is. The user puts the tactic in the proof, selects one or more subterms in the infoview with a shift-click, and clicks the link of the panel. The link replaces the tactic with the generated text. For example, on the goal `a + b * c ≤ a + b * d`, `gcongr?` with a selection of `c` and `d` writes `gcongr a + b * ?_`.

The tactic `conv?` must find the path from the root of the goal to the selected subterm. The type `Mathlib.Tactic.Conv.Path` stores this path. Its constructors step into an argument of an application, into the body of a binder, into the function, or into a type. The function `Mathlib.Tactic.Conv.Path.ofSubExprPos` computes the path from the position of the selection, and `Mathlib.Tactic.Conv.pathToStx` turns it into the arguments of `enter`. The step `enter [2, 1]` means the second explicit argument, and then the first explicit argument of this term.

The `calc` tactic itself also has a panel. In each step of a `calc` block, a selection of a subterm gives a link that inserts a new step after the current one, with the selected subterm replaced by a hole. The structure `CalcParams` records whether the step is the first and the indentation of the block, so that the new line has the correct form.

#### The selection machinery

| Lean name | Statement |
|---|---|
| `SelectInsertParams` | the position of the cursor, the goals, the selected positions and the range of text to replace |
| `SelectInsertParamsClass` | a class for structures that extend these parameters, with a handler for `deriving` |
| `mkSelectionPanelRPC` | builds the server method of a panel from a function that makes the text |
| `insertMetaVar` | replaces the subterm at a position with a metavariable |
| `String.renameMetaVar` | prints the metavariables of the result as `?_` |

The tactics `congrm?` and `gcongr?` use these functions directly. The text function receives the selected positions and the type of the goal. It replaces each selected subterm by a metavariable, prints the result, and returns the link text and the new text. The function `mkSelectionPanelRPC` adds the code for the case of no selection and for an error, and makes the panel. A new widget of this kind needs only the text function.

#### rw?? and the search for rewrites

The tactic `rw??` shows all the lemmas that can rewrite the selected subterm. It searches the lemmas of the imported modules with a discrimination tree, a tree of patterns that finds the lemmas whose left side, or right side, can match the subterm. Then it tries each candidate. The panel groups the results by the pattern of the lemma and sorts them: first the rewrites with fewer new goals, then the rewrites from left to right, then the shorter names and the shorter results. A click on a result inserts the `rw` step, with the occurrence in `nth_rw` form when the subterm appears more than once.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.LibraryRewrite.Rewrite` | one rewrite: the direction, the proof, the result and the new goals |
| `Mathlib.Tactic.LibraryRewrite.getImportRewrites` | the rewrites from the lemmas of the imported modules |
| `Mathlib.Tactic.LibraryRewrite.getModuleRewrites` | the rewrites from the lemmas of the current file |
| `Mathlib.Tactic.LibraryRewrite.getHypothesisRewrites` | the rewrites from the hypotheses of the context |
| `Mathlib.Tactic.LibraryRewrite.checkRewrite` | checks that one lemma applies and builds the rewrite |

The panel hides the rewrites that do not change the term, the rewrites that give the same result as another one, and the rewrites that leave metavariables in the result. The filter button of the panel shows them. The search does not support a subterm with bound variables yet. The command `#rw?? e` prints the same list for a term $e$ as a message, for tests.

#### Diagrams

The commutative diagrams are presenters: when the user selects a term of the form `f ≫ g = i ≫ h` in the infoview, the infoview offers to show it as a square. The presenter `Mathlib.Tactic.Widget.commutativeSquarePresenter` draws the square with the objects at the corners and the morphisms on the edges, and `Mathlib.Tactic.Widget.commutativeTrianglePresenter` draws a triangle for `f ≫ g = h`. The functions `Mathlib.Tactic.Widget.homComp?` and `Mathlib.Tactic.Widget.homType?` read the composition and the source and target of a morphism.

The string diagram widget draws a morphism of a monoidal category or of a bicategory. A string stands for an object, a node for a morphism, the tensor product puts strings side by side, and the composition puts nodes one above the other. For an equation, it draws the two sides. To use it in a proof, write `with_panel_widgets [Mathlib.Tactic.Widget.StringDiagram]` at the start of the proof. The command `#string_diagram MonoidalCategory.whisker_exchange` draws the diagram of a lemma.

The widget first puts each side in the normal form of the coherence tactics for monoidal categories, which Chapter 7 explains. Then it computes the nodes with their horizontal and vertical positions, and the strands between them. The type `Mathlib.Tactic.Widget.StringDiagram.Node` is a node, either a morphism or an identity, and `Mathlib.Tactic.Widget.StringDiagram.Strand` is a string between two nodes. The function `Mathlib.Tactic.Widget.StringDiagram.mkStringDiagram` writes the diagram for the Penrose program that draws it.

#### Common errors

1. A click on the panel of `gcongr?` gives a pattern that `gcongr` rejects. The selection had subterms that do not vary in the same way on the two sides. Select only the subterms that change, on one side of the relation.
2. `rw??` shows the message that the expression cannot be rewritten. The selection is in a binder, or no lemma matches. Use `conv?` to go under the binder first, or use `rw?` with a goal.
3. The string diagram widget shows nothing. The term is not a morphism of a monoidal category or of a bicategory, or the module of the category is not imported. Check the type of the term with `#check`.

### Exercises

1. (A) On the goal `(a + b) * c = (b + a) * c`, use `conv?` to go to `a + b`, and finish the proof with `rw [add_comm]` inside the `conv` block.
2. (A) On the goal `a + b * c ≤ a + b * d` with `h : c ≤ d` and `0 ≤ b`, use `gcongr?` to write the `gcongr` step.
3. (B) Use `calc?` on the goal `a * b ≤ c * d` with the hypotheses `a ≤ c`, `b ≤ d`, `0 ≤ b` and `0 ≤ c`, and add a step with the panel of `calc`.
4. (B) Use `rw??` on `x * 1` in a goal, and explain the order of the first three results.
5. (B) Write the `enter` path for the subterm `c` of the goal `f (a + g b c) = 0`.
6. (C) Use `#string_diagram` on a lemma about whiskering in a monoidal category, and explain the nodes and strings of the picture.

### Reference

<?reference?>

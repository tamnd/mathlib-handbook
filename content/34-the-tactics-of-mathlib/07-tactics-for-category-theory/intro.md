# Tactics for category theory

This chapter is about the tactics and the attributes of Mathlib for category theory. A proof in category theory is often a computation with composites of morphisms, and on paper it uses the associativity of composition and the coherence of the structural isomorphisms without a word. In Lean each of these steps is a term. The tools of this chapter make these steps automatic, so that a proof in Lean has the length of the proof on paper.

The first section is about the attributes `@[reassoc]`, `@[elementwise]`, `@[map]` and `@[to_app]`, which generate a new form of a lemma, and about the tactics `slice_lhs` and `slice_rhs`, the simproc `cancelIso` and the tactic `check_compositions`. It proves that each generated lemma is equivalent to the lemma that it comes from. The second section is about the tactics `monoidal` and `bicategory`, the operator `⊗≫` and the older tactic `coherence`. It explains the normal form of a morphism in a monoidal category and proves the theorem that closes the structural parts of the goal.

The chapter needs Chapters 1, 2 and 7 of Volume 24 for the definitions of categories, functors and monoidal categories, and Chapter 10 of that volume for bicategories.

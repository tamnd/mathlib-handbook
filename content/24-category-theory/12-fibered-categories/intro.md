# Fibered categories

A fibered category is a functor $p : \mathcal{X} \to \mathcal{S}$ in which objects over $S$ can be pulled back along each morphism $R \to S$ of the base. Sheaves, vector bundles and the codomain functor of a category with pullbacks are examples, and fibered categories are the setting of descent theory and of stacks. This chapter covers the API of fibered categories in Mathlib and of the Grothendieck construction, which builds a category over $C$ from a functor or a pseudofunctor on $C$.

Section 1 covers morphisms that lie over a morphism of the base, cartesian and strongly cartesian morphisms and their duals, prefibered and fibered categories with chosen pullbacks, and the two descriptions of the fibers. Section 2 covers categories over a base with their based functors and based natural transformations, the Grothendieck construction of a functor to `Cat`, and the proof that the contravariant Grothendieck construction of a pseudofunctor is a fibered category.

The chapter needs categories and functors from Chapters 1 and 2. Section 2 also uses the category of elements of Chapter 3 and the category over an object of Chapter 5, and it refers to bicategories and pseudofunctors from Chapter 10.

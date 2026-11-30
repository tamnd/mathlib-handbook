# Enumeration and partitions

Enumerative combinatorics counts finite structures exactly. A typical answer is a formula, a recursion or a generating function for the number of structures of size $n$. This chapter counts lattice paths and trees, partitions of integers, partitions of sets, and permutations with conditions on their cycles. Each count starts from a decomposition of a structure into smaller structures, and the decomposition gives a recursion.

Section 1 proves that the Catalan numbers $C_n = \binom{2n}{n}/(n + 1)$ count the Dyck words and the binary trees with $n$ nodes. It proves the closed form twice, by the telescoping sum of Mathlib and by the reflection argument, and it defines the Schröder numbers.

Section 2 studies partitions of integers. It proves the product formula for their generating functions, the theorem of Glaisher with the theorem of Euler on odd and distinct parts as a special case, by generating functions and by a bijection. It draws partitions as Young diagrams, defines the conjugate partition by the transpose, and proves the pentagonal number theorem of Euler by the involution of Franklin. It ends with semistandard Young tableaux.

Section 3 counts partitions of sets and permutations. It proves the recursions of the Stirling numbers of both kinds, of the Bell numbers and of the derangement numbers from the structures that they count. It proves the principle of inclusion and exclusion, the closed formula for the derangements and the limit $D(n)/n! \to 1/e$, and the principle of double counting.

Section 4 counts the compositions of an integer as ordered lists of blocks and defines the incidence algebra of a locally finite order, with its zeta and Möbius functions and the principle of Möbius inversion.

Section 5 proves that the finite products $\prod_{i \in s} (1 - X^{i+1})$ converge to the pentagonal series in the topology of coefficientwise convergence, and that the products $\prod_{i \in s} (1 - x^{i+1})$ converge to the value of the series for $\|x\| < 1$ in a complete normed ring.

Section 6 proves the principle of inclusion and exclusion for sums of weights in an abelian group, by a computation with indicator functions, and derives the totient formula of Euler. It defines the zeta and Möbius functions of a locally finite partial order, computes the Möbius function of the divisors and of the subsets, and shows that the number of derangements depends only on the size of the set.

Section 7 proves the facts on the rows, the columns and the size of a Young diagram that Section 2 uses: each row is an initial segment, the row lengths decrease, and the size is the sum of the row lengths and also the sum of the column lengths.

All sections need Volume 3, Chapters 3 and 6. Sections 2 and 5 also need formal power series from Volume 9, Chapter 7 and infinite products from Volume 14, Chapter 7. Section 5 also needs the summability criteria of Volume 14, Chapter 5, normed groups from Volume 16, Chapter 1 and the exponential function from Volume 15, Chapter 5. Section 3 also needs the cycles of permutations from Volume 5, Chapter 7 and the exponential series from Volume 15, Chapter 5. The level is a first undergraduate course in combinatorics, and the standard references are Stanley, *Enumerative Combinatorics*, and Andrews, *The Theory of Partitions*.

In Mathlib, the enumerative files often define a number by its recursion and prove the identities of the recursion, without a proof that the number counts the structures of its name. This is the case for the Stirling numbers and the Bell numbers. The sections of this chapter give the counting proofs on paper and say in each box what the library proves.

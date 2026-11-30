# Graphs with edge sets, digraphs, hypergraphs and designs

The simple graphs of Chapters 1 to 4 have no loops, no parallel edges and no names for their edges. This chapter describes the other incidence structures of the combinatorics library: graphs with an explicit edge set, directed graphs, hypergraphs, configurations of points and lines, incidence systems, tiles under a group action and valued constraint problems. Most of these modules are young and give definitions with a short API, so Sections 1 to 3 are reference sections.

Section 1 describes the type `Graph α β` of graphs with a vertex set, an edge set and an incidence relation, which allows loops and parallel edges. It treats the spanning, induced and closed subgraphs, the deletion of edges and vertices, the intersection of two graphs, the images under maps of vertices, the comparison with `SimpleGraph`, and the edge cuts, bridges and bonds.

Section 2 describes the digraphs, which are relations on a type and form a complete atomic Boolean algebra, and the two ways to forget the orientation of a digraph. It then describes the hypergraphs, with edges that are arbitrary subsets of the vertex set, and their isolated vertices, loops, trivial, complete and linear hypergraphs, and images.

Section 3 describes four small modules. It proves the counting theorems for configurations of points and lines and the count $n^2 + n + 1$ of the points of a finite projective plane of order $n$. It then describes incidence systems with indexed blocks, prototiles and placed tiles under a group action, and valued constraint satisfaction problems with the theorem that a Max-Cut cost function has no symmetric binary fractional polymorphism.

Section 4 studies the axioms of `Graph α β`. It proves that each edge has an unordered pair of ends, that the incidence relation fixes the graph, and the handshake lemma for finite graphs with loops and parallel edges. It then compares `Graph α β` with the loopless and simple graphs, the digraphs and their two graphs without orientation, and the hypergraphs.

Section 5 studies the spanning, induced and closed subgraphs, the deletion of edges and vertices, and the edge cuts and bonds, and proves that each finite edge cut is a disjoint union of bonds.

Section 6 proves that a finite nondegenerate configuration in which any two points are on a line has at least as many lines as points, and that any two of the conditions on lines, on points and on the equality of the counts imply the third.

All sections need finite sets from Volume 3, Chapter 3, and the simple graphs of Chapter 1. Section 4 also uses the big operators of Volume 3, Chapter 6. Section 5 also uses the minimal elements of Volume 4, Chapter 1. Section 6 uses the same sources as Section 3 for its proofs, and the double counting of Chapter 8. Section 1 also uses the connectivity of Chapter 2 and the lattices of Volume 4, Chapter 3. Section 3 uses finite types and big operators from Volume 3, Chapters 4 and 6, the theorem of Hall from Chapter 4, cosets and group actions from Volume 5, Chapters 4 and 6, and the set families of Chapter 7. The level is a first undergraduate course in combinatorics.

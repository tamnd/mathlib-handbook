---
title: The theorems of Stone and Weierstrass and of Arzelà and Ascoli
kind: theory
modules:
  - Mathlib.Topology.ContinuousMap.StoneWeierstrass
  - Mathlib.Topology.ContinuousMap.Weierstrass
  - Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
explains:
  E3: [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints, polynomialFunctions_closure_eq_top, BoundedContinuousFunction.arzela_ascoli]
  E1: auto
families: []
requires: [V04, V05, V13.C01, V13.C03, V13.C05, V13.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The theorems of Stone and Weierstrass and of Arzelà and Ascoli

### Overview

Let $X$ be a compact space. The continuous real functions on $X$ form a Banach space $C(X, \mathbb{R})$ with the supremum norm $\lVert f \rVert = \sup_x |f(x)|$ (Section 5 of this chapter). Two questions about this space come up again and again in analysis. Which subsets are dense, so that each continuous function is a uniform limit of simple functions? Which subsets are compact, so that each sequence has a uniformly convergent subsequence?

The theorem of Stone and Weierstrass answers the first question for subalgebras: a subalgebra is dense if it separates the points. The theorem of Weierstrass on polynomials is the special case $X = [a, b]$. The theorem of Arzelà and Ascoli answers the second question: a family of functions with values in a compact set has a compact closure if it is equicontinuous. This section proves the three theorems in full.

### Definitions

Let $X$ be a compact space. A subalgebra of $C(X, \mathbb{R})$ is a subset $A$ that contains the constant functions and is closed under sums, products and real multiples. A set $S$ of functions separates points if for all $x \ne y$ in $X$ some $f \in S$ has $f(x) \ne f(y)$. It separates points strongly if for all $x, y \in X$ and each function $v : X \to \mathbb{R}$, some $f \in S$ has $f(x) = v(x)$ and $f(y) = v(y)$. For $x = y$ the last condition says that $S$ takes each value at each point.

A set $A$ of functions $X \to Y$, for a metric space $Y$, is equicontinuous if for each $x \in X$ and $\varepsilon > 0$ there is a neighbourhood $U$ of $x$ with $d(f(y), f(x)) < \varepsilon$ for all $y \in U$ and all $f \in A$. The neighbourhood depends on $x$ and $\varepsilon$, and not on $f$. Chapter 7, Section 5 describes equicontinuity in uniform spaces.

### Theorems and proofs

#### The theorem of Stone and Weierstrass

**Theorem (Stone and Weierstrass).** Let $X$ be compact, and let $A$ be a subalgebra of $C(X, \mathbb{R})$ that separates points. Then $A$ is dense in $C(X, \mathbb{R})$.

::: mathlib
`ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints` · `Mathlib.Topology.ContinuousMap.StoneWeierstrass`

The statement for `A : Subalgebra ℝ C(X, ℝ)` with `[CompactSpace X]` and `A.SeparatesPoints`: the closure `A.topologicalClosure` is `⊤`. A `Subalgebra` contains the constants by definition. The space $X$ need not be Hausdorff in the statement. The $\varepsilon$ form is `ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints`.

<?decl ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints?>
:::

The idea of the proof is this. The closure $\bar A$ is again a subalgebra. It is also closed under $f \mapsto |f|$, since $|f| = \sqrt{f^2}$ and $\sqrt{t}$ is a uniform limit of polynomials on $[0, 1]$. So $\bar A$ is closed under maximum and minimum. A set of functions with these closure properties that separates points strongly is dense, by a compactness argument. The proof uses five lemmas.

**Lemma 1 (Square root).** There are real polynomials $p_n$ with $p_n(0) = 0$ and $p_n \to \sqrt{t}$ uniformly on $[0, 1]$.

*Proof.* Let $p_0 = 0$ and $p_{n+1}(t) = p_n(t) + \frac12 (t - p_n(t)^2)$. Each $p_n$ is a polynomial, and $p_n(0) = 0$ by induction. Fix $t \in [0, 1]$ and write $r = \sqrt{t} \in [0, 1]$. Show by induction that $0 \le p_n(t) \le r$. For $n = 0$ this is clear. Suppose it holds for $n$. Then $t - p_n(t)^2 \ge 0$, so $p_{n+1}(t) \ge p_n(t) \ge 0$. Also

$$r - p_{n+1}(t) = (r - p_n(t)) - \tfrac12 (r - p_n(t))(r + p_n(t)) = (r - p_n(t)) \big(1 - \tfrac12 (r + p_n(t))\big),$$

and both factors are $\ge 0$, since $r + p_n(t) \le 2r \le 2$. So $p_{n+1}(t) \le r$.

So $(p_n(t))$ is increasing and bounded by $r$, and it converges to some $L \in [0, r]$. Let $n \to \infty$ in the recursion: $L = L + \frac12 (t - L^2)$, so $L^2 = t$ and $L = r$, since $L \ge 0$. So $p_n \to \sqrt{t}$ pointwise on $[0, 1]$. The functions $p_n$ are continuous and increase, the limit $\sqrt{t}$ is continuous, and $[0, 1]$ is compact. By the theorem of Dini of Chapter 7, Section 6, the convergence is uniform. $\square$

**Lemma 2 (Absolute value).** Let $B$ be a subalgebra of $C(X, \mathbb{R})$ and $f \in B$. Then $|f| \in \bar B$.

*Proof.* If $\lVert f \rVert = 0$, then $|f| = 0 \in B$. Otherwise let $c = \lVert f \rVert > 0$ and $u = f^2 / c^2$. Then $u \in B$, with values in $[0, 1]$, and $\sqrt{u} = |f| / c$. Let $p_n$ be the polynomials of Lemma 1. Each $c \, p_n(u)$ is in $B$, since $B$ is closed under sums, products and multiples. For each $x$,

$$\big| c \, p_n(u(x)) - |f(x)| \big| = c \, \big| p_n(u(x)) - \sqrt{u(x)} \big| \le c \sup_{t \in [0, 1]} |p_n(t) - \sqrt{t}|.$$

The right side tends to $0$ by Lemma 1. So $c \, p_n(u) \to |f|$ uniformly, and $|f| \in \bar B$. $\square$

**Lemma 3 (The closure).** If $A$ is a subalgebra, then $\bar A$ is a subalgebra, and $\max(f, g)$ and $\min(f, g)$ are in $\bar A$ for $f, g \in \bar A$.

*Proof.* Let $f, g \in \bar A$, with $f_n \to f$ and $g_n \to g$ uniformly for some $f_n, g_n \in A$. Then $f_n + g_n \to f + g$ and $c f_n \to c f$. For the product, $\lVert f_n g_n - f g \rVert \le \lVert f_n \rVert \lVert g_n - g \rVert + \lVert g \rVert \lVert f_n - f \rVert$, and $\lVert f_n \rVert$ is bounded, so $f_n g_n \to f g$. So $\bar A$ is a subalgebra. By Lemma 2 applied to $B = \bar A$, $|h| \in \bar{\bar A} = \bar A$ for each $h \in \bar A$. Then $\max(f, g) = \frac12 (f + g + |f - g|)$ and $\min(f, g) = \frac12 (f + g - |f - g|)$ are in $\bar A$. $\square$

**Lemma 4 (Strong separation).** If $A$ is a subalgebra that separates points, then $A$ separates points strongly.

*Proof.* Let $x, y \in X$ and $v : X \to \mathbb{R}$. If $x = y$, the constant function $v(x)$ is in $A$. If $x \ne y$, choose $g \in A$ with $g(x) \ne g(y)$, and let

$$h = v(x) + \big(v(y) - v(x)\big) \frac{g - g(x)}{g(y) - g(x)}.$$

Here $g(x)$ and $g(y)$ are numbers, so $h$ is a constant plus a multiple of $g$, and $h \in A$. Then $h(x) = v(x)$ and $h(y) = v(y)$. $\square$

**Lemma 5 (Lattices).** Let $X$ be compact, and let $L \subseteq C(X, \mathbb{R})$ be a set that is not empty, is closed under maximum and minimum, and separates points strongly. Then $L$ is dense in $C(X, \mathbb{R})$.

*Proof.* If $X$ is empty, then $C(X, \mathbb{R})$ has only one element, so $L$, which is not empty, is all of it. Suppose $X$ is not empty. Let $f \in C(X, \mathbb{R})$ and $\varepsilon > 0$. For each $x, y \in X$, choose $h_{xy} \in L$ with $h_{xy}(x) = f(x)$ and $h_{xy}(y) = f(y)$.

Fix $x$. For each $y$, the set $U_y = \{z : h_{xy}(z) > f(z) - \varepsilon\}$ is open, since $h_{xy} - f$ is continuous, and it contains $y$. These sets cover $X$, so finitely many of them, $U_{y_1}, \dots, U_{y_k}$, cover $X$. Let $h_x = \max(h_{x y_1}, \dots, h_{x y_k}) \in L$. Each $z$ is in some $U_{y_j}$, so $h_x(z) \ge h_{x y_j}(z) > f(z) - \varepsilon$. Also $h_x(x) = f(x)$, since each $h_{x y_j}(x) = f(x)$.

Now for each $x$, the set $V_x = \{z : h_x(z) < f(z) + \varepsilon\}$ is open and contains $x$. Finitely many of them, $V_{x_1}, \dots, V_{x_m}$, cover $X$. Let $h = \min(h_{x_1}, \dots, h_{x_m}) \in L$. Each $z$ is in some $V_{x_i}$, so $h(z) \le h_{x_i}(z) < f(z) + \varepsilon$. Each $h_{x_i}(z) > f(z) - \varepsilon$, so $h(z) > f(z) - \varepsilon$. So $|h(z) - f(z)| < \varepsilon$ for all $z$, and $\lVert h - f \rVert \le \varepsilon$. So $f \in \bar L$. $\square$

*Proof of the theorem.* By Lemma 3, $\bar A$ is a subalgebra closed under maximum and minimum. It contains $0$, so it is not empty. It contains $A$, so it separates points, and by Lemma 4 it separates points strongly. By Lemma 5, $\bar A$ is dense. It is closed, so $\bar A = C(X, \mathbb{R})$. $\square$

Each hypothesis is needed. The counterexamples below remove the separation of points and the compactness.

#### The theorem of Weierstrass

**Theorem (Weierstrass).** Let $a, b \in \mathbb{R}$. The polynomial functions are dense in $C([a, b], \mathbb{R})$: for each continuous $f : [a, b] \to \mathbb{R}$ and $\varepsilon > 0$, there is a real polynomial $p$ with $|f(t) - p(t)| < \varepsilon$ for all $t \in [a, b]$.

*Proof.* If $a > b$, the interval is empty and there is nothing to prove. Otherwise $[a, b]$ is compact, by the theorem of Heine and Borel of Chapter 5, Section 3. The restrictions to $[a, b]$ of the real polynomials form a subalgebra $P$ of $C([a, b], \mathbb{R})$: the constants are polynomials, and sums, products and multiples of polynomials are polynomials. The polynomial $t$ separates points, since $s \ne t$ gives different values. By the theorem of Stone and Weierstrass, $P$ is dense. Density in the supremum norm is the $\varepsilon$ statement. $\square$

::: mathlib
`polynomialFunctions_closure_eq_top` · `Mathlib.Topology.ContinuousMap.Weierstrass`

The statement `(polynomialFunctions (Set.Icc a b)).topologicalClosure = ⊤` for all real `a` and `b`. The library does not deduce it from the theorem of Stone and Weierstrass. It proves the case $[0, 1]$, `polynomialFunctions_closure_eq_top'`, with the Bernstein polynomials `bernsteinApproximation`, and moves to $[a, b]$ by an affine map. The $\varepsilon$ form is `exists_polynomial_near_continuousMap`.

<?decl polynomialFunctions_closure_eq_top?>
:::

#### The theorem of Arzelà and Ascoli

**Theorem (Arzelà and Ascoli).** Let $X$ be a compact space, $Y$ a metric space and $s \subseteq Y$ a compact set. Let $A$ be a set of bounded continuous functions $X \to Y$ with values in $s$, and suppose that $A$ is equicontinuous. Then the closure of $A$ in $X \to^b Y$ is compact.

::: mathlib
`BoundedContinuousFunction.arzela_ascoli` · `Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli`

The statement for `A : Set (α →ᵇ β)` with `[CompactSpace α]`, a pseudometric space `β` with `[T2Space β]`, a compact `s`, the hypothesis `∀ f x, f ∈ A → f x ∈ s`, and `Equicontinuous` for the functions of `A`. The conclusion is `IsCompact (closure A)`. The form `BoundedContinuousFunction.arzela_ascoli₂` gives the compactness of `A` for a closed `A`.

<?decl BoundedContinuousFunction.arzela_ascoli?>
:::

The idea of the proof is this. The space $X \to^b Y$ is a metric space, so a set in it is compact if and only if it is complete and totally bounded, by the theorem on compact metric spaces of Chapter 5, Section 3. Completeness comes from the compactness of $s$. Total boundedness comes from the two compactness hypotheses together: equicontinuity and the compactness of $X$ reduce each function to its values at finitely many points, and the compactness of $s$ reduces these values to finitely many choices.

**Lemma 6 (Total boundedness).** For each $\varepsilon > 0$, $A$ is covered by finitely many sets of diameter at most $4\varepsilon$.

*Proof.* For each $x \in X$, equicontinuity gives an open neighbourhood $U_x$ of $x$ with $d(f(y), f(x)) < \varepsilon$ for all $y \in U_x$ and $f \in A$. The space $X$ is compact, so $X = U_{x_1} \cup \dots \cup U_{x_k}$ for some points $x_1, \dots, x_k$. The set $s$ is compact, so it is totally bounded: $s \subseteq B(c_1, \varepsilon) \cup \dots \cup B(c_m, \varepsilon)$ for some points $c_j$.

For each map $\varphi : \{1, \dots, k\} \to \{1, \dots, m\}$, let $A_\varphi = \{f \in A : d(f(x_i), c_{\varphi(i)}) < \varepsilon \text{ for each } i\}$. There are $m^k$ such maps. Each $f \in A$ is in some $A_\varphi$: since $f(x_i) \in s$, choose $\varphi(i)$ with $f(x_i) \in B(c_{\varphi(i)}, \varepsilon)$.

Let $f, g \in A_\varphi$ and $y \in X$. Choose $i$ with $y \in U_{x_i}$, and let $c = c_{\varphi(i)}$. Then

$$d(f(y), g(y)) \le d(f(y), f(x_i)) + d(f(x_i), c) + d(c, g(x_i)) + d(g(x_i), g(y)) < 4\varepsilon.$$

So $d(f, g) = \sup_y d(f(y), g(y)) \le 4\varepsilon$. $\square$

**Lemma 7 (Completeness).** The closure $\bar A$ is complete.

*Proof.* First, each $g \in \bar A$ has values in $s$. Indeed, for each $x$ the evaluation $g \mapsto g(x)$ is continuous on $X \to^b Y$, since $d(g(x), h(x)) \le d(g, h)$. The set $s$ is closed, since it is compact in a metric space. So the set of functions with values in $s$ is an intersection of closed sets, and it contains $A$, so it contains $\bar A$.

Let $(g_n)$ be a Cauchy sequence in $\bar A$. For each $x$, $(g_n(x))$ is a Cauchy sequence in $s$. The set $s$ is compact, so it is complete (Chapter 5, Section 3), and $g_n(x)$ converges to some $g(x) \in s$. Steps 2 to 4 of the proof of completeness in Section 5 of this chapter apply with no change: $g_n \to g$ uniformly, $g$ is continuous by the theorem on uniform approximation of Chapter 7, Section 6, $g$ is bounded since its values are in the bounded set $s$, and $g_n \to g$ in $X \to^b Y$. Since $\bar A$ is closed, $g \in \bar A$. $\square$

*Proof of the theorem.* Let $\varepsilon > 0$. By Lemma 6, $A \subseteq A_{\varphi_1} \cup \dots \cup A_{\varphi_r}$ with each $A_{\varphi_j}$ of diameter at most $4 \varepsilon$. Drop the empty sets, and choose $f_j \in A_{\varphi_j}$. Then $A$ is in the union of the closed balls $\bar B(f_j, 4\varepsilon)$. A finite union of closed sets is closed, so $\bar A$ is in this union too, and so in the union of the open balls $B(f_j, 5\varepsilon)$. So $\bar A$ is totally bounded. By Lemma 7 it is complete. By the theorem on compact metric spaces of Chapter 5, Section 3, $\bar A$ is compact. $\square$

Each hypothesis is needed. The last two counterexamples below remove the equicontinuity and the compact set $s$.

### Examples

**Example (Even polynomials on $[0, 1]$).** The polynomials in $t^2$ form a subalgebra of $C([0, 1], \mathbb{R})$. It separates points, since $t \mapsto t^2$ is injective on $[0, 1]$. So it is dense, and the function $t$ itself is a uniform limit of polynomials in $t^2$ on $[0, 1]$.

**Counterexample (Separation of points is needed).** On $[-1, 1]$, the polynomials in $t^2$ form a subalgebra $A$ that does not separate $1$ and $-1$. Each $g \in A$ is even, and so is each uniform limit of such functions. The function $f(t) = t$ is not in $\bar A$: for each even $g$, $|g(1) - 1|$ and $|g(-1) + 1| = |g(1) + 1|$ cannot both be less than $1$, since their sum is at least $2$. So $\lVert g - f \rVert \ge 1$.

**Example (The absolute value).** On $[-1, 1]$, the polynomials $q_n(t) = p_n(t^2)$, with $p_n$ from Lemma 1, satisfy $|q_n(t) - |t|| = |p_n(t^2) - \sqrt{t^2}| \le \sup_{u \in [0, 1]} |p_n(u) - \sqrt{u}|$. So $q_n \to |t|$ uniformly. The first terms are $q_1(t) = t^2/2$ and $q_2(t) = t^2 - t^4/8$. This is an explicit case of the theorem of Weierstrass.

**Counterexample (Compactness is needed).** On $\mathbb{R}$, the function $\sin$ is bounded and continuous, and it is not a uniform limit of polynomials. Suppose that $p$ is a polynomial with $|p(t) - \sin t| < 1$ for all $t$. Then $|p| < 2$ on $\mathbb{R}$, so $p$ is bounded, and a bounded polynomial is constant, $p = c$. Then $|1 - c| < 1$ at $t = \pi/2$ and $|-1 - c| < 1$ at $t = -\pi/2$, so $c > 0$ and $c < 0$. This is impossible.

**Example (Lipschitz functions).** Let $A$ be the set of functions $f : [0, 1] \to [0, 1]$ with $|f(x) - f(y)| \le |x - y|$. It is equicontinuous: for $\varepsilon > 0$, the neighbourhood $U = (x - \varepsilon, x + \varepsilon)$ works for all $f \in A$. Its values are in the compact set $[0, 1]$. By the theorem of Arzelà and Ascoli, $\bar A$ is compact. The set $A$ is closed, since a uniform limit of functions with the two properties has them too. So $A$ is compact, and each sequence in $A$ has a uniformly convergent subsequence (Chapter 5, Section 3).

**Counterexample (Equicontinuity is needed).** Let $f_n(t) = t^n$ on $[0, 1]$, with values in $[0, 1]$. If $\{f_n\}$ had a compact closure, some subsequence would converge uniformly (Chapter 5, Section 3) to a continuous $g$. Then $g$ would be the pointwise limit, which is $0$ on $[0, 1)$ and $1$ at $1$, and this function is not continuous. So the closure is not compact. The family is not equicontinuous at $1$: for each neighbourhood of $1$ and each $n$, there are points $t$ in it with $t^n < 1/2$.

**Counterexample (Values in a compact set are needed).** The constant functions $f_n = n$ on $[0, 1]$ form an equicontinuous family, since each function is constant. But $d(f_n, f_m) = |n - m| \ge 1$ for $n \ne m$, so no subsequence converges, and the closure is not compact. The values are not in a compact set.

### The library around it

The theorem of Stone and Weierstrass is in `Mathlib.Topology.ContinuousMap.StoneWeierstrass`, with the steps of the proof as lemmas: `ContinuousMap.abs_mem_subalgebra_closure` (Lemma 2), `ContinuousMap.sup_mem_subalgebra_closure` (Lemma 3), and `ContinuousMap.sublattice_closure_eq_top` (Lemma 5). Lemma 4 is `Subalgebra.SeparatesPoints.strongly`. The complex form `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints` needs a star subalgebra. Section 2 of this chapter describes these results and the algebraic structure of $C(X, \mathbb{R})$.

The theorem of Weierstrass is in `Mathlib.Topology.ContinuousMap.Weierstrass`, and the subalgebra `polynomialFunctions` and `polynomialFunctions_separatesPoints` are in `Mathlib.Topology.ContinuousMap.Polynomial`.

The theorem of Arzelà and Ascoli for bounded continuous functions is in `Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli`. A form for uniform spaces and the compact-open topology is `ArzelaAscoli.isCompact_of_equicontinuous`, in `Mathlib.Topology.UniformSpace.Ascoli`, described in Chapter 7, Section 5. Section 3 of this chapter describes the space of bounded continuous functions.

The reference table at the end of the section lists the declarations of the modules.

### Exercises

1. (A) Show that the trigonometric polynomials $\sum_{k \le n} (a_k \cos k t + b_k \sin k t)$ form a subalgebra of $C([0, \pi], \mathbb{R})$ that separates points. (Use $\cos t$, which is injective on $[0, \pi]$.)
2. (A) Compute $p_1$ and $p_2$ in Lemma 1. Then show that $1 - p_n(1) = 2^{1 - 2^n}$ for $n \ge 1$. (Show that $1 - p_{n+1}(1) = \frac12 (1 - p_n(1))^2$.)
3. (B) Let $X$ be compact Hausdorff. Show that the continuous functions $f : X \times X \to \mathbb{R}$ of the form $\sum_{i \le n} g_i(x) h_i(y)$, with $g_i, h_i \in C(X, \mathbb{R})$, are dense in $C(X \times X, \mathbb{R})$. (Use the lemma of Urysohn of Chapter 8 for the separation of points.)
4. (B) Let $f \in C([0, 1], \mathbb{R})$ with $\int_0^1 f(t) t^n \, dt = 0$ for all $n \ge 0$. Show that $f = 0$. (Approximate $f$ by polynomials, and use the integral of $f^2$, a fact of analysis outside this volume.)
5. (B) Show that the set of $f \in C([0, 1], \mathbb{R})$ with $|f(0)| \le 1$ and $|f(x) - f(y)| \le |x - y|^{1/2}$ for all $x, y$ is compact.
6. (B) Prove the converse of the theorem of Arzelà and Ascoli for $Y = \mathbb{R}$: if a set $A \subseteq C(X, \mathbb{R})$ has a compact closure, then $A$ is equicontinuous and its values lie in a bounded interval.
7. (C) Let $X$ be compact and $A \subseteq C(X, \mathbb{R})$ a set closed under sums, products and real multiples that separates points, but does not contain the constant function $1$. Show that either $A$ is dense, or there is a point $x_0$ with $\bar A = \{f : f(x_0) = 0\}$.

### Notes and history

The theorem of Weierstrass is the base case of the subject, and the theorem of Stone extends it from intervals to compact spaces. The textbooks give two kinds of proofs of the theorem of Weierstrass: by an explicit sequence of polynomials, such as the Bernstein polynomials of the library, and by the lattice argument of this section. The theorem of Arzelà and Ascoli carries the names of the two mathematicians in the textbooks. Standard references are Rudin, *Principles of mathematical analysis*, Chapter 7, and Dieudonné, *Foundations of modern analysis*, Chapter 7.

### Reference

<?reference?>

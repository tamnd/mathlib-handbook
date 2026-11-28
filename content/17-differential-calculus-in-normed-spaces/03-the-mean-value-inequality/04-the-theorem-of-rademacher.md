---
title: The theorem of Rademacher
kind: theory
modules:
  - Mathlib.Analysis.Calculus.Rademacher
explains:
  E3: [LipschitzOnWith.ae_differentiableWithinAt]
  E2: []
  E1: auto
families: []
requires: [V15.C03, V17.C01, V17.C02, V18]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The theorem of Rademacher

### Overview

A Lipschitz map need not be differentiable everywhere: the norm fails at $0$, and a sum of shifted absolute values fails on a dense set. The theorem of Rademacher says that the failures form a null set when the spaces are finite-dimensional. This section proves the theorem in the local form of Mathlib: a map that is Lipschitz on a measurable set $s$ is differentiable within $s$ at almost every point of $s$. Section 3 states the theorem and names the lemmas of the library. Here each step has a proof.

The proof follows the library. It reduces to a real function on $\mathbb{R}^n$ that is Lipschitz on all of $\mathbb{R}^n$. Then it shows that each directional derivative exists almost everywhere, that it is linear in the direction almost everywhere, and that a Lipschitz map with linear directional derivatives in a dense set of directions is differentiable.

Throughout, $\lambda$ is the Lebesgue measure on $\mathbb{R}^n$, "a.e." means "outside a $\lambda$-null set", and $\partial_v f(x)$ is the line derivative of Chapter 1, Section 2. A map $f$ is *$C$-Lipschitz on $s$* if $\|f(x) - f(y)\| \le C\|x - y\|$ for $x, y \in s$.

### Definitions

The section uses two notions from outside the calculus.

**Definition (Additive Haar measure).** On a finite-dimensional real space $E$, an *additive Haar measure* is a Borel measure that is invariant under translations, finite on compact sets and positive on nonempty open sets.

For $E = \mathbb{R}^n$ the Lebesgue measure is one. For a linear isomorphism $T : \mathbb{R}^n \to E$ and an additive Haar measure $\mu$ on $E$, the measure $A \mapsto \mu(T(A))$ is an additive Haar measure on $\mathbb{R}^n$, so it is $c\lambda$ for a constant $c > 0$ by the uniqueness of Haar measure (Volume 18, Chapter 3, Section 2). So $T$ sends the $\lambda$-null sets onto the $\mu$-null sets.

**Definition (Test function).** A *test function* is a map $\varphi : \mathbb{R}^n \to \mathbb{R}$ that is differentiable, with a continuous derivative and a compact support.

A test function is bounded and Lipschitz, because its derivative is continuous with compact support and the mean value inequality of Section 1 applies. The *fundamental lemma* is a well-known result of measure theory, outside the subject of this volume: if $h$ is locally integrable and $\int h\varphi\,d\lambda = 0$ for every test function $\varphi$, then $h = 0$ a.e.

### Theorems and proofs

**Theorem (Rademacher, local form).** Let $E$ and $F$ be finite-dimensional real normed spaces, $\mu$ an additive Haar measure on $E$, $s \subseteq E$ a measurable set and $f : E \to F$ a map that is Lipschitz on $s$. Then for $\mu$-almost every $x \in s$, the map $f$ is differentiable within $s$ at $x$.

::: mathlib
`LipschitzOnWith.ae_differentiableWithinAt` · `Mathlib.Analysis.Calculus.Rademacher`

From `LipschitzOnWith C f s` and `MeasurableSet s` it gives `∀ᵐ x ∂(μ.restrict s), DifferentiableWithinAt ℝ f s x`, under `[FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsAddHaarMeasure μ]`. The form `LipschitzOnWith.ae_differentiableWithinAt_of_mem` states `∀ᵐ x ∂μ, x ∈ s → ...` and needs no measurability.

<?decl LipschitzOnWith.ae_differentiableWithinAt?>
:::

The proof takes six lemmas. The first three reduce the theorem to the main case.

**Lemma 1 (Extension).** Let $f : s \to \mathbb{R}$ be $C$-Lipschitz on a nonempty set $s$ of a metric space $X$. Then $g(x) = \inf_{y \in s}\big(f(y) + C\,d(x, y)\big)$ is a real $C$-Lipschitz map on $X$ with $g = f$ on $s$.

*Proof.* Fix $y_0 \in s$. For $y \in s$, $f(y) + C\,d(x, y) \ge f(y_0) - C\,d(y, y_0) + C\,d(x, y) \ge f(y_0) - C\,d(x, y_0)$, so the infimum is finite. For $x \in s$, the choice $y = x$ gives $g(x) \le f(x)$, and $f(y) + C\,d(x, y) \ge f(x)$ for all $y \in s$ gives $g(x) \ge f(x)$. For $x, x' \in X$ and $y \in s$, $f(y) + C\,d(x, y) \le f(y) + C\,d(x', y) + C\,d(x, x')$. Take the infimum over $y$: $g(x) \le g(x') + C\,d(x, x')$. By symmetry $|g(x) - g(x')| \le C\,d(x, x')$. $\square$

**Lemma 2 (Reduction).** It suffices to prove the theorem for $E = \mathbb{R}^n$ with $\mu = \lambda$, $F = \mathbb{R}$ and $s = \mathbb{R}^n$.

*Proof.* Assume this case. Let $f$ be Lipschitz on $s$ as in the theorem. Choose a basis of $F$, so that $F$ is $\mathbb{R}^m$ up to a continuous linear equivalence, and let $f_1, \dots, f_m$ be the coordinates of $f$. Each $f_j$ is Lipschitz on $s$. By Chapter 2, Section 1, $f$ is differentiable within $s$ at $x$ if each $f_j$ is, and a finite union of null sets is null. So $F = \mathbb{R}$ suffices. Next choose a linear isomorphism $T : \mathbb{R}^n \to E$. The map $f \circ T$ is Lipschitz on $T^{-1}(s)$, and $f$ is differentiable within $s$ at $Tx$ if $f \circ T$ is differentiable within $T^{-1}(s)$ at $x$, by the chain rule with $T^{-1}$. By the remark after the definition of Haar measure, $T$ sends $\lambda$-null sets to $\mu$-null sets. So $E = \mathbb{R}^n$ and $\mu = \lambda$ suffice. Finally, let $s$ be nonempty and let $g$ be the extension of Lemma 1. Then $g$ is Lipschitz on $\mathbb{R}^n$. If $g$ is differentiable at $x \in s$, then $f$ is differentiable within $s$ at $x$ with the same derivative, because $f = g$ on $s$ and only points of $s$ enter the definition. $\square$

From now on $f : \mathbb{R}^n \to \mathbb{R}$ is $C$-Lipschitz. Then $|f(x + tv) - f(x)| \le C|t|\,\|v\|$, so $|\partial_v f(x)| \le C\|v\|$ wherever the line derivative exists.

**Lemma 3 (Measurability).** For each $v$, the set $A_v$ of the points $x$ where $f$ has a derivative in the direction $v$ is a Borel set, and $x \mapsto \partial_v f(x)$ is a Borel function.

*Proof.* Let $Q_t(x) = \big(f(x + tv) - f(x)\big)/t$ for $t \neq 0$. For a fixed $x$ the map $t \mapsto Q_t(x)$ is continuous on $t \neq 0$. By the Cauchy criterion, $x \in A_v$ if and only if for each $k \ge 1$ there is $m \ge 1$ with $|Q_t(x) - Q_u(x)| \le 1/k$ for all $t, u$ with $0 < |t|, |u| < 1/m$. By continuity in $t$, it suffices to ask this for rational $t$ and $u$. So $A_v$ is a countable intersection of countable unions of countable intersections of closed sets. On $A_v$, $\partial_v f = \lim_{j \to \infty} Q_{1/j}$, and $\partial_v f = 0$ off $A_v$, so $\partial_v f$ is a Borel function. $\square$

**Lemma 4 (Directional derivatives exist a.e.).** For each $v \in \mathbb{R}^n$, $\lambda(\mathbb{R}^n \setminus A_v) = 0$.

*Proof.* For $v = 0$, $A_v = \mathbb{R}^n$. Let $v \neq 0$. First, a $C'$-Lipschitz map $u : \mathbb{R} \to \mathbb{R}$ is differentiable a.e. on $\mathbb{R}$: the map $t \mapsto u(t) + C't$ is nondecreasing, and Lebesgue's theorem on monotone functions (Volume 15, Chapter 3, Section 5) gives a derivative at almost every $t$. Choose a linear isomorphism $T$ of $\mathbb{R}^n$ with $Te_1 = v$, and put $N = T^{-1}(\mathbb{R}^n \setminus A_v)$, a Borel set. A point $y$ lies in $N$ exactly when $t \mapsto f(T(y + te_1))$ has no derivative at $t = 0$. For fixed $y' = (y_2, \dots, y_n)$, the slice $\{y_1 : (y_1, y') \in N\}$ is the set of the points where the Lipschitz map $y_1 \mapsto f(T(y_1, y'))$ is not differentiable, so it is null. Tonelli's theorem (Volume 18, Chapter 6) gives $\lambda(N) = \int \lambda_1(\text{slice})\,dy' = 0$. A linear map sends null sets to null sets, so $\mathbb{R}^n \setminus A_v = T(N)$ is null. $\square$

**Lemma 5 (Linearity a.e.).** For $v = \sum_i a_i e_i$, $\partial_v f(x) = \sum_i a_i\,\partial_{e_i} f(x)$ for almost every $x$.

*Proof.* Let $\varphi$ be a test function with support in a compact set $K$. For $t > 0$, the translation invariance of $\lambda$ with $x \mapsto x - tv$ gives
$$\int \frac{f(x + tv) - f(x)}{t}\,\varphi(x)\,dx = \int f(x)\,\frac{\varphi(x - tv) - \varphi(x)}{t}\,dx.$$
Let $t \to 0^+$. On the left, the integrand tends to $\partial_v f(x)\varphi(x)$ for almost every $x$ by Lemma 4, and it is bounded by $C\|v\|\,|\varphi|$, which is integrable. On the right, the integrand tends to $-f(x)\,D\varphi(x)v$ at every $x$. For $t \le 1$ it vanishes outside the compact set $K' = K + \bar B(0, \|v\|)$, and it is bounded by $\sup_{K'}|f| \cdot \operatorname{Lip}(\varphi)\|v\|$. Dominated convergence (Volume 18) gives
$$\int \partial_v f\,\varphi\,d\lambda = -\int f\,D\varphi(\cdot)v\,d\lambda.$$
The right side is linear in $v$, because $D\varphi(x)$ is linear. Apply the formula to $v$ and to each $e_i$:
$$\int \partial_v f\,\varphi = -\sum_i a_i \int f\,D\varphi(\cdot)e_i = \sum_i a_i\int \partial_{e_i} f\,\varphi.$$
So $h = \partial_v f - \sum_i a_i\,\partial_{e_i} f$, which is bounded and Borel by Lemma 3, satisfies $\int h\varphi = 0$ for each test function. The fundamental lemma gives $h = 0$ a.e. $\square$

**Lemma 6 (Lipschitz plus dense directions).** Let $f : \mathbb{R}^n \to F$ be $C$-Lipschitz, $L \in L(\mathbb{R}^n, F)$, and $D$ a set whose closure contains the unit sphere $S$. If $\partial_v f(x) = Lv$ exists for each $v \in D$, then $f$ is differentiable at $x$ with $Df(x) = L$.

*Proof.* Let $\varepsilon > 0$ and $\delta = \varepsilon/(C + \|L\| + 1)$. The balls $B(y, \delta)$ with $y \in D$ cover $S$, and $S$ is compact, so a finite set $q \subseteq D$ satisfies $S \subseteq \bigcup_{y \in q} B(y, \delta)$. Since $q$ is finite, there is $r > 0$ with
$$\|f(x + ty) - f(x) - tLy\| \le \delta|t| \quad \text{for } |t| < r \text{ and } y \in q.$$
Let $0 < \|h\| < r$, and write $h = \rho w$ with $\rho = \|h\|$ and $w \in S$. Choose $y \in q$ with $\|w - y\| < \delta$. Then
$$f(x + h) - f(x) - Lh = \big(f(x + \rho w) - f(x + \rho y)\big) + \rho L(y - w) + \big(f(x + \rho y) - f(x) - \rho Ly\big).$$
The three terms have norms at most $C\rho\delta$, $\rho\|L\|\delta$ and $\delta\rho$. So $\|f(x + h) - f(x) - Lh\| \le (C + \|L\| + 1)\delta\rho = \varepsilon\|h\|$. $\square$

*Proof of the theorem.* By Lemma 2, let $f : \mathbb{R}^n \to \mathbb{R}$ be $C$-Lipschitz. Let $D = \mathbb{Q}^n$, a countable dense set. For each $v \in D$, Lemmas 4 and 5 give a null set off which $\partial_v f(x)$ exists, the $\partial_{e_i} f(x)$ exist, and $\partial_v f(x) = \sum_i v_i\,\partial_{e_i} f(x)$. The union of these countably many null sets is null. Off this union, put $L_x v = \sum_i v_i\,\partial_{e_i} f(x)$, a linear map with $\partial_v f(x) = L_x v$ for all $v \in D$. The closure of $D$ is $\mathbb{R}^n$, so Lemma 6 shows that $f$ is differentiable at $x$. $\square$

**Corollary (Rademacher).** A Lipschitz map between finite-dimensional real spaces is differentiable almost everywhere for each additive Haar measure.

*Proof.* Apply the theorem with $s = E$. $\square$

### Examples

**Example (The $\ell^1$ norm).** Let $f(x, y) = |x| + |y|$ on $\mathbb{R}^2$. It is $\sqrt 2$-Lipschitz for the Euclidean norm. Off the two axes, $f$ equals one of $\pm x \pm y$ near the point, so it is differentiable there. On an axis it is not differentiable, because the restriction to a line across the axis has a corner. The axes form a null set, as the theorem says.

**Example (The distance to a set).** For a closed set $A \subseteq \mathbb{R}^n$, the map $d_A(x) = \inf_{a \in A}\|x - a\|$ is $1$-Lipschitz, so it is differentiable a.e. For the Cantor set $A \subseteq \mathbb{R}$, in each removed interval $(a, b)$ the map $d_A$ is the tent $\min(x - a, b - x)$, which is differentiable except at the midpoint. So $d_A$ is differentiable off the union of $A$ and the countably many midpoints, and this union is a null set. The theorem says nothing about the points of $A$, and indeed $d_A$ fails to be differentiable at many of them.

**Example (A map Lipschitz on a set).** Let $s = [0, 1]^2$ and $f(x, y) = \sqrt{x^2 + y^2}$ on $s$. It is $1$-Lipschitz on $s$. It is differentiable within $s$ at each point except the corner $(0, 0)$, where the restrictions to the two edges have slopes $1$ in each direction $e_1$ and $e_2$, but $f(t, t) = \sqrt 2\,t \neq 2t$. The corner is a null set.

**Counterexample (A dense set of failures).** Let $(q_k)_{k \ge 1}$ list the rationals of $[0, 1]$ and $f(x) = \sum_k 2^{-k}|x - q_k|$ on $\mathbb{R}$. The series converges uniformly on bounded sets, because $|x - q_k| \le |x| + 1$, and $f$ is $1$-Lipschitz. It is not differentiable at any $q_k$: $f = 2^{-k}|x - q_k| + g$ with $g$ convex, and the right and left derivatives of a convex function satisfy $g'_+ \ge g'_-$, so $f'_+(q_k) - f'_-(q_k) \ge 2^{1 - k} > 0$. So the set of failures is dense, although it is null.

**Counterexample (An infinite-dimensional target).** Let $f : [0, 1] \to L^1([0, 1])$ be $f(t) = \mathbf{1}_{[0, t]}$. Then $\|f(t) - f(u)\|_1 = |t - u|$, so $f$ is Lipschitz. It is differentiable at no point $t$. A derivative $w$ at $t$ would be the $L^1$ limit of $q_h = h^{-1}\mathbf{1}_{[t, t + h]}$ as $h \to 0$. For an interval $J$ at positive distance from $t$, $\int_J q_h = 0$ for small $h$, so $\int_J w = 0$ for each such $J$ and $w = 0$ a.e. But $\|q_h\|_1 = 1$, so $\|w\|_1 = 1$.

### The library around it

The file `Mathlib.Analysis.Calculus.Rademacher` follows the proof above. `LipschitzWith.ae_lineDifferentiableAt` is Lemma 4, with the one-dimensional case `LipschitzWith.ae_differentiableAt_real` from bounded variation. `LipschitzWith.integral_lineDeriv_mul_eq` is the integration by parts of Lemma 5, against a Lipschitz map of compact support, and `LipschitzWith.ae_lineDeriv_sum_eq` is Lemma 5. The fundamental lemma is `ae_eq_of_integral_contDiff_smul_eq`, with smooth test functions. `LipschitzWith.ae_exists_fderiv_of_countable` builds the linear map on a countable set of directions, and `LipschitzWith.hasFDerivAt_of_hasLineDerivAt_of_closure` is Lemma 6. The extension of Lemma 1 is `LipschitzOnWith.extend_real`, and for maps into a finite-dimensional space `LipschitzOnWith.extend_finite_dimension` gives a Lipschitz extension with a larger constant.

The global form is `LipschitzWith.ae_differentiableAt`. Two consequences in the same file are `ae_differentiableAt_norm`, the norm of a finite-dimensional space is differentiable almost everywhere, and `dense_differentiableAt_norm`, the set of these points is dense. The measurability of Lemma 3 is `measurableSet_lineDifferentiableAt`, in the file of Section 3.

Common errors of a learner:

- Using the theorem for a map into an infinite-dimensional space. The counterexample above shows that it fails.
- Expecting `DifferentiableAt` at points of $s$ from `LipschitzOnWith`. The local form gives only `DifferentiableWithinAt`, which is weaker at points of the boundary of $s$.
- Forgetting that the null set depends on the measure only through its null sets, so any additive Haar measure gives the same statement.

### Exercises

1. (A) Let $u : \mathbb{R} \to \mathbb{R}$ be $C$-Lipschitz. Show that $t \mapsto u(t) + Ct$ is nondecreasing.
2. (A) Find all the points where $f(x, y) = \max(|x|, |y|)$ is not differentiable, and check that they form a null set.
3. (B) Show that the formula of Lemma 1 also works with $\sup_{y \in s}\big(f(y) - C\,d(x, y)\big)$, and that every $C$-Lipschitz extension $h$ of $f$ satisfies $\sup \le h \le \inf$.
4. (B) Let $f : \mathbb{R}^n \to \mathbb{R}$ be locally Lipschitz: each point has a ball on which $f$ is Lipschitz. Show that $f$ is differentiable almost everywhere.
5. (B) Let $f : \mathbb{R}^n \to \mathbb{R}$ be $C$-Lipschitz. Show that $\|Df(x)\| \le C$ at every point $x$ where $f$ is differentiable.
6. (B) Check the formula $\int \partial_v f\,\varphi = -\int f\,D\varphi(\cdot)v$ of Lemma 5 for $n = 1$, $f(x) = |x|$, $v = 1$ and a test function $\varphi$, by splitting the integral at $0$.
7. (C) Complete the counterexample with values in $L^1([0, 1])$: show that $q_h$ has no limit in $L^1$ as $h \to 0^+$.
8. (C) Let $f : \mathbb{R}^n \to \mathbb{R}$ be convex. Show that $f$ is differentiable almost everywhere, and that at a point where it is differentiable, $f(y) \ge f(x) + Df(x)(y - x)$ for all $y$.

### Notes and history

The theorem carries the name of Hans Rademacher. The proof of this section, with linearity of the directional derivatives from integration by parts, is the one in the books of Evans and Gariepy and of Mattila, and the Mathlib file follows it. The theorem fails for maps into many infinite-dimensional spaces such as $L^1$, but it holds for maps into a space with the Radon-Nikodym property, such as a reflexive space.

### Reference

<?reference?>

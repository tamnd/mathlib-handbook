---
title: Continuity of multilinear maps and currying
kind: theory
modules:
  - Mathlib.Analysis.Normed.Module.Multilinear.Basic
  - Mathlib.Analysis.Normed.Module.Multilinear.Curry
  - Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
explains:
  E2: [MultilinearMap.continuous_of_bound, MultilinearMap.exists_bound_of_continuous, MultilinearMap.mkContinuous, ContinuousMultilinearMap.curryLeft, ContinuousLinearMap.uncurryLeft, ContinuousMultilinearMap.curryRight, ContinuousMultilinearMap.uncurryRight, ContinuousMultilinearMap.curryMid, ContinuousLinearMap.uncurryMid, ContinuousMultilinearMap.curryMidEquiv, continuousMultilinearCurryRightEquiv, ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
  E1: auto
lower:
  MultilinearMap.continuous_of_bound: "the multilinear form of the E3 theorem continuous_of_linear_of_bound of Section 1, with the same proof"
  MultilinearMap.exists_bound_of_continuous: "the multilinear form of the E3 theorem SemilinearMapClass.bound_of_continuous of Section 1, with the same scaling proof"
  MultilinearMap.mkContinuous: "the multilinear form of the E3 constructor LinearMap.mkContinuous of Section 1"
  ContinuousMultilinearMap.curryLeft: "one direction of the isometry continuousMultilinearCurryLeftEquiv of Section 4"
  ContinuousLinearMap.uncurryLeft: "the inverse direction of the isometry continuousMultilinearCurryLeftEquiv of Section 4"
  ContinuousMultilinearMap.curryRight: "the form for the last variable of ContinuousMultilinearMap.curryLeft"
  ContinuousMultilinearMap.uncurryRight: "the form for the last variable of ContinuousLinearMap.uncurryLeft"
  ContinuousMultilinearMap.curryMid: "the form for a variable of index p of ContinuousMultilinearMap.curryLeft"
  ContinuousLinearMap.uncurryMid: "the form for a variable of index p of ContinuousLinearMap.uncurryLeft"
  ContinuousMultilinearMap.curryMidEquiv: "the form for a variable of index p of the isometry continuousMultilinearCurryLeftEquiv"
  continuousMultilinearCurryRightEquiv: "the form for the last variable of the isometry continuousMultilinearCurryLeftEquiv"
  ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft: "an identity of the exterior algebra, used for the exterior derivative of differential forms"
families: []
requires: [V08, V13, V16.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Continuity of multilinear maps and currying

### Overview

Section 1 proved that a linear map between normed spaces is continuous if and only if it is bounded. Section 4 gave the library for the continuous multilinear maps, the maps $f(m_0, \dots, m_n)$ that are linear in each variable. This section proves the two theorems behind that library. The first theorem is the criterion of Section 1 for multilinear maps: $f$ is continuous if and only if $\|f(m)\| \le C \prod_i \|m_i\|$ for a constant $C$. The second theorem is the currying isometry: a multilinear map of $n + 1$ variables is the same as a linear map from one factor into the multilinear maps of the other $n$ variables, with the same norm.

Currying is the reason why the calculus of Volume 17 can define the second derivative of a map $E \to F$ as the derivative of a map $E \to L(E, F)$. The values are in $L(E, L(E, F))$, and currying identifies this space with the bilinear maps $E \times E \to F$, with the same norm. The last result of the section is an identity on alternating maps that relates currying to the exterior derivative.

### Definitions

In this section $\mathbb{K}$ is a nontrivially normed field, for example $\mathbb{R}$ or $\mathbb{C}$. Let $E_0, \dots, E_n$ and $G$ be normed spaces over $\mathbb{K}$. Write $\mathrm{Mult}(E_0, \dots, E_n; G)$ for the space of continuous multilinear maps $E_0 \times \dots \times E_n \to G$, with the operator norm of Section 4:
$$\|f\| = \inf\Big\{C \ge 0 : \|f(m)\| \le C \prod_i \|m_i\| \text{ for all } m\Big\}.$$
On the product $E_0 \times \dots \times E_n$ the norm is the max norm $\|m\| = \max_i \|m_i\|$.

**Definition (A continuous multilinear map from a bound).** Let $f$ be a multilinear map and $C$ a real number with $\|f(m)\| \le C \prod_i \|m_i\|$ for all $m$. By Theorem 1 below, $f$ is continuous. The element of $\mathrm{Mult}(E_0, \dots, E_n; G)$ with the function $f$ is the map *made continuous* with the constant $C$. Its norm is at most $C$ when $C \ge 0$.

::: mathlib
`MultilinearMap.mkContinuous` · `Mathlib.Analysis.Normed.Module.Multilinear.Basic`

`f.mkContinuous C H : ContinuousMultilinearMap 𝕜 E G` for `f : MultilinearMap 𝕜 E G` and `H : ∀ m, ‖f m‖ ≤ C * ∏ i, ‖m i‖`, with a finite index type `ι`. The norm bound is `MultilinearMap.mkContinuous_norm_le`. This is the usual way to build a continuous multilinear map, as `LinearMap.mkContinuous` is for a linear map.

<?decl MultilinearMap.mkContinuous?>
:::

**Definition (Currying).** Let $f \in \mathrm{Mult}(E_0, \dots, E_n; G)$ and let $p$ be an index.

1. The *left curry* of $f$ is the map $x \mapsto f(x, \cdot\,)$ from $E_0$ to $\mathrm{Mult}(E_1, \dots, E_n; G)$: its value at $x \in E_0$ is the map $(m_1, \dots, m_n) \mapsto f(x, m_1, \dots, m_n)$.
2. The *right curry* of $f$ is the map $(m_0, \dots, m_{n-1}) \mapsto f(m_0, \dots, m_{n-1}, \cdot\,)$ from $E_0 \times \dots \times E_{n-1}$ to $L(E_n, G)$. It is a multilinear map with values in the linear maps.
3. The *curry at $p$* of $f$ is the map from $E_p$ to the multilinear maps of the other $n$ variables that puts its argument at the place $p$.

The *uncurry* maps go in the opposite direction. For example the left uncurry of a continuous linear map $g : E_0 \to \mathrm{Mult}(E_1, \dots, E_n; G)$ is the map $(x, m_1, \dots, m_n) \mapsto g(x)(m_1, \dots, m_n)$.

::: mathlib
`ContinuousMultilinearMap.curryLeft` · `Mathlib.Analysis.Normed.Module.Multilinear.Curry`

For `f : ContinuousMultilinearMap 𝕜 Ei G` with `Ei : Fin (n + 1) → Type*`, `f.curryLeft : Ei 0 →L[𝕜] ContinuousMultilinearMap 𝕜 (fun i ↦ Ei i.succ) G`. The inverse is `ContinuousLinearMap.uncurryLeft`, with `ContinuousMultilinearMap.uncurry_curryLeft` and `ContinuousLinearMap.curry_uncurryLeft`. The value is `f.curryLeft x m = f (Fin.cons x m)` (`ContinuousMultilinearMap.curryLeft_apply`). The index type is `Fin (n + 1)`, so that the first variable and the other ones are well defined.

<?decl ContinuousMultilinearMap.curryLeft?>
:::

::: mathlib
`ContinuousMultilinearMap.curryRight` · `Mathlib.Analysis.Normed.Module.Multilinear.Curry`

`f.curryRight` takes out the last variable. Its value is a continuous multilinear map of the first `n` variables, with values in the continuous linear maps from the last factor to `G`. The inverse is `ContinuousMultilinearMap.uncurryRight`, which acts on a multilinear map with values in linear maps. For a variable of index `p : Fin (n + 1)`, the pair is `ContinuousMultilinearMap.curryMid p` and `ContinuousLinearMap.uncurryMid p`, with `Fin.succAbove p` for the places of the other variables.

<?decl ContinuousMultilinearMap.curryRight?>
:::

### Theorems and proofs

**Theorem 1 (Continuity and boundedness).** Let $f : E_0 \times \dots \times E_n \to G$ be multilinear. Then $f$ is continuous if and only if there is a constant $C$ with $\|f(m)\| \le C \prod_i \|m_i\|$ for all $m$. The constant can be chosen positive.

*Proof.* Assume the bound. For two points $m$ and $m'$, change one variable at a time:
$$f(m) - f(m') = \sum_{i=0}^{n} f(m'_0, \dots, m'_{i-1}, m_i - m'_i, m_{i+1}, \dots, m_n).$$
Each term has norm at most $C\,\|m_i - m'_i\|\,R^n$ with $R = \max(\|m\|, \|m'\|)$. So $\|f(m) - f(m')\| \le C (n + 1) R^n \|m - m'\|$, and $f$ is continuous.

Conversely, assume that $f$ is continuous. Continuity at $0$ gives $\varepsilon > 0$ with $\|f(m)\| \le 1$ when $\|m\| < \varepsilon$. Choose $c \in \mathbb{K}$ with $|c| > 1$. Let $m$ be a point with $\|m_i\| > 0$ for all $i$. For each $i$ there is an integer $k_i$ with $\varepsilon / |c| \le |c|^{k_i}\|m_i\| < \varepsilon$. Put $d_i = c^{k_i}$. Then the point $(d_i m_i)_i$ has norm less than $\varepsilon$, so
$$\|f(m)\| = \prod_i |d_i|^{-1}\, \|f((d_i m_i)_i)\| \le \prod_i \frac{|c|\,\|m_i\|}{\varepsilon} = \Big(\frac{|c|}{\varepsilon}\Big)^{n+1} \prod_i \|m_i\|.$$
If $\|m_i\| = 0$ for some $i$, scale the other variables in the same way and multiply $m_i$ by $c^k$ for a large integer $k$. The point stays in the ball of radius $\varepsilon$, so $\|f(m)\| \le K |c|^{-k}$ with $K$ independent of $k$, and $f(m) = 0$. So $C = (|c| / \varepsilon)^{n+1}$ is a positive constant. $\square$

The proof is the proof of Section 1 for $n = 0$. The second part needs a scalar with $|c| > 1$, which exists in a nontrivially normed field. The first part gives more than continuity: $f$ is Lipschitz on each ball, with the constant $C(n + 1)R^n$. This is `ContinuousMultilinearMap.norm_image_sub_le` of Section 4.

::: mathlib
`MultilinearMap.continuous_of_bound` · `Mathlib.Analysis.Normed.Module.Multilinear.Basic`

`MultilinearMap.continuous_of_bound f C H : Continuous f` from `H : ∀ m, ‖f m‖ ≤ C * ∏ i, ‖m i‖`, for a semilinear multilinear map over a finite index type. The converse is `MultilinearMap.exists_bound_of_continuous f hf : ∃ C, 0 < C ∧ ∀ m, ‖f m‖ ≤ C * ∏ i, ‖m i‖`. Its proof uses the lemma `MultilinearMap.bound_of_shell_of_continuous`, the multilinear form of the scaling step.

<?decl MultilinearMap.continuous_of_bound?>
:::

**Theorem 2 (Currying is an isometry).** The left curry is a linear bijection
$$\mathrm{Mult}(E_0, \dots, E_n; G) \to L\big(E_0, \mathrm{Mult}(E_1, \dots, E_n; G)\big),$$
with the left uncurry as its inverse, and it keeps the norm. The same is true for the right curry, with values in $\mathrm{Mult}(E_0, \dots, E_{n-1}; L(E_n, G))$, and for the curry at each index $p$.

*Proof.* Let $f$ be in the first space and $g$ its left curry. For $x \in E_0$, the map $g(x)$ is multilinear and $\|g(x)(m)\| = \|f(x, m)\| \le \|f\|\,\|x\| \prod_{i \ge 1} \|m_i\|$. So $g(x)$ is continuous with $\|g(x)\| \le \|f\|\,\|x\|$. The map $x \mapsto g(x)$ is linear, so it is in $L(E_0, \mathrm{Mult}(E_1, \dots, E_n; G))$ with $\|g\| \le \|f\|$. Conversely, let $g$ be in the second space and $f(x, m) = g(x)(m)$. Then $f$ is multilinear and $\|f(x, m)\| \le \|g(x)\| \prod_{i \ge 1} \|m_i\| \le \|g\|\,\|x\| \prod_{i \ge 1}\|m_i\|$. So $f$ is continuous by Theorem 1, with $\|f\| \le \|g\|$. The two maps are inverse to each other by their definitions, and both are linear. Since neither map increases the norm, both keep it. The proof for the other variables is the same. $\square$

::: mathlib
`continuousMultilinearCurryRightEquiv` · `Mathlib.Analysis.Normed.Module.Multilinear.Curry`

`continuousMultilinearCurryRightEquiv 𝕜 Ei G` is a linear isometric equivalence `≃ₗᵢ[𝕜]` between `ContinuousMultilinearMap 𝕜 Ei G` and the continuous multilinear maps of the first `n` variables with values in the linear maps on the last factor. The norm equalities are `ContinuousMultilinearMap.curryRight_norm` and `ContinuousMultilinearMap.uncurryRight_norm`. The left form is `continuousMultilinearCurryLeftEquiv` of Section 4, with `ContinuousMultilinearMap.curryLeft_norm` and `ContinuousLinearMap.uncurryLeft_norm`.

<?decl continuousMultilinearCurryRightEquiv?>
:::

::: mathlib
`ContinuousMultilinearMap.curryMidEquiv` · `Mathlib.Analysis.Normed.Module.Multilinear.Curry`

`ContinuousMultilinearMap.curryMidEquiv 𝕜 Ei G p` is the isometry for the variable of index `p : Fin (n + 1)`, with values in `Ei p →L[𝕜] ContinuousMultilinearMap 𝕜 (fun i ↦ Ei (p.succAbove i)) G`. Its function is `ContinuousMultilinearMap.curryMid p` and its inverse is `ContinuousLinearMap.uncurryMid p`. The proof uses `LinearIsometryEquiv.ofBounds`, the step "both maps do not increase the norm" of the proof above.

<?decl ContinuousMultilinearMap.curryMidEquiv?>
:::

An alternating map is a multilinear map $f(v_0, \dots, v_n)$ of $n + 1$ variables in the same space $E$ that is $0$ when two variables are equal. Then $f$ changes sign when two variables change places. The left curry of an alternating map $f$ is a linear map $E \to$ alternating maps of $n$ variables. In the opposite direction, a continuous linear map $g$ from $E$ to the alternating maps of $n$ variables gives the alternating map
$$A(g)(v_0, \dots, v_n) = \sum_{i=0}^{n} (-1)^i\, g(v_i)(v_0, \dots, v_{i-1}, v_{i+1}, \dots, v_n)$$
of Section 4.

**Proposition 3 (Alternation after currying).** For a continuous alternating map $f$ of $n + 1$ variables, $A(\text{left curry of } f) = (n + 1) f$.

*Proof.* The term of index $i$ is $(-1)^i f(v_i, v_0, \dots, v_{i-1}, v_{i+1}, \dots, v_n)$. To move $v_i$ from the first place to the place $i$ takes $i$ exchanges of two neighbours, and each exchange changes the sign. So the term is $(-1)^i (-1)^i f(v_0, \dots, v_n) = f(v)$, and the sum of the $n + 1$ terms is $(n + 1) f(v)$. $\square$

::: mathlib
`ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft` · `Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin`

`ContinuousAlternatingMap.alternatizeUncurryFin f.curryLeft = (n + 1) • f` for `f : E [⋀^Fin (n + 1)]→L[𝕜] F`. The map $A$ is `ContinuousAlternatingMap.alternatizeUncurryFin`, and the curry is `ContinuousAlternatingMap.curryLeft`. In the theory of differential forms, $A$ applied to the derivative of a form is the exterior derivative. The form $x \mapsto f(x, \cdot\,)$ is linear in $x$, so its derivative at each point is the left curry of $f$, and the proposition says that its exterior derivative is $(n + 1) f$.

<?decl ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft?>
:::

### Examples

**Example (The product of two numbers).** The map $f(x, y) = xy$ on $\mathbb{R} \times \mathbb{R}$ is bilinear with $|f(x, y)| = |x|\,|y|$, so $\|f\| = 1$. Its left curry is the map $x \mapsto (y \mapsto xy)$ from $\mathbb{R}$ to $L(\mathbb{R}, \mathbb{R})$, and the norm of the multiplication by $x$ is $|x|$. So the left curry has norm $1$, as Theorem 2 states.

**Example (The determinant of the plane).** Let $f(v, w) = v_1 w_2 - v_2 w_1$ on $\mathbb{R}^2$, an alternating map of two variables. Its left curry sends $v$ to the linear form $w \mapsto f(v, w)$. The map $A$ of Proposition 3 gives $A(g)(v, w) = g(v)(w) - g(w)(v) = f(v, w) - f(w, v) = 2 f(v, w)$, as the proposition states for $n + 1 = 2$.

**Example (Evaluation).** The map $(T, x) \mapsto T x$ from $L(E, F) \times E$ to $F$ is bilinear with $\|Tx\| \le \|T\|\,\|x\|$, so it is continuous by Theorem 1. Its left curry is the identity of $L(E, F)$. Its right curry sends $T$ to the evaluation map, a map from $L(E, F)$ to $L(E, F)$ that is again the identity, as $\mathrm{Mult}$ of one variable is $L$.

**Counterexample (An unbounded bilinear form).** On the space $c_{00}$ of finitely supported sequences with $\|\cdot\|_\infty$, let $B(x, y) = \sum_k k\, x_k y_k$. It is bilinear, and $B(e_k, e_k) = k$ with $\|e_k\| = 1$. So no constant $C$ satisfies the bound, and $B$ is not continuous by Theorem 1. Each partial map $x \mapsto B(x, y)$ is continuous: separate continuity does not give continuity.

**Example (The second derivative).** Let $\phi : E \to F$ be twice differentiable. Its derivative is a map $E \to L(E, F)$, and the derivative of that map at $x$ is in $L(E, L(E, F))$. By Theorem 2 this element is a continuous bilinear map $E \times E \to F$ with the same norm. Volume 17 uses this identification for the derivatives of each order.

### The library around it

- `MultilinearMap.exists_bound_of_continuous`: a continuous multilinear map on a finite product of normed spaces has a positive bound $C$.
- `ContinuousLinearMap.uncurryLeft`: the multilinear map $(x, m) \mapsto g(x)(m)$ from a linear map $g$ into multilinear maps.
- `ContinuousMultilinearMap.uncurryRight`: the multilinear map from a multilinear map with values in linear maps, with the last variable put back.
- `ContinuousMultilinearMap.curryMid`: the curry at the index $p$, a linear map from the factor of index $p$.
- `ContinuousLinearMap.uncurryMid`: the inverse of the curry at the index $p$.
- `continuousMultilinearCurryLeftEquiv`: the left curry as a linear isometric equivalence, in Section 4.
- `ContinuousMultilinearMap.curryFinFinset`: the curry along a finite set of variables and its complement.

### Exercises

1. (A) Show that $(x, y, z) \mapsto x y z$ on $\mathbb{R}^3$ is trilinear with norm $1$, and compute its left curry at $x = 2$.
2. (A) Show that the scalar multiplication $\mathbb{K} \times E \to E$ is a continuous bilinear map, and find its norm when $E \ne \{0\}$.
3. (B) Show that $B(f, g) = \int_0^1 f g$ is a continuous bilinear form on $C[0, 1]$ with $\|\cdot\|_\infty$, and find its norm.
4. (B) Show that the counterexample $B$ above is continuous in each variable separately.
5. (B) Write the left curry and the right curry of the evaluation $(T, x) \mapsto Tx$ in Mathlib with `ContinuousMultilinearMap.curryLeft`, and state their norms.
6. (C) Prove Proposition 3 for $n + 1 = 3$ with the explicit sum of three terms.
7. (C) Let $E$ and $F$ be Banach spaces and $B : E \times F \to G$ a bilinear map that is continuous in each variable. Show with the uniform boundedness principle of Chapter 4 that $B$ is continuous.

### Notes and history

The criterion of Theorem 1 and the identification of Theorem 2 are the two tools that make higher derivatives in normed spaces work, and they appear in the books on differential calculus in Banach spaces. The construction $A$ of Proposition 3 is the formula of the exterior derivative of the books on differential forms. The files of this section have the authors Sébastien Gouëzel and Yury Kudryashov.

### Reference

<?reference?>

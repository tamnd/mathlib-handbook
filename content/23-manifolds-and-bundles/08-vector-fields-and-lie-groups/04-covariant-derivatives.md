---
title: Covariant derivatives
kind: theory
modules:
  - Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
  - Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
  - Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
  - Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
  - Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
explains:
  E3: [CovariantDerivative]
  E2: [CovariantDerivative.torsion, CovariantDerivative.IsMetricCompatible, CovariantDerivative.IsLeviCivitaConnection, CovariantDerivative.IsLeviCivitaConnection.uniqueness]
  E1: auto
families: []
requires: [V23.C04, V23.C05, V17.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Covariant derivatives

### Overview

A function on a manifold has a derivative at each point, because its values at nearby points are in the same space and can be subtracted. A section of a vector bundle has values in different fibers, and there is no canonical way to subtract them. A trivialization identifies nearby fibers with the model fiber, but two trivializations give two different derivatives. A covariant derivative is an additional structure that fixes this choice. It is defined by two rules only: it is additive, and it obeys the product rule for the multiplication of a section by a function.

This section defines covariant derivatives on a vector bundle, proves their first properties, and shows that the difference of two of them is a field of linear maps. On the tangent bundle of a manifold it defines the torsion, and on a Riemannian manifold it defines compatibility with the metric. It proves the formula of Koszul, which gives the uniqueness of the Levi-Civita connection. The bracket of Section 1 and the Riemannian metrics of Chapter 5 are used throughout.

Throughout, $M$ is a manifold over $\mathbb{K}$ modelled on $E$, and $V \to M$ is a vector bundle with model fiber $F$. The letters $\sigma, \tau$ denote sections of $V$, the letters $X, Y, Z$ denote vector fields on $M$, and $g$ denotes a function $M \to \mathbb{K}$.

### Definitions

**Definition (Covariant derivative).** A *covariant derivative* on $V$ is a map $\nabla$ that takes each section $\sigma$ to a field $x \mapsto \nabla\sigma(x)$ of continuous linear maps $T_xM \to V_x$, such that for each point $x$, all sections $\sigma, \sigma'$ differentiable at $x$ and each function $g$ differentiable at $x$:

1. $\nabla(\sigma + \sigma')(x) = \nabla\sigma(x) + \nabla\sigma'(x)$;
2. $\nabla(g\sigma)(x) = g(x)\,\nabla\sigma(x) + dg(x)\,\sigma(x)$, where $dg(x)\,\sigma(x)$ is the linear map $v \mapsto (dg(x)\,v)\,\sigma(x)$.

For a vector field $X$, write $\nabla_X\sigma(x) = \nabla\sigma(x)(X(x))$. Rule 2 becomes $\nabla_X(g\sigma) = g\,\nabla_X\sigma + (Xg)\,\sigma$.

::: mathlib
`CovariantDerivative` · `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic`

The predicate `IsCovariantDerivativeOn F cov s` states the two rules at the points of a set `s`, with the fields `add` and `leibniz`. The map `cov` has the type `(Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)`, so no differentiability is imposed on its argument, and the rules apply only to sections that are differentiable at the point. The structure `CovariantDerivative I F V` bundles a map `toFun` with the proof `isCovariantDerivativeOnUniv` of the rules on `Set.univ`. The argument order is `cov σ x (X x)` for $\nabla_X\sigma(x)$. `CovariantDerivative.zero` is $\nabla 0 = 0$, and `IsCovariantDerivativeOn.smul_const` is $\nabla(a\sigma) = a\,\nabla\sigma$ for a constant $a$. `ofIsCovariantDerivativeOnOfOpenCover` glues maps that satisfy the rules on the sets of an open cover.

<?decl CovariantDerivative?>
<?decl IsCovariantDerivativeOn?>
<?decl CovariantDerivative.zero?>
<?decl IsCovariantDerivativeOn.smul_const?>
<?decl CovariantDerivative.ofIsCovariantDerivativeOnOfOpenCover?>
:::

The motivation is the dependence of the naive derivative on the trivialization. Over an open set $U$ where $V$ is trivial, a section is a function $s : U \to F$, and its derivative $Ds(x) : T_xM \to F$ is defined. A second trivialization changes $s$ to $h \cdot s$ for a field $h$ of invertible linear maps of $F$. The product rule gives $D(h \cdot s) = h \cdot Ds + (Dh) \cdot s$, and the second term is not zero in general. So the derivative in a trivialization is not a property of the section. A covariant derivative is the extra datum. The two rules are the properties of $Ds$ that do not depend on the trivialization, and the next theorem shows that two covariant derivatives differ by a term of order zero, as $Dh \cdot s$ does.

Mathlib takes $\nabla\sigma(x)$ as a linear map on $T_xM$. So $\nabla_X\sigma(x)$ depends only on the vector $X(x)$, by the form of the definition. The rules ask nothing at points where $\sigma$ is not differentiable, so the value there is free.

**Definition (Torsion).** Let $\nabla$ be a covariant derivative on the tangent bundle $TM$. Its *torsion* is
$$T(X, Y) = \nabla_X Y - \nabla_Y X - [X, Y].$$

**Definition (Compatibility with a metric).** Let $\mathbb{K} = \mathbb{R}$ and let $\langle \cdot, \cdot \rangle$ be a smooth Riemannian metric on $V$ (Chapter 5). A covariant derivative $\nabla$ on $V$ is *compatible with the metric* if
$$X\langle \sigma, \tau \rangle = \langle \nabla_X\sigma, \tau \rangle + \langle \sigma, \nabla_X\tau \rangle$$
for all differentiable $X, \sigma, \tau$. On a Riemannian manifold, a covariant derivative on $TM$ is a *Levi-Civita connection* if it is compatible with the metric and its torsion is $0$.

### Theorems and proofs

**Theorem (Operations on covariant derivatives).** Let $\nabla$ and $\nabla'$ be covariant derivatives on $V$.

1. $\nabla 0 = 0$, and $\nabla(a\sigma) = a\,\nabla\sigma$ for a constant $a$ and a differentiable section $\sigma$.
2. For each function $g$, $g\,\nabla + (1 - g)\,\nabla'$ is a covariant derivative.
3. For each field $A$ of continuous linear maps $A(x) : V_x \to L(T_xM, V_x)$, the map $\sigma \mapsto \nabla\sigma + A\sigma$ is a covariant derivative.
4. The difference $\nabla - \nabla'$ is additive on differentiable sections and satisfies $(\nabla - \nabla')(g\sigma)(x) = g(x)\,(\nabla - \nabla')\sigma(x)$.

*Proof.* 1. The zero section is differentiable, and rule 1 with $\sigma = \sigma' = 0$ gives $\nabla 0(x) = 2\,\nabla 0(x)$, so $\nabla 0(x) = 0$. Rule 2 with the constant function $a$ has $da = 0$, which gives $\nabla(a\sigma) = a\,\nabla\sigma$. 2. Put $\nabla'' = g\,\nabla + (1 - g)\,\nabla'$. Additivity is clear. For rule 2, let $h$ be a function differentiable at $x$. Then $\nabla''(h\sigma)(x) = g(x)\bigl(h(x)\,\nabla\sigma(x) + dh(x)\,\sigma(x)\bigr) + (1 - g(x))\bigl(h(x)\,\nabla'\sigma(x) + dh(x)\,\sigma(x)\bigr)$. The coefficients of $dh(x)\,\sigma(x)$ add up to $1$, so this is $h(x)\,\nabla''\sigma(x) + dh(x)\,\sigma(x)$. 3. The term $A\sigma$ is additive and satisfies $A(g\sigma)(x) = g(x)\,A(x)\sigma(x)$, so it adds nothing to the term $dg\,\sigma$ in rule 2. 4. Subtract rule 2 for $\nabla'$ from rule 2 for $\nabla$. The terms $dg(x)\,\sigma(x)$ cancel. $\square$

So the covariant derivatives form an affine space: a difference is a term of order zero, and such a term can be added. The next theorem shows that the difference is a field of linear maps.

**Theorem (The difference is a tensor).** Let $\mathbb{K} = \mathbb{R}$, let $M$ be a finite-dimensional smooth manifold, and let $V$ be a smooth vector bundle with finite-dimensional fiber. Let $\nabla, \nabla'$ be covariant derivatives on $V$ and put $\Phi = \nabla - \nabla'$. If $\sigma$ and $\tau$ are differentiable at $x$ and $\sigma(x) = \tau(x)$, then $\Phi\sigma(x) = \Phi\tau(x)$. So there is a field of linear maps $A(x) : V_x \to L(T_xM, V_x)$ with $\Phi\sigma(x) = A(x)\,\sigma(x)$.

*Proof.* First, $\Phi\sigma(x)$ depends only on the values of $\sigma$ near $x$. Let $\sigma = \tau$ on a neighbourhood $U$ of $x$. Take a smooth bump function $\chi$ with $\chi = 1$ near $x$ and support in $U$. Then $\chi\sigma = \chi\tau$, and by part 4 of the last theorem, $\Phi(\chi\sigma)(x) = \chi(x)\,\Phi\sigma(x) = \Phi\sigma(x)$. The same holds for $\tau$, so $\Phi\sigma(x) = \Phi\tau(x)$.

Now let $\rho = \sigma - \tau$, so $\rho(x) = 0$ and $\Phi\sigma(x) - \Phi\tau(x) = \Phi\rho(x)$ by additivity. A trivialization at $x$ gives smooth sections $e_1, \dots, e_n$ on a neighbourhood $U$ that form a basis of each fiber, and $\rho = \sum_i g_i e_i$ on $U$, with coordinate functions $g_i$ that are differentiable at $x$ and satisfy $g_i(x) = 0$. Multiply by a bump function as above to make the $e_i$ and $g_i$ global. Then near $x$,
$$\Phi\rho(x) = \sum_i g_i(x)\,\Phi e_i(x) = 0.$$
Define $A(x)v = \Phi\sigma_v(x)$, where $\sigma_v$ is a differentiable section with $\sigma_v(x) = v$, for example $\sum_i v_i e_i$. By the first part, $A(x)$ does not depend on the choice of $\sigma_v$, and it is linear because $\Phi$ is additive and commutes with constants. $\square$

::: mathlib
`CovariantDerivative.difference` · `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic`

`CovariantDerivative.difference cov cov'` is the field `Π x, V x →L[𝕜] TangentSpace I x →L[𝕜] V x` of the theorem, under `[CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]`, and `IsCovariantDerivativeOn.difference_apply` evaluates it on a differentiable section. The step "the value at $x$ depends only on $\sigma(x)$" is the structure `TensorialAt` of `Mathlib.Geometry.Manifold.VectorBundle.Tensoriality`, with the construction `TensorialAt.mkHom`, and Section 5 of this chapter proves it in full. The operations are `CovariantDerivative.affineCombination` and `CovariantDerivative.addOneForm`.

<?decl CovariantDerivative.difference?>
<?decl IsCovariantDerivativeOn.difference_apply?>
<?decl TensorialAt.mkHom?>
<?decl CovariantDerivative.affineCombination?>
<?decl CovariantDerivative.addOneForm?>
:::

**Theorem (The torsion is a tensor).** Let $\nabla$ be a covariant derivative on $TM$, and let $X, Y$ be differentiable vector fields. Then $T(X, Y) = -T(Y, X)$, and $T(gX, Y) = g\,T(X, Y) = T(X, gY)$ for each differentiable function $g$.

*Proof.* Antisymmetry is clear from the definition and the antisymmetry of the bracket. By rule 2 and the Leibniz rule of the bracket in the second argument, $[X, gY] = (Xg)\,Y + g\,[X, Y]$ (Section 1, Exercise 3),
$$T(X, gY) = g\,\nabla_X Y + (Xg)\,Y - g\,\nabla_Y X - (Xg)\,Y - g\,[X, Y] = g\,T(X, Y).$$
The term $\nabla_{gY}X = g\,\nabla_Y X$ holds because $\nabla X(x)$ is linear. The first argument follows by antisymmetry. $\square$

The argument of the theorem on differences then shows that $T(X, Y)(x)$ depends only on $X(x)$ and $Y(x)$, so the torsion is a field of bilinear maps on the tangent spaces.

::: mathlib
`CovariantDerivative.torsion` · `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion`

`cov.torsion x` is a continuous bilinear map on `TangentSpace I x`, under `[FiniteDimensional 𝕜 E]`, `[CompleteSpace E]` and `[IsManifold I 2 M]`. `torsion_apply` gives `cov.torsion x (X x) (Y x) = cov Y x (X x) - cov X x (Y x) - mlieBracket I X Y x` for differentiable fields, which is $\nabla_X Y - \nabla_Y X - [X, Y]$ in the argument order of Mathlib. `torsion_eq_zero_iff` characterizes the torsion-free covariant derivatives.

<?decl CovariantDerivative.torsion?>
<?decl CovariantDerivative.torsion_apply?>
<?decl CovariantDerivative.torsion_eq_zero_iff?>
:::

**Theorem (Koszul formula and uniqueness).** Let $M$ be a Riemannian manifold and let $\nabla$ be a Levi-Civita connection. For differentiable vector fields $X, Y, Z$,
$$2\langle \nabla_X Y, Z \rangle = X\langle Y, Z \rangle + Y\langle Z, X \rangle - Z\langle X, Y \rangle - \langle Y, [X, Z] \rangle - \langle Z, [Y, X] \rangle + \langle X, [Z, Y] \rangle.$$
So two Levi-Civita connections agree on differentiable vector fields.

*Proof.* Apply the compatibility three times:
$$X\langle Y, Z \rangle = \langle \nabla_X Y, Z \rangle + \langle Y, \nabla_X Z \rangle,\quad Y\langle Z, X \rangle = \langle \nabla_Y Z, X \rangle + \langle Z, \nabla_Y X \rangle,\quad Z\langle X, Y \rangle = \langle \nabla_Z X, Y \rangle + \langle X, \nabla_Z Y \rangle.$$
Add the first two and subtract the third. The result is
$$\langle \nabla_X Y, Z \rangle + \langle Y, \nabla_X Z - \nabla_Z X \rangle + \langle Z, \nabla_Y X \rangle + \langle X, \nabla_Y Z - \nabla_Z Y \rangle.$$
The torsion is $0$, so $\nabla_X Z - \nabla_Z X = [X, Z]$, $\nabla_Y Z - \nabla_Z Y = [Y, Z]$ and $\nabla_Y X = \nabla_X Y + [Y, X]$. Put these in, and use $[Y, Z] = -[Z, Y]$. This gives the formula. For uniqueness, let $\nabla'$ be a second Levi-Civita connection. The right side of the formula does not contain $\nabla$, so $\langle \nabla_X Y - \nabla'_X Y, Z \rangle = 0$ at $x$ for each differentiable $Z$. Each vector of $T_xM$ is the value at $x$ of a differentiable field, for example a constant field in a chart multiplied by a bump function. The metric is positive definite on $T_xM$, so $\nabla_X Y(x) = \nabla'_X Y(x)$. The value depends only on $X(x)$, so $\nabla Y(x) = \nabla' Y(x)$. $\square$

::: mathlib
`CovariantDerivative.IsLeviCivitaConnection.uniqueness` · `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`

`CovariantDerivative.IsMetricCompatible` is defined for a covariant derivative on a Riemannian bundle over $\mathbb{R}$, and `isMetricCompatible_iff` turns it into the product rule of the definition. `IsLeviCivitaConnection` is the structure with the fields `isMetricCompatible` and `torsion`. `IsLeviCivitaConnection.apply_eq` is the formula of Koszul, and `uniqueness` gives `cov Y x X₀ = cov' Y x X₀` when `Y` is differentiable at `x`. The hypothesis on `Y` is necessary, because the value on other sections is free. `leviCivitaConnection I M` defines a connection by the formula of Koszul, and `isLeviCivitaConnection_leviCivitaConnection` proves that it is a Levi-Civita connection, under `[FiniteDimensional ℝ E]`.

<?decl CovariantDerivative.IsLeviCivitaConnection.uniqueness?>
<?decl CovariantDerivative.IsMetricCompatible?>
<?decl CovariantDerivative.isMetricCompatible_iff?>
<?decl CovariantDerivative.IsLeviCivitaConnection?>
<?decl CovariantDerivative.IsLeviCivitaConnection.apply_eq?>
<?decl CovariantDerivative.leviCivitaConnection?>
<?decl CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection?>
:::

### Examples

**Example (The flat derivative).** Let $M$ be an open set of $E$ and $V = M \times F$ the trivial bundle. Then $\nabla\sigma(x) = D\sigma(x)$ is a covariant derivative: rule 1 is the additivity of $D$, and rule 2 is the product rule $D(g\sigma)(x)v = g(x)\,D\sigma(x)v + (Dg(x)v)\,\sigma(x)$. For $F = E$ and $V = TM$, its torsion is $DY \cdot X - DX \cdot Y - [X, Y] = 0$, by the formula of the bracket in Section 1. With the Euclidean inner product on $E = \mathbb{R}^n$, the product rule $D\langle Y, Z \rangle\,X = \langle DY \cdot X, Z \rangle + \langle Y, DZ \cdot X \rangle$ is the compatibility. So the flat derivative is the Levi-Civita connection of $\mathbb{R}^n$.

**Example (Adding a one-form).** On the trivial line bundle $\mathbb{R} \times \mathbb{R}$ over $\mathbb{R}$, let $a \in \mathbb{R}$ and $\nabla\sigma = \sigma' + a\sigma$, that is, $A = a\,dt$ in part 3 of the theorem on operations. A section is *parallel* if $\nabla\sigma = 0$. The parallel sections are $\sigma(t) = c\,\operatorname{exp}(-at)$, and not the constants. So the bundle does not determine the covariant derivative, and $\nabla - \nabla_{\mathrm{flat}}$ is the field $A$ of the theorem on differences.

**Example (Torsion of a modified derivative).** On $\mathbb{R}^2$, let $u \in \mathbb{R}^2$ and $\nabla_X Y = DY \cdot X + \langle u, X \rangle\,Y$. By part 3 this is a covariant derivative. Its torsion is $T(X, Y) = \langle u, X \rangle\,Y - \langle u, Y \rangle\,X$. For $u = e_1$, $T(e_1, e_2) = e_2 \neq 0$. In general, $\nabla_X Y = DY \cdot X + B(X, Y)$ for a bilinear $B$ has the torsion $B(X, Y) - B(Y, X)$, so it is torsion free if and only if $B$ is symmetric.

**Example (A metric on the line).** On $M = \mathbb{R}$ with the metric $\langle v, w \rangle_t = \lambda(t)^2\,vw$ for a smooth $\lambda > 0$, a covariant derivative on $TM$ is $\nabla_{\partial_t}\partial_t = \kappa\,\partial_t$ for a function $\kappa$. On a line the torsion is $0$, because it is antisymmetric and the space is one-dimensional. The compatibility with $X = Y = Z = \partial_t$ gives $(\lambda^2)' = 2\lambda^2\,\kappa$. So $\kappa = \lambda'/\lambda$, and this is the Levi-Civita connection. The formula of Koszul gives the same: $2\lambda^2\,\kappa = (\lambda^2)'$.

### The library around it

The file `CovariantDerivative.Basic` also has the unbundled theory on a set, which the bundled one uses, and the class `ContMDiffCovariantDerivativeOn` of covariant derivatives that take $C^{k+1}$ sections to $C^k$ sections of $L(TM, V)$. The module docstring states that the dependence of $\nabla_X\sigma(x)$ on the germ of $\sigma$ is proved there, and that the stronger result, the dependence only on the $1$-jet, is to come. The Riemannian metrics come from Section 5 of Chapter 5, through the classes `IsContMDiffRiemannianBundle`.

Common errors of a learner:

- Reading `cov σ x v` as $\nabla_\sigma v$. The section comes first and the direction last.
- Expecting a covariant derivative to be determined by the bundle. The examples above show a family of them on the trivial line bundle.
- Using the uniqueness theorem for a field that is not differentiable. Its value there is free.

### Exercises

1. (A) Show from the two rules that $\nabla(-\sigma) = -\nabla\sigma$ for a differentiable section $\sigma$.
2. (A) For $\nabla\sigma = \sigma' + a\sigma$ on the trivial line bundle over $\mathbb{R}$, check rule 2 directly, and find the parallel section with $\sigma(0) = 1$.
3. (A) Show that the flat derivative of the first example is a `CovariantDerivative` in the sense of the definition, and compute $\nabla_X\sigma$ for $X = \partial_x$ and $\sigma(x, y) = (xy, x^2)$ on $\mathbb{R}^2$.
4. (B) Show that $g\,\nabla + (1 - g)\,\nabla'$ is compatible with a metric when $\nabla$ and $\nabla'$ are.
5. (B) Prove that the torsion is tensorial in the first argument directly, with the Leibniz rule $[gX, Y] = -(Yg)\,X + g\,[X, Y]$.
6. (B) For $\lambda(t) = \operatorname{exp}(t)$ in the last example, compute $\kappa$, and find the curves $\gamma$ with $\nabla_{\gamma'}\gamma' = 0$, that is, $\gamma'' + \kappa(\gamma)\,(\gamma')^2 = 0$.
7. (B) For the flat derivative on $\mathbb{R}^n$ with the Euclidean metric, check the formula of Koszul with constant fields $X, Y, Z$.
8. (C) Let $M$ be a finite-dimensional Riemannian manifold. Define $\nabla_X Y(x)$ by the formula of Koszul and the nondegeneracy of the metric. Show that the right side is linear over functions in $Z$, and that $\nabla$ satisfies rule 2 in $Y$.

### Notes and history

The definition by the two rules is often called a Koszul connection, and the Mathlib docstring uses this name. The term Levi-Civita connection refers to the unique torsion-free connection that is compatible with a Riemannian metric. In a chart, a covariant derivative on $TM$ is given by the coefficients $c^k_{ij}$ with $\nabla_{\partial_i}\partial_j = \sum_k c^k_{ij}\,\partial_k$, the Christoffel symbols. The torsion vanishes if and only if they are symmetric in $i$ and $j$, as in the third example. Mathlib avoids coordinates and uses tensoriality to pass from operations on sections to fields of linear maps.

### Reference

<?reference?>

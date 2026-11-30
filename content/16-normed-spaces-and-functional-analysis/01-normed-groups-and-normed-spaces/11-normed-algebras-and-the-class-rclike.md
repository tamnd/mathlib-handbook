---
title: Normed algebras, the class RCLike and norms built from axioms
kind: theory
modules:
  - Mathlib.Analysis.Normed.Module.Basic
  - Mathlib.Analysis.RCLike.Basic
  - Mathlib.Analysis.Normed.Lp.WithLp
  - Mathlib.Analysis.Normed.Lp.lpSpace
explains:
  E3: [NormedAlgebra, RCLike]
  E2: [NormedAddCommGroup.ofCore, NormedSpace.ofCore, WithLp.toLp, WithLp.ofLp, lp.inftyNormedRing, lp.inftyNormedAlgebra, lp.inftyStarRing, lp.inftyCStarRing]
  E1: auto
lower:
  NormedAddCommGroup.ofCore: "a constructor: it builds the class NormedAddCommGroup from the textbook axioms in NormedSpace.Core"
  NormedSpace.ofCore: "a constructor: it builds the instance NormedSpace from NormedSpace.Core, together with NormedAddCommGroup.ofCore"
  WithLp.toLp: "the constructor of the type synonym WithLp, the E2 structure of Section 2 behind PiLp"
  WithLp.ofLp: "the projection out of the type synonym WithLp, the inverse of WithLp.toLp"
  lp.inftyNormedRing: "an instance: the pointwise product on the bounded families lp B infinity, an example of a normed ring"
  lp.inftyNormedAlgebra: "an instance: the bounded families in normed algebras form a normed algebra, an example of NormedAlgebra"
  lp.inftyStarRing: "an instance: the pointwise star operation on the bounded families lp B infinity"
  lp.inftyCStarRing: "an instance: the bounded families in C*-rings form a C*-ring, an example of the CStarRing of Chapter 12"
families: []
requires: [V02, V07, V13, V15]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Normed algebras, the class RCLike and norms built from axioms

### Overview

Section 2 put a norm on a vector space. Many spaces of analysis also have a product: the continuous functions on a compact space, the square matrices, the bounded operators on a Banach space. A normed algebra is a normed space with a product that is compatible with the norm, and Chapter 9 builds the theory of Banach algebras on this definition. The scalar fields $\mathbb{R}$ and $\mathbb{C}$ are themselves normed algebras over $\mathbb{R}$, and Mathlib uses this fact in the class `RCLike`, which states the common properties of the two fields. This section defines both classes and proves their first properties. In particular it proves that a field of the class `RCLike` is isometrically isomorphic to $\mathbb{R}$ or to $\mathbb{C}$.

The section then treats two tools to build normed structures. The first starts from the axioms of a textbook (a norm with the triangle inequality, homogeneity and separation) and produces the classes of Mathlib. The second is the type synonym `WithLp`, which lets one type carry a second norm. The last theorem applies the definitions to the space $\ell^\infty$ of bounded families with values in normed algebras.

### Definitions

**Definition (Normed algebra).** Let $K$ be a normed field. A *normed algebra* over $K$ is an algebra $A$ over $K$ with a seminorm that makes $A$ a seminormed ring, so $\|ab\| \le \|a\|\,\|b\|$, and a normed space over $K$, so $\|c a\| \le |c|\,\|a\|$ for $c \in K$ and $a \in A$.

The two inequalities say that the product and the scalar multiplication are continuous, with explicit bounds. The definition does not ask $\|1\| = 1$. The usual algebras satisfy it, and Mathlib states it in the separate class `NormOneClass`. Theorem 1 below shows that $\|1\|$ controls the norm of the scalars inside $A$.

::: mathlib
`NormedAlgebra` · `Mathlib.Analysis.Normed.Module.Basic`

`NormedAlgebra 𝕜 𝕜'` takes `[NormedField 𝕜] [SeminormedRing 𝕜']`, extends `Algebra 𝕜 𝕜'` and adds the field `norm_smul_le : ‖r • x‖ ≤ ‖r‖ * ‖x‖`. The instance `NormedAlgebra.toNormedSpace` gives the normed space. A non-unital normed algebra is not a class: it is written with `NormedSpace`, `SMulCommClass` and `IsScalarTower` on a `NonUnitalSeminormedRing`.

<?decl NormedAlgebra?>
:::

**Definition (The class RCLike).** A field $K$ is *of the class* `RCLike` when it is a complete normed field and a normed algebra over $\mathbb{R}$, with a conjugation $z \mapsto \bar z$, two additive maps $\operatorname{re}, \operatorname{im} : K \to \mathbb{R}$ and an element $I \in K$ that satisfy the formulas of $\mathbb{C}$:

1. $z = \operatorname{re} z + (\operatorname{im} z)\, I$, with $\operatorname{re} r = r$ and $\operatorname{im} r = 0$ for real $r$;
2. $I = 0$ or $I^2 = -1$, $\operatorname{re} I = 0$, and $(\operatorname{im} z)(\operatorname{im} I) = \operatorname{im} z$;
3. $\operatorname{re}(zw) = \operatorname{re} z \operatorname{re} w - \operatorname{im} z \operatorname{im} w$ and $\operatorname{im}(zw) = \operatorname{re} z \operatorname{im} w + \operatorname{im} z \operatorname{re} w$;
4. $\operatorname{re} \bar z = \operatorname{re} z$, $\operatorname{im} \bar z = -\operatorname{im} z$;
5. $\|z\|^2 = (\operatorname{re} z)^2 + (\operatorname{im} z)^2$.

The class exists to prove a theorem once for the real and the complex case. An inner product, the theorem of Hahn and Banach and the spectral theorem have the same proof over $\mathbb{R}$ and $\mathbb{C}$, with $\operatorname{re}$, $\operatorname{im}$ and the conjugation. Over $\mathbb{R}$ these are the identity, zero and the identity, and the proof for $\mathbb{C}$ specializes to a proof for $\mathbb{R}$. Theorem 2 shows that the class has no other members, up to an isometric isomorphism.

::: mathlib
`RCLike` · `Mathlib.Analysis.RCLike.Basic`

`RCLike K` extends `DenselyNormedField K`, `StarRing K`, `NormedAlgebra ℝ K` and `CompleteSpace K`. The fields `re`, `im` and `I` are data, and the axioms are the fields with the suffix `_ax`, such as `norm_sq_eq_def_ax`. The public lemmas drop the suffix: `RCLike.re_add_im`, `RCLike.norm_sq_eq_def`, `RCLike.I_mul_I`. The conjugation is `starRingEnd K`. The instances are `Real.instRCLike` and `Complex.instRCLike`. The parameter `K` is a `semiOutParam`, so Lean can find `K` from the instances of other classes.

<?decl RCLike?>
:::

**Definition (A normed space from the axioms of a textbook).** Let $E$ be a vector space over a normed field $K$ and $\|\cdot\| : E \to \mathbb{R}$ a function with $\|x\| \ge 0$, $\|cx\| = |c|\,\|x\|$, $\|x + y\| \le \|x\| + \|y\|$ and $\|x\| = 0 \iff x = 0$. These are the axioms of a norm in a textbook. Section 1 explains that a normed group of Mathlib carries a metric as data. So a norm on a new type needs a construction that defines the metric $d(x, y) = \|y - x\|$ from the norm and proves the axioms of a normed group and of a normed space.

::: mathlib
`NormedAddCommGroup.ofCore` · `Mathlib.Analysis.Normed.Module.Basic`

The structure `NormedSpace.Core 𝕜 E` holds the four axioms as fields: `norm_nonneg`, `norm_smul`, `norm_triangle` and `norm_eq_zero_iff`. From such a core, `NormedAddCommGroup.ofCore` builds a `NormedAddCommGroup E` with a new metric, uniformity and topology. It must not be used on a type that already has a metric. The variants `NormedAddCommGroup.ofCoreReplaceTopology` and `NormedAddCommGroup.ofCoreReplaceAll` take a proof that the new structure agrees with the old one.

<?decl NormedAddCommGroup.ofCore?>
:::

::: mathlib
`NormedSpace.ofCore` · `Mathlib.Analysis.Normed.Module.Basic`

`NormedSpace.ofCore core : NormedSpace 𝕜 E` for a `SeminormedAddCommGroup E` with a `Module 𝕜 E`. Its proof of `norm_smul_le` is the field `norm_smul` of the core. Use it after `NormedAddCommGroup.ofCore` with the same core.

<?decl NormedSpace.ofCore?>
:::

**Definition (The maps in and out of `WithLp`).** Section 2 defines the type `WithLp p V`, a copy of $V$ that carries the $p$-norm. The copy comes with two inverse bijections: $\mathrm{toLp} : V \to \mathrm{WithLp}\, p\, V$ and $\mathrm{ofLp} : \mathrm{WithLp}\, p\, V \to V$. They are the identity of the underlying vectors. They change only the type, and so the norm and the topology that Lean uses.

::: mathlib
`WithLp.toLp` · `Mathlib.Analysis.Normed.Lp.WithLp`

`WithLp.toLp p : V → WithLp p V` is the constructor of the structure `WithLp`. The lemma `WithLp.toLp_ofLp` states `toLp p x.ofLp = x`. On a `PiLp` space the pair of maps is the continuous linear equivalence `PiLp.continuousLinearEquiv`, so a vector of `ι → ℝ` with the sup norm becomes a vector of `EuclideanSpace ℝ ι` by `toLp 2`.

<?decl WithLp.toLp?>
:::

::: mathlib
`WithLp.ofLp` · `Mathlib.Analysis.Normed.Lp.WithLp`

`WithLp.ofLp : WithLp p V → V` is the projection of the structure, and `WithLp.ofLp_toLp` states `(toLp p x).ofLp = x`. The pair forms the equivalence `WithLp.equiv p V`. For `f : PiLp p β` the coordinate `i` is `f.ofLp i`.

<?decl WithLp.ofLp?>
:::

### Theorems and proofs

**Theorem 1 (First properties of a normed algebra).** Let $A$ be a normed algebra over a normed field $K$, and write $c \cdot 1$ for the image of $c \in K$ in $A$.

1. $\|c \cdot 1\| = |c|\,\|1\|$ for each $c \in K$.
2. If $\|1\| = 1$, the map $c \mapsto c \cdot 1$ is an isometry of $K$ into $A$.
3. The product $A \times A \to A$ is continuous.

*Proof.* (1) The axiom gives $\|c \cdot 1\| \le |c|\,\|1\|$. Section 2 shows that over a normed field the inequality $\|ca\| \le |c|\,\|a\|$ implies the equality: for $c \ne 0$, $\|a\| = \|c^{-1}(ca)\| \le |c|^{-1}\|ca\|$, and for $c = 0$ both sides are $0$. Take $a = 1$.

(2) By (1), $\|c \cdot 1 - d \cdot 1\| = \|(c - d) \cdot 1\| = |c - d|$. So the map keeps distances.

(3) Write $a'b' - ab = (a' - a)b' + a(b' - b)$. Then $\|a'b' - ab\| \le \|a' - a\|\,(\|b\| + \|b' - b\|) + \|a\|\,\|b' - b\|$, and the right side tends to $0$ when $a' \to a$ and $b' \to b$. $\square$

Part 2 fails without $\|1\| = 1$. The counterexample in the Examples gives $\mathbb{R}$ the norm $2|x|$.

::: mathlib
`norm_algebraMap` · `Mathlib.Analysis.Normed.Module.Basic`

`‖algebraMap 𝕜 𝕜' x‖ = ‖x‖ * ‖1‖`, part 1. Under `[NormOneClass 𝕜']` the form `norm_algebraMap'` gives `‖x‖`, and `algebraMap_isometry` gives part 2. Each normed field is a normed algebra over itself by `NormedAlgebra.id`.

<?decl norm_algebraMap?>
:::

**Theorem 2 (A field of the class RCLike is $\mathbb{R}$ or $\mathbb{C}$).** Let $K$ be of the class `RCLike`. Then:

1. $z \bar z = \|z\|^2$ for each $z \in K$, and $z^{-1} = \bar z / \|z\|^2$ for $z \ne 0$;
2. if $I = 0$, then $r \mapsto r \cdot 1$ is an isometric isomorphism of fields $\mathbb{R} \to K$;
3. if $I \ne 0$, then $a + bi \mapsto a + bI$ is an isometric isomorphism of fields $\mathbb{C} \to K$.

*Proof.* First, if $I = 0$ then $\operatorname{im} I = 0$, and axiom 2 gives $\operatorname{im} z = (\operatorname{im} z)(\operatorname{im} I) = 0$ for each $z$. If $I \ne 0$, then $I^2 = -1$. Also $(\operatorname{im} I)^2 = \operatorname{im} I$ by axiom 2 with $z = I$, so $\operatorname{im} I$ is $0$ or $1$. It is not $0$: else $\|I\|^2 = (\operatorname{re} I)^2 + (\operatorname{im} I)^2 = 0$ by axiom 5, and $I = 0$. So $\operatorname{im} I = 1$.

(1) Write $x = \operatorname{re} z$ and $y = \operatorname{im} z$. By axiom 1 applied to $\bar z$ and axiom 4, $\bar z = x - yI$. So $z \bar z = (x + yI)(x - yI) = x^2 - y^2 I^2$. If $I^2 = -1$ this is $x^2 + y^2$. If $I = 0$ then $y = 0$, and this is $x^2 = x^2 + y^2$. In both cases axiom 5 gives $z \bar z = \|z\|^2$. For $z \ne 0$, $\|z\| \ne 0$, and $z \cdot \bar z / \|z\|^2 = 1$.

(2) The map $r \mapsto r \cdot 1$ is a ring homomorphism, since $K$ is an algebra over $\mathbb{R}$. It is injective, since $\operatorname{re}(r \cdot 1) = r$. It is surjective, since $z = \operatorname{re} z + 0 \cdot I = (\operatorname{re} z) \cdot 1$. By axiom 5, $\|r \cdot 1\|^2 = r^2$, so it is an isometry.

(3) Put $\varphi(a + bi) = a + bI$. It is additive, and $\varphi((a + bi)(c + di)) = (ac - bd) + (ad + bc)I = (a + bI)(c + dI)$, since $I^2 = -1$. So $\varphi$ is a ring homomorphism. By axiom 3 with $\operatorname{re} b = b$, $\operatorname{im} b = 0$, $\operatorname{re} I = 0$ and $\operatorname{im} I = 1$: $\operatorname{re}(bI) = 0$ and $\operatorname{im}(bI) = b$. So $\operatorname{re} \varphi(a + bi) = a$ and $\operatorname{im} \varphi(a + bi) = b$. This gives the injectivity, and axiom 5 gives $\|\varphi(a + bi)\|^2 = a^2 + b^2 = |a + bi|^2$. Axiom 1 gives the surjectivity. $\square$

The theorem explains the design. A proof for an arbitrary `RCLike` field is a proof for $\mathbb{C}$ that uses only the axioms, and it gives a proof for $\mathbb{R}$ at the same time.

::: mathlib
`RCLike.mul_conj` · `Mathlib.Analysis.RCLike.Basic`

`z * conj z = ↑‖z‖ ^ 2`, part 1, with the companion `RCLike.inv_def` for the inverse. The case split of the proof is `RCLike.I_eq_zero_or_im_I_eq_one`. Mathlib does not state parts 2 and 3 as isomorphisms. It states the consequence `RCLike.finrank_le_two`: $K$ has dimension at most $2$ over $\mathbb{R}$.

<?decl RCLike.mul_conj?>
:::

**Theorem 3 (The bounded families in normed algebras).** Let $(B_i)_{i \in I}$ be normed rings with $\|1\| = 1$, and let $\ell^\infty(B)$ be the bounded families $f = (f_i)$ with $\|f\|_\infty = \sup_i \|f_i\|$ and the pointwise product.

1. $\ell^\infty(B)$ is a normed ring.
2. If each $B_i$ is a normed algebra over $K$, then $\ell^\infty(B)$ is a normed algebra over $K$.
3. If each $B_i$ has an involution $*$ with $\|a^*\| = \|a\|$, then $(f^*)_i = (f_i)^*$ defines an involution of $\ell^\infty(B)$ with $\|f^*\|_\infty = \|f\|_\infty$.
4. If also $\|a^* a\| = \|a\|^2$ in each $B_i$, then $\|f^* f\|_\infty = \|f\|_\infty^2$.

*Proof.* (1) For each $i$, $\|f_i g_i\| \le \|f_i\|\,\|g_i\| \le \|f\|_\infty \|g\|_\infty$. So $fg$ is bounded and $\|fg\|_\infty \le \|f\|_\infty \|g\|_\infty$. The unit $(1)_i$ is bounded, since $\|1\| = 1$ in each $B_i$. The ring axioms hold pointwise.

(2) $\|(cf)_i\| = \|c f_i\| \le |c|\,\|f_i\|$, and the supremum over $i$ gives $\|cf\|_\infty \le |c|\,\|f\|_\infty$. The algebra axioms hold pointwise.

(3) $\|(f_i)^*\| = \|f_i\|$ for each $i$, so $f^*$ is bounded with the same supremum.

(4) $\|f^* f\|_\infty = \sup_i \|f_i^* f_i\| = \sup_i \|f_i\|^2 = (\sup_i \|f_i\|)^2$, since $t \mapsto t^2$ is increasing on $[0, \infty)$ and continuous. $\square$

Part 4 is the C*-identity of Chapter 12. So $\ell^\infty$ of a family of C*-algebras is again a C*-algebra.

::: mathlib
`lp.inftyNormedRing` · `Mathlib.Analysis.Normed.Lp.lpSpace`

The instance `NormedRing (lp B ⊤)` for `[∀ i, NormedRing (B i)] [∀ i, NormOneClass (B i)]`, part 1. The product is pointwise by `lp.infty_coeFn_mul`, and the unit by `lp.infty_coeFn_one`.

<?decl lp.inftyNormedRing?>
:::

::: mathlib
`lp.inftyNormedAlgebra` · `Mathlib.Analysis.Normed.Lp.lpSpace`

The instance `NormedAlgebra 𝕜 (lp B ⊤)` when each `B i` is a `NormedAlgebra 𝕜 (B i)` with `NormOneClass`, part 2.

<?decl lp.inftyNormedAlgebra?>
:::

::: mathlib
`lp.inftyStarRing` · `Mathlib.Analysis.Normed.Lp.lpSpace`

The instance `StarRing (lp B ⊤)` for non-unital normed rings `B i` with `StarRing` and `NormedStarGroup`, part 3. The class `NormedStarGroup` asks that the star operation keeps the norm.

<?decl lp.inftyStarRing?>
:::

::: mathlib
`lp.inftyCStarRing` · `Mathlib.Analysis.Normed.Lp.lpSpace`

The instance `CStarRing (lp B ⊤)` when each `B i` is a `CStarRing`, part 4. The class `CStarRing` asks the C*-identity of part 4.

<?decl lp.inftyCStarRing?>
:::

### Examples

**Example (The complex numbers over the reals).** The field $\mathbb{C}$ is a normed algebra over $\mathbb{R}$, with $r \cdot z = rz$ and $|rz| = |r|\,|z|$. Here $\|1\| = 1$, and Theorem 1 says that $r \mapsto r + 0i$ is an isometry of $\mathbb{R}$ into $\mathbb{C}$. With $\operatorname{re}(a + bi) = a$, $\operatorname{im}(a + bi) = b$, $I = i$ and the complex conjugation, the five axioms of `RCLike` are the usual formulas of complex arithmetic. For $z = 3 + 4i$: $z \bar z = 9 + 16 = 25 = |z|^2$ and $z^{-1} = (3 - 4i)/25$.

**Example (The reals as a field of the class RCLike).** On $\mathbb{R}$ put $\operatorname{re} = \mathrm{id}$, $\operatorname{im} = 0$, $I = 0$ and $\bar z = z$. Axiom 1 reads $z = z + 0 \cdot 0$, axiom 2 holds with $I = 0$, axiom 3 is $\operatorname{re}(zw) = zw$, and axiom 5 is $|z|^2 = z^2$. Theorem 2 then gives $z \bar z = z^2 = |z|^2$, and a theorem proved for every `RCLike` field holds for $\mathbb{R}$ with no new proof.

**Example (Operators and matrices).** Let $E$ be a normed space over $K$ with $E \ne 0$. The bounded operators $E \to E$ with the operator norm of Chapter 2 form a normed algebra over $K$: $\|ST\| \le \|S\|\,\|T\|$ and $\|cT\| = |c|\,\|T\|$. The identity has norm $1$, so $c \mapsto c \cdot \mathrm{id}$ is an isometry, and $\|3\,\mathrm{id}\| = 3$. The $n \times n$ matrices over $K$ with the operator norm of $\|\cdot\|_\infty$ on $K^n$ are the case $E = K^n$.

**Example (The bounded sequences).** In $\ell^\infty(\mathbb{N}, \mathbb{C})$ let $f_n = i^n (1 + 1/(n+1))$. Then $\|f\|_\infty = 2$, attained at $n = 0$. The product $\bar f f$ has terms $|f_n|^2 = (1 + 1/(n+1))^2$, with supremum $4 = \|f\|_\infty^2$, as part 4 of Theorem 3 says.

**Example (A norm defined by hand).** On $\mathbb{R}^2$ put $\|(x, y)\| = |x| + 2|y|$. It is nonnegative, homogeneous, satisfies the triangle inequality term by term, and vanishes only at $0$. These are the four fields of `NormedSpace.Core ℝ`. On a new type that is a copy of $\mathbb{R}^2$ with no metric, `NormedAddCommGroup.ofCore` and `NormedSpace.ofCore` then give a normed space with $d((1, 0), (0, 1)) = \|(-1, 1)\| = 3$.

**Counterexample (A normed algebra with $\|1\| \ne 1$).** Give $\mathbb{R}$ the norm $\|x\| = 2|x|$. Then $\|xy\| = 2|x||y| \le 4|x||y| = \|x\|\,\|y\|$, and $\|cx\| = |c|\,\|x\|$. So this is a normed algebra over $\mathbb{R}$ with $\|1\| = 2$. The map $c \mapsto c \cdot 1$ multiplies distances by $2$, so it is not an isometry, and part 2 of Theorem 1 needs $\|1\| = 1$.

### The library around it

- `NormedAlgebra`: the class of a normed algebra over a normed field, with the field `norm_smul_le`.
- `RCLike`: the class of the fields $\mathbb{R}$ and $\mathbb{C}$, with the API in Section 6.
- `NormedAddCommGroup.ofCore`: a normed group from the axioms of a textbook in `NormedSpace.Core`.
- `NormedSpace.ofCore`: the normed space from the same core.
- `WithLp.toLp`: the map from `V` into the copy `WithLp p V` with the $p$-norm.
- `WithLp.ofLp`: the map back from `WithLp p V` to `V`.
- `lp.inftyNormedRing`, `lp.inftyNormedAlgebra`, `lp.inftyStarRing` and `lp.inftyCStarRing`: the instances of Theorem 3 on `lp B ⊤`.

The bounded continuous functions with values in a normed algebra form a normed algebra by `BoundedContinuousFunction.instNormedAlgebra`, and the continuous linear maps of a normed space by `ContinuousLinearMap.toNormedAlgebra`. The square matrices have several norms, and `Matrix.linftyOpNormedAlgebra` is a definition and not an instance, for the reason of Section 1: one type cannot carry two norms as instances. The seminormed form of the core is `SeminormedSpace.Core`, used by `SeminormedAddCommGroup.ofCore`.

Common errors of a learner:

- Expecting $\|1\| = 1$ in a `NormedAlgebra`. Add `[NormOneClass A]`.
- Using `NormedAddCommGroup.ofCore` on a type that already has a topology, such as a subtype of `ℝ`. It creates a second topology. Use `NormedAddCommGroup.ofCoreReplaceTopology`.
- Writing `x : WithLp p V` where `x : V` is meant. The maps `toLp` and `ofLp` must appear.

### Exercises

1. (A) Check the five axioms of `RCLike` for $\mathbb{C}$ with $z = 1 + 2i$ and $w = 3 - i$: compute $\operatorname{re}(zw)$, $\operatorname{im}(zw)$ and $\|z\|^2$.
2. (A) Let $A$ be a normed algebra over $\mathbb{R}$ with $\|1\| = 1$. Show that $\|a - c \cdot 1\| \ge |c| - \|a\|$ for $a \in A$ and $c \in \mathbb{R}$.
3. (B) Show that $\ell^\infty(\mathbb{N}, \mathbb{R})$ with the pointwise product has zero divisors, and that the subset $c_0$ of sequences with limit $0$ is a closed ideal.
4. (B) Show that $\|a^n\| \le \|a\|^n$ for $n \ge 1$ in a normed algebra, and find a $2 \times 2$ real matrix $a \ne 0$ with $\|a^2\| < \|a\|^2$ for each norm on the matrices.
5. (B) Let $K$ be of the class `RCLike`. Show that $\overline{zw} = \bar z \bar w$ with the formulas of axioms 3 and 4.
6. (C) Let $A$ be a seminormed ring with $\|1\| \ne 0$ that is an algebra over $\mathbb{R}$. Show that $\|a\|' = \sup\{\|ab\| / \|b\| : \|b\| \ne 0\}$ is a seminorm with $\|1\|' = 1$ and $\|a\|' \le \|a\| \le \|1\|\,\|a\|'$.

### Notes and history

Normed algebras with $\|1\| = 1$ and a complete norm are the Banach algebras, the subject of Chapter 9. The C*-identity $\|a^* a\| = \|a\|^2$ of Theorem 3 is the axiom of the C*-algebras, the subject of Chapter 12, and the theorem of Gelfand and Naimark represents them as algebras of operators. The class `RCLike` follows the habit of the textbooks to write $\mathbb{K}$ for "$\mathbb{R}$ or $\mathbb{C}$" and to give one proof with the real part and the conjugation. The files `Mathlib.Analysis.RCLike.Basic` and `Mathlib.Analysis.Normed.Lp.lpSpace` have the authors Frédéric Dupuis, and Heather Macbeth with Jireh Loreaux.

### Reference

<?reference?>

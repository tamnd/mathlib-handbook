---
title: Constructions of order homomorphisms
kind: theory
modules:
  - Mathlib.Order.Hom.Basic
explains:
  E2: [OrderHom.id, OrderHom.const, OrderHom.fst, OrderHom.snd, OrderHom.prod, OrderHom.diag, OrderHom.prodMap, Pi.evalOrderHom, OrderHom.pi, OrderHom.dual, OrderHomClass, OrderIsoClass, OrderHom.compₘ, OrderHom.prodIso, OrderHom.prodₘ, OrderHom.piIso, OrderHom.curry, OrderHom.onDiag, OrderHom.dualIso]
  E1: auto
lower:
  OrderHom.id: "the identity of the bundled maps, the unit of OrderHom.comp"
  OrderHom.const: "the constant maps, a basic construction on OrderHom"
  OrderHom.fst: "the first projection of the product order, used with OrderHom.prod"
  OrderHom.snd: "the second projection of the product order, used with OrderHom.prod"
  OrderHom.prod: "the pairing of two maps, the data behind OrderHom.prodIso"
  OrderHom.diag: "the pairing of OrderHom.id with itself, used for OrderHom.onDiag"
  OrderHom.prodMap: "the product of two maps, a form of OrderHom.prod with the projections"
  Pi.evalOrderHom: "the projections of a product of a family, used with OrderHom.pi"
  OrderHom.pi: "the pairing for a family of maps, the data behind OrderHom.piIso"
  OrderHom.dual: "the bare bijection behind OrderHom.dualIso"
  OrderHomClass: "the class of all bundled monotone maps, a technical device around OrderHom"
  OrderIsoClass: "the class of all bundled order isomorphisms, a technical device around OrderIso"
  OrderHom.compₘ: "the bundled form of OrderHom.comp as a monotone map in two arguments"
  OrderHom.prodIso: "the universal property of the product order for OrderHom, a routine check"
  OrderHom.prodₘ: "the bundled form of OrderHom.prod as a monotone map in two arguments"
  OrderHom.piIso: "the form of OrderHom.prodIso for a family of orders"
  OrderHom.curry: "the exponential law for OrderHom, a routine check from the product order"
  OrderHom.onDiag: "the composite of the inverse of OrderHom.curry with OrderHom.diag"
  OrderHom.dualIso: "the order form of OrderHom.dual, a routine check from the dual order"
families: []
requires: [V04.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Constructions of order homomorphisms

### Overview

Section 2 defined the order homomorphisms $\alpha \to_o \beta$, the monotone maps as bundled objects, and their composite. This section builds new order homomorphisms from old ones. The constructions are the ones that a set of functions has: the identity, the constant maps, the projections of a product, the pairing of two maps, the evaluation at a point, and the passage to the dual order.

The set $\alpha \to_o \beta$ is itself a preorder with the pointwise order. So each construction can be asked to be monotone in its arguments, and Mathlib gives the constructions in this bundled form too. The main facts are three order isomorphisms. A monotone map into a product is a pair of monotone maps. A monotone map of two variables is a monotone map with values in the monotone maps, which is currying. The monotone maps between the dual orders are the dual of the order of the monotone maps. All proofs are short checks from the definitions of the product order, the pointwise order and the dual order of Chapter 1.

The section ends with the two classes `OrderHomClass` and `OrderIsoClass`. They let one lemma apply to every type of bundled monotone map or order isomorphism in the library.

### Definitions

In this section $\alpha$, $\beta$, $\gamma$ and $\delta$ are preorders. The product $\alpha \times \beta$ has the product order of Chapter 1, Section 1: $(a_1, b_1) \le (a_2, b_2)$ if $a_1 \le a_2$ and $b_1 \le b_2$. For a family $(\pi_i)_{i \in \iota}$ of preorders, the product $\prod_i \pi_i$ has the order $x \le y$ if $x_i \le y_i$ for each $i$. The set $\alpha \to_o \beta$ has the pointwise order $f \le g$ if $f(a) \le g(a)$ for each $a$, by `OrderHom.le_def`.

**Definition (Identity and constant maps).** The *identity* $\mathrm{id} : \alpha \to_o \alpha$ is the map $a \mapsto a$. For $b \in \beta$, the *constant map* $c_b : \alpha \to_o \beta$ sends each $a$ to $b$.

The identity is the unit of the composition: $\mathrm{id} \circ f = f$ and $f \circ \mathrm{id} = f$. The constant maps are monotone because $a_1 \le a_2$ gives $b \le b$. If $b_1 \le b_2$, then $c_{b_1} \le c_{b_2}$ in the pointwise order, so $b \mapsto c_b$ is itself an order homomorphism $\beta \to_o (\alpha \to_o \beta)$.

::: mathlib
`OrderHom.const` · `Mathlib.Order.Hom.Basic`

The term `OrderHom.const α` has type `β →o α →o β`: Mathlib bundles the constant maps as a monotone map of $b$. The simp lemma `OrderHom.const_coe_coe` says that `OrderHom.const α b` coerces to `Function.const α b`.

<?decl OrderHom.const?>
:::

**Definition (Projections and pairing).** The *projections* are $\mathrm{fst} : \alpha \times \beta \to_o \alpha$, $(a, b) \mapsto a$, and $\mathrm{snd} : \alpha \times \beta \to_o \beta$, $(a, b) \mapsto b$. For $f : \alpha \to_o \beta$ and $g : \alpha \to_o \gamma$, the *pairing* $\langle f, g \rangle : \alpha \to_o \beta \times \gamma$ is $a \mapsto (f(a), g(a))$. The *diagonal* is $\Delta = \langle \mathrm{id}, \mathrm{id} \rangle : \alpha \to_o \alpha \times \alpha$, $a \mapsto (a, a)$. For $f : \alpha \to_o \beta$ and $g : \gamma \to_o \delta$, the *product map* $f \times g : \alpha \times \gamma \to_o \beta \times \delta$ is $(a, c) \mapsto (f(a), g(c))$.

Each of these maps is monotone by the definition of the product order. For example, if $a_1 \le a_2$, then $f(a_1) \le f(a_2)$ and $g(a_1) \le g(a_2)$, and these two facts are the statement $\langle f, g \rangle(a_1) \le \langle f, g \rangle(a_2)$.

::: mathlib
`OrderHom.prod` · `Mathlib.Order.Hom.Basic`

The pairing is `f.prod g : α →o β × γ`, and `OrderHom.prod_coe` computes it as `(f x, g x)`. The projections are `OrderHom.fst` and `OrderHom.snd`, and `OrderHom.fst_comp_prod` and `OrderHom.snd_comp_prod` say that they recover $f$ and $g$.

<?decl OrderHom.prod?>
:::

**Definition (Maps into a product of a family).** For $i \in \iota$, the *evaluation* $\mathrm{ev}_i : \prod_j \pi_j \to_o \pi_i$ is $x \mapsto x_i$. For a family of maps $f_i : \alpha \to_o \pi_i$, the *pairing* $\langle f_i \rangle_i : \alpha \to_o \prod_i \pi_i$ is $a \mapsto (f_i(a))_i$.

The evaluation is monotone because $x \le y$ means $x_j \le y_j$ for each $j$, in particular for $j = i$. The pairing is monotone for the same reason. For two orders, these maps are the projections and the pairing above.

::: mathlib
`OrderHom.pi` · `Mathlib.Order.Hom.Basic`

The pairing of a family is `OrderHom.pi f`, with the simp lemma `OrderHom.pi_coe`, and the evaluation is `Pi.evalOrderHom i`. The product of the family is the type `(i : ι) → π i` with its pointwise order.

<?decl OrderHom.pi?>
:::

**Definition (Dual map).** For $f : \alpha \to_o \beta$, the *dual map* $f^{\mathrm{op}} : \alpha^{\mathrm{op}} \to_o \beta^{\mathrm{op}}$ is the same function between the dual orders.

It is monotone: $a \le b$ in $\alpha^{\mathrm{op}}$ means $b \le a$ in $\alpha$, so $f(b) \le f(a)$ in $\beta$, that is $f(a) \le f(b)$ in $\beta^{\mathrm{op}}$. The construction lets each theorem about monotone maps give its dual form.

::: mathlib
`OrderHom.dual` · `Mathlib.Order.Hom.Basic`

The map `OrderHom.dual` is an equivalence `(α →o β) ≃ (αᵒᵈ →o βᵒᵈ)`, a bijection without an order. By `OrderHom.dual_apply_coe`, the dual map is `toDual ∘ f ∘ ofDual`. The lemmas `OrderHom.dual_id` and `OrderHom.dual_comp` say that it keeps identities and composites.

<?decl OrderHom.dual?>
:::

**Definition (Classes of order maps).** A type $F$ of bundled maps from $\alpha$ to $\beta$ is in the class of *order homomorphisms* if each $f \in F$ is monotone. A type $F$ of bundled bijections is in the class of *order isomorphisms* if each $f \in F$ satisfies $f(a) \le f(b) \iff a \le b$.

The library has many types of bundled maps that are monotone: the order homomorphisms, the lattice homomorphisms of Chapter 3, and the homomorphisms of ordered groups. A lemma stated once for a class applies to all of them.

::: mathlib
`OrderHomClass` · `Mathlib.Order.Hom.Basic`

`OrderHomClass F α β` is an abbreviation of `RelHomClass F (· ≤ ·) (· ≤ ·)`, and it needs only `LE α` and `LE β`. For preorders, `OrderHomClass.mono` gives the monotonicity of each `f : F`, and `OrderHom.ofClass` turns `f` into an element of `α →o β`.

<?decl OrderHomClass?>
:::

::: mathlib
`OrderIsoClass` · `Mathlib.Order.Hom.Basic`

`OrderIsoClass F α β` takes an `EquivLike F α β` and has the one field `OrderIsoClass.map_le_map_iff`. The instance `OrderIsoClass.toOrderHomClass` makes each order isomorphism class an order homomorphism class, and `OrderIso.ofClass` turns `f : F` into an element of `α ≃o β`.

<?decl OrderIsoClass?>
:::

### Theorems and proofs

**Proposition (Composition is monotone in both arguments).** Let $g_1 \le g_2$ in $\beta \to_o \gamma$ and $f_1 \le f_2$ in $\alpha \to_o \beta$. Then $g_1 \circ f_1 \le g_2 \circ f_2$. So the composition is an order homomorphism
$$(\beta \to_o \gamma) \to_o \big((\alpha \to_o \beta) \to_o (\alpha \to_o \gamma)\big), \qquad g \mapsto (f \mapsto g \circ f).$$

*Proof.* Let $a \in \alpha$. Since $f_1(a) \le f_2(a)$ and $g_1$ is monotone, $g_1(f_1(a)) \le g_1(f_2(a))$. Since $g_1 \le g_2$, $g_1(f_2(a)) \le g_2(f_2(a))$. Transitivity gives $g_1(f_1(a)) \le g_2(f_2(a))$ for each $a$. For fixed $g$, the case $g_1 = g_2 = g$ shows that $f \mapsto g \circ f$ is monotone. The case $f_1 = f_2$ shows that $g \mapsto (f \mapsto g \circ f)$ is monotone in the pointwise order. $\square$

::: mathlib
`OrderHom.compₘ` · `Mathlib.Order.Hom.Basic`

The bundled composition has type `(β →o γ) →o (α →o β) →o α →o γ`. Mathlib builds it with `OrderHom.curry` from the map `(g, f) ↦ g.comp f`, and `OrderHom.comp_mono` is the inequality of the proposition.

<?decl OrderHom.compₘ?>
:::

**Proposition (Maps into a product).** The map $h \mapsto (\mathrm{fst} \circ h, \mathrm{snd} \circ h)$ is an order isomorphism
$$(\alpha \to_o \beta \times \gamma) \simeq_o (\alpha \to_o \beta) \times (\alpha \to_o \gamma),$$
with inverse $(f, g) \mapsto \langle f, g \rangle$. In particular the pairing $(f, g) \mapsto \langle f, g \rangle$ is monotone in both arguments.

*Proof.* The two maps are inverse: $\mathrm{fst} \circ \langle f, g \rangle = f$ and $\mathrm{snd} \circ \langle f, g \rangle = g$, and $\langle \mathrm{fst} \circ h, \mathrm{snd} \circ h \rangle(a) = h(a)$ for each $a$. For the order, $h_1 \le h_2$ means $h_1(a) \le h_2(a)$ for each $a$. By the product order this is $\mathrm{fst}(h_1(a)) \le \mathrm{fst}(h_2(a))$ and $\mathrm{snd}(h_1(a)) \le \mathrm{snd}(h_2(a))$ for each $a$. This is the statement $(\mathrm{fst} \circ h_1, \mathrm{snd} \circ h_1) \le (\mathrm{fst} \circ h_2, \mathrm{snd} \circ h_2)$ in the product of the two pointwise orders. $\square$

::: mathlib
`OrderHom.prodIso` · `Mathlib.Order.Hom.Basic`

The isomorphism is `OrderHom.prodIso : (α →o β × γ) ≃o (α →o β) × (α →o γ)`, and `OrderHom.prodIso_apply` computes it. The bundled pairing `OrderHom.prodₘ` has type `(α →o β) →o (α →o γ) →o α →o β × γ`, and `OrderHom.prod_mono` is its monotonicity.

<?decl OrderHom.prodIso?>
:::

**Proposition (Maps into a product of a family).** The map $h \mapsto (\mathrm{ev}_i \circ h)_i$ is an order isomorphism
$$\Big(\alpha \to_o \prod_i \pi_i\Big) \simeq_o \prod_i (\alpha \to_o \pi_i),$$
with inverse $(f_i)_i \mapsto \langle f_i \rangle_i$.

*Proof.* The proof is the proof of the previous proposition with an index $i$ in place of the two projections. The maps are inverse because $(\langle f_i \rangle_i(a))_j = f_j(a)$. Both $h_1 \le h_2$ and $(\mathrm{ev}_i \circ h_1)_i \le (\mathrm{ev}_i \circ h_2)_i$ mean $h_1(a)_i \le h_2(a)_i$ for all $a$ and $i$. $\square$

::: mathlib
`OrderHom.piIso` · `Mathlib.Order.Hom.Basic`

The isomorphism is `OrderHom.piIso : (α →o (i : ι) → π i) ≃o ((i : ι) → α →o π i)`. The lemma `OrderHom.piIso_apply` says that its component at $i$ is `(Pi.evalOrderHom i).comp f`.

<?decl OrderHom.piIso?>
:::

**Proposition (Currying).** A function $f : \alpha \times \beta \to \gamma$ is monotone if and only if it is monotone in each variable. The map $f \mapsto (a \mapsto (b \mapsto f(a, b)))$ is an order isomorphism
$$(\alpha \times \beta \to_o \gamma) \simeq_o \big(\alpha \to_o (\beta \to_o \gamma)\big).$$

*Proof.* Let $f$ be monotone. If $b_1 \le b_2$, then $(a, b_1) \le (a, b_2)$, so $f(a, b_1) \le f(a, b_2)$. The same argument works in the first variable. Conversely, let $f$ be monotone in each variable and let $(a_1, b_1) \le (a_2, b_2)$. Then $f(a_1, b_1) \le f(a_1, b_2) \le f(a_2, b_2)$. So for monotone $f$, each map $f_a = (b \mapsto f(a, b))$ is in $\beta \to_o \gamma$, and $a_1 \le a_2$ gives $f_{a_1} \le f_{a_2}$ in the pointwise order. The inverse sends $g : \alpha \to_o (\beta \to_o \gamma)$ to $(a, b) \mapsto g(a)(b)$, which is monotone in each variable, hence monotone. The two maps are inverse by their formulas. Finally $f_1 \le f_2$ means $f_1(a, b) \le f_2(a, b)$ for all $a$ and $b$, which is also the meaning of $(f_1)_a \le (f_2)_a$ for all $a$. $\square$

::: mathlib
`OrderHom.curry` · `Mathlib.Order.Hom.Basic`

The isomorphism is `OrderHom.curry : (α × β →o γ) ≃o (α →o β →o γ)`, with the simp lemmas `OrderHom.curry_apply` and `OrderHom.curry_symm_apply`. Mathlib uses it to build `OrderHom.compₘ` and `OrderHom.prodₘ`.

<?decl OrderHom.curry?>
:::

**Corollary (Restriction to the diagonal).** For $g : \alpha \to_o (\alpha \to_o \beta)$, the map $a \mapsto g(a)(a)$ is in $\alpha \to_o \beta$.

*Proof.* The map is the composite of the diagonal $\Delta : \alpha \to_o \alpha \times \alpha$ with the inverse image of $g$ under currying, which is in $\alpha \times \alpha \to_o \beta$. A composite of order homomorphisms is one. $\square$

::: mathlib
`OrderHom.onDiag` · `Mathlib.Order.Hom.Basic`

The map is `g.onDiag`, defined as `(curry.symm g).comp diag`, and `OrderHom.onDiag_coe` says that its value at `a` is `g a a`. The diagonal is `OrderHom.diag`, defined as `id.prod id`.

<?decl OrderHom.onDiag?>
:::

**Proposition (Duality reverses the order of maps).** For $f, g \in \alpha \to_o \beta$, $f \le g$ if and only if $g^{\mathrm{op}} \le f^{\mathrm{op}}$ in $\alpha^{\mathrm{op}} \to_o \beta^{\mathrm{op}}$. So $f \mapsto f^{\mathrm{op}}$ is an order isomorphism
$$(\alpha \to_o \beta) \simeq_o (\alpha^{\mathrm{op}} \to_o \beta^{\mathrm{op}})^{\mathrm{op}}.$$

*Proof.* The map $f \mapsto f^{\mathrm{op}}$ is a bijection: the inverse sends $h$ to the same function between $\alpha^{\mathrm{op} \mathrm{op}} = \alpha$ and $\beta^{\mathrm{op} \mathrm{op}} = \beta$, which is monotone by the definition of the dual map. The relation $f \le g$ says $f(a) \le g(a)$ in $\beta$ for each $a$. This is $g(a) \le f(a)$ in $\beta^{\mathrm{op}}$ for each $a$, that is $g^{\mathrm{op}} \le f^{\mathrm{op}}$. In the dual of $\alpha^{\mathrm{op}} \to_o \beta^{\mathrm{op}}$ this reads $f^{\mathrm{op}} \le g^{\mathrm{op}}$. $\square$

::: mathlib
`OrderHom.dualIso` · `Mathlib.Order.Hom.Basic`

The isomorphism is `OrderHom.dualIso α β : (α →o β) ≃o (αᵒᵈ →o βᵒᵈ)ᵒᵈ`. By `OrderHom.dualIso_toEquiv`, its bijection is `OrderHom.dual` followed by `OrderDual.toDual`.

<?decl OrderHom.dualIso?>
:::

### Examples

**Example (The maximum of two reals).** Let $m : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, $m(a, b) = \max(a, b)$. It is monotone in each variable, so it is monotone by the currying proposition. Its curried form sends $a$ to the map $b \mapsto \max(a, b)$, and $a_1 \le a_2$ gives $\max(a_1, b) \le \max(a_2, b)$ for each $b$. The restriction to the diagonal is $a \mapsto \max(a, a) = a$, the identity.

**Example (A map into a product).** Let $h : \mathbb{N} \to_o \mathbb{N} \times \mathbb{N}$, $h(n) = (n, 2n)$. The isomorphism for maps into a product sends $h$ to the pair $(\mathrm{id}, n \mapsto 2n)$. The map $h' : n \mapsto (n + 1, 2n)$ satisfies $h \le h'$, and its pair $(n \mapsto n + 1, n \mapsto 2n)$ is above the pair of $h$ in each component, as the proposition says.

**Counterexample (Monotone in one variable only).** Let $s : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, $s(a, b) = a - b$. It is monotone in $a$ and antitone in $b$. It is not in $\mathbb{R} \times \mathbb{R} \to_o \mathbb{R}$: $(0, 0) \le (0, 1)$ but $s(0, 0) = 0 > -1 = s(0, 1)$. It is an order homomorphism from $\mathbb{R} \times \mathbb{R}^{\mathrm{op}}$ to $\mathbb{R}$, because there it is monotone in each variable.

**Example (The dual of a translation).** Let $f : \mathbb{Z} \to_o \mathbb{Z}$, $f(n) = n + 1$, and $g(n) = n + 2$. Then $f \le g$. The dual maps are the same functions on $\mathbb{Z}^{\mathrm{op}}$, and in $\mathbb{Z}^{\mathrm{op}}$ the value $g(n) = n + 2$ is below $f(n) = n + 1$. So $g^{\mathrm{op}} \le f^{\mathrm{op}}$, as the duality proposition says.

### The library around it

- `OrderHom.id`: the identity `α →o α`, with `OrderHom.id_comp` and `OrderHom.comp_id` as the unit laws.
- `OrderHom.fst`: the first projection `α × β →o α`.
- `OrderHom.snd`: the second projection `α × β →o β`, and `OrderHom.fst_prod_snd` says that the pairing of the two projections is the identity.
- `OrderHom.diag`: the diagonal `α →o α × α`, with `OrderHom.diag_coe` giving `(x, x)`.
- `OrderHom.prodMap`: the product map `(α →o β) → (γ →o δ) → α × γ →o β × δ`, computed by `OrderHom.prodMap_coe`.
- `Pi.evalOrderHom`: the evaluation `((j : ι) → π j) →o π i` at an index `i`, with `Pi.evalOrderHom_coe` giving `Function.eval i`.
- `OrderHom.prodₘ`: the pairing bundled as `(α →o β) →o (α →o γ) →o α →o β × γ`.

The pointwise lattice operations on `α →o β` are in `Mathlib.Order.Hom.Order`, for example `OrderHom.instSemilatticeSup`. The bundled maps of the later chapters, such as the lattice homomorphisms, have instances of `OrderHomClass`, so `OrderHom.ofClass` turns each of them into an element of `α →o β`. The order homomorphisms correspond to the relation homomorphisms for `≤` by `OrderHom.equivRelHom`, and Section 6 treats the relation maps.

### Exercises

1. (A) Show that $\mathrm{fst} \circ \langle f, g \rangle = f$, and that $\langle \mathrm{fst}, \mathrm{snd} \rangle$ is the identity of $\alpha \times \beta$.
2. (A) Show that $\alpha \to_o \beta$ is a partial order when $\beta$ is a partial order.
3. (B) Let $\alpha$ be a preorder. Show that the map $\alpha \to (\mathbf{1} \to_o \alpha)$, $a \mapsto c_a$, is an order isomorphism, where $\mathbf{1}$ is an order with one element.
4. (B) Show that $f : \alpha \times \beta \to \gamma$ is monotone if and only if each map $a \mapsto f(a, b)$ and each map $b \mapsto f(a, b)$ is monotone, without the currying isomorphism.
5. (B) Show that the map $(f, g) \mapsto f \times g$ is monotone from $(\alpha \to_o \beta) \times (\gamma \to_o \delta)$ to $\alpha \times \gamma \to_o \beta \times \delta$, and that $f \times g = \langle f \circ \mathrm{fst}, g \circ \mathrm{snd} \rangle$.
6. (C) Let $\mathbf{2} = \{0 < 1\}$. Show that $\mathbf{2} \to_o \alpha$ is order isomorphic to the set $\{(a, b) \in \alpha \times \alpha \mid a \le b\}$ with the product order, and deduce the number of order homomorphisms $\mathbf{2} \to_o \mathbf{2}$.

### Notes and history

The three isomorphisms of the section say that preorders and monotone maps form a category with products and with an internal object of maps, $\alpha \to_o \beta$. In the language of category theory, this category is cartesian closed, and the currying isomorphism is its exponential law. The same constructions exist for sets and functions. They hold for preorders because the product order and the pointwise order are both defined coordinate by coordinate.

### Reference

<?reference?>

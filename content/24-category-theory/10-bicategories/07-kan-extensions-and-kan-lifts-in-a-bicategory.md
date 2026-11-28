---
title: Kan extensions and Kan lifts in a bicategory
kind: api
modules:
  - Mathlib.CategoryTheory.Bicategory.Extension
  - Mathlib.CategoryTheory.Bicategory.Kan.IsKan
  - Mathlib.CategoryTheory.Bicategory.Kan.HasKan
  - Mathlib.CategoryTheory.Bicategory.Kan.Adjunction
explains:
  E2: [CategoryTheory.Bicategory.LeftExtension, CategoryTheory.Bicategory.LeftLift, CategoryTheory.Bicategory.LeftExtension.whisker, CategoryTheory.Bicategory.LeftExtension.IsKan, CategoryTheory.Bicategory.LeftExtension.IsAbsKan, CategoryTheory.Bicategory.LeftExtension.isKanEquivIsKanPaste, CategoryTheory.Bicategory.HasLeftKanExtension, CategoryTheory.Bicategory.lan, CategoryTheory.Bicategory.Adjunction.isAbsoluteLeftKan, CategoryTheory.Bicategory.isLeftAdjoint_tfae]
  E1: auto
families: []
requires: [V24.C03, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Kan extensions and Kan lifts in a bicategory

### Overview

Let $F : A \to B$ and $G : A \to C$ be functors. A left Kan extension of $G$ along $F$ is a functor $H : B \to C$ with a natural transformation $G \to H \circ F$ that is universal among such pairs. This definition uses only 1-morphisms, 2-morphisms and whiskering, so it makes sense in each bicategory. In a bicategory there are two such problems for a pair of 1-morphisms with the same source or the same target: the extension problem, where the unknown 1-morphism is composed after $f$, and the lift problem, where it is composed before $f$.

This section is the API of these notions in a bicategory: the categories of extensions and lifts, the Kan extensions and lifts as initial objects, the absolute Kan extensions, and the characterization of adjunctions by absolute Kan extensions. The Kan extensions of functors, with their pointwise theory, are the subject of Chapter 11.

### The library around it

#### Extensions and lifts

Let $f : a \to b$ and $g : a \to c$. A *left extension* of $g$ along $f$ is a 1-morphism $h : b \to c$ with a 2-morphism $\eta : g \to f \gg h$. In Mathlib, `Bicategory.LeftExtension f g` is the category of structured arrows from $g$ to the functor `Bicategory.precomp _ f`, that is, composition with $f$ on the left. So the data of an extension `t` are `t.extension : b ⟶ c` and `t.unit : g ⟶ f ≫ t.extension`, and `Bicategory.LeftExtension.mk h η` builds one. A morphism from $s$ to $t$ is a 2-morphism $\tau : s.\mathrm{extension} \to t.\mathrm{extension}$ such that $s.\mathrm{unit} \gg (f \triangleleft \tau) = t.\mathrm{unit}$, built with `Bicategory.LeftExtension.homMk`.

For $f : b \to a$ and $g : c \to a$, a *left lift* of $g$ along $f$ is a 1-morphism $h : c \to b$ with a 2-morphism $g \to h \gg f$: `Bicategory.LeftLift f g`, with `t.lift` and `t.unit`. It is the category of structured arrows for composition with $f$ on the right, `Bicategory.postcomp`. The *right* versions reverse the 2-morphism: `Bicategory.RightExtension f g` has a counit `f ≫ t.extension ⟶ g`, and `Bicategory.RightLift f g` has a counit `t.lift ≫ f ⟶ g`. They are categories of costructured arrows.

In `Cat`, with $F$ written first in the composite, a left extension of $G$ along $F$ is a functor $H$ with $G \to F \gg H$, and a left lift of $G$ along $F$ is a functor $H$ with $G \to H \gg F$.

The constructions on extensions are:

| Lean name | Input | Output |
|---|---|---|
| `Bicategory.LeftExtension.whisker` | `t : LeftExtension f g`, `h : c ⟶ x` | `LeftExtension f (g ≫ h)` |
| `Bicategory.LeftExtension.paste` | `t : LeftExtension f g`, `s : LeftExtension h t.extension` | `LeftExtension (f ≫ h) g` |
| `Bicategory.LeftExtension.alongId` | `g : a ⟶ c` | `LeftExtension (𝟙 a) g` |
| `Bicategory.LeftExtension.ofIso` | `f ≅ f'`, `g ≅ g'`, `t` | `LeftExtension f' g'` |

The whiskering has the extension $t.\mathrm{extension} \gg h$ and the unit $g \gg h \to (f \gg t.\mathrm{extension}) \gg h \cong f \gg (t.\mathrm{extension} \gg h)$. It is a functor, `Bicategory.LeftExtension.whiskering h`. The pasting composes two extension problems: first extend $g$ along $f$, then extend the result along $h$. The functor `Bicategory.LeftExtension.mapIso` is the equivalence of categories that `ofIso` gives. The same constructions exist for lifts and for the right versions, with the same names in the other namespaces.

#### Kan extensions

A left extension `t` is a *left Kan extension* when it is an initial object of `LeftExtension f g`: `Bicategory.LeftExtension.IsKan t`, defined as `t.IsUniversal` for structured arrows. So for each other extension $s$ there is a unique 2-morphism $t.\mathrm{extension} \to s.\mathrm{extension}$ compatible with the units. The 2-morphism is `Bicategory.LeftExtension.IsKan.desc`, the factorization is `Bicategory.LeftExtension.IsKan.fac`, and `Bicategory.LeftExtension.IsKan.hom_ext` is the uniqueness. Since a Kan extension is initial, two of them are isomorphic, `Bicategory.LeftExtension.IsKan.uniqueUpToIso`, and an extension isomorphic to a Kan extension is a Kan extension, `Bicategory.LeftExtension.IsKan.ofIsoKan`.

A left Kan extension $t$ is *absolute* when each whiskering $t.\mathrm{whisker}\ h$ is again a left Kan extension: `Bicategory.LeftExtension.IsAbsKan t`. An absolute Kan extension is a Kan extension, `Bicategory.LeftExtension.IsAbsKan.isKan`, by the whiskering with the identity and `Bicategory.LeftExtension.IsKan.ofCompId`.

**Proposition.** Let $t$ be a left Kan extension of $g$ along $f$, and let $s$ be a left extension of $t.\mathrm{extension}$ along $h$. Then $s$ is a left Kan extension exactly when the pasting of $t$ and $s$ is a left Kan extension of $g$ along $f \gg h$.

*Proof sketch.* Let $u$ be a left extension of $g$ along $f \gg h$, with extension $k$. Since $t$ is Kan, the unit of $u$ factors through $t$, and this gives an extension of $t.\mathrm{extension}$ along $h$ with extension $k$: `Bicategory.LeftExtension.IsKan.unpaste`. So morphisms from the pasting to $u$ correspond to morphisms from $s$ to the unpasted extension, and every extension of $t.\mathrm{extension}$ along $h$ comes from some $u$ in this way. One side has a unique morphism to each object exactly when the other side does. $\square$

This is `Bicategory.LeftExtension.isKanEquivIsKanPaste`, with the two directions `Bicategory.LeftExtension.IsKan.paste` and `Bicategory.LeftExtension.IsKan.ofPaste`. The absolute version is `Bicategory.LeftExtension.isAbsKanEquivIsAbsKanPaste`. The same results hold for left lifts and for the right versions, in their namespaces.

#### Existence and choice

The class `Bicategory.HasLeftKanExtension f g` says that `LeftExtension f g` has an initial object. Under it, `Bicategory.lan f g : b ⟶ c` is a chosen left Kan extension, written `f⁺ g`, with the unit `Bicategory.lanUnit f g`, the extension `Bicategory.lanLeftExtension f g`, and the proof `Bicategory.lanIsKan f g`. For each other extension $s$, `Bicategory.lanDesc s` is the 2-morphism out of `lan f g`, and `Bicategory.lanUnit_desc` is its factorization. The lift versions are `Bicategory.HasLeftKanLift`, `Bicategory.lanLift f g`, written `f₊ g`, and `Bicategory.lanLiftUnit`.

The class `Bicategory.Lan.CommuteWith f g h` says that the whiskering of the chosen extension by $h$ is again a Kan extension. Under it, `Bicategory.Lan.CommuteWith.lanCompIso` is the isomorphism $\mathrm{lan}\ f\ (g \gg h) \cong \mathrm{lan}\ f\ g \gg h$. The class `Bicategory.HasAbsLeftKanExtension f g` says that the chosen extension commutes with each $h$. Mathlib has no chosen right Kan extensions yet.

#### Adjunctions as absolute Kan extensions

**Proposition.** Let $f \dashv u$ with $f : a \to b$ and unit $\eta : \mathbb{1}_a \to f \gg u$. Then $(u, \eta)$ is an absolute left Kan extension of $\mathbb{1}_a$ along $f$.

*Proof sketch.* Let $h : a \to x$, and let $s$ be a left extension of $\mathbb{1}_a \gg h$ along $f$, with extension $k : b \to x$ and unit $\sigma : \mathbb{1}_a \gg h \to f \gg k$. The 2-morphism from $u \gg h$ to $k$ is
$$u \gg h \cong u \gg \mathbb{1}_a \gg h \xrightarrow{u \triangleleft \sigma} u \gg f \gg k \xrightarrow{\varepsilon \triangleright k} k,$$
up to the associators. One triangle identity gives the factorization, and the other one gives the uniqueness. $\square$

This is `Bicategory.Adjunction.isAbsoluteLeftKan`, and `Bicategory.Adjunction.isAbsoluteLeftKanLift` says that $(f, \eta)$ is an absolute left Kan lift of $\mathbb{1}_a$ along $u$. There is a converse.

**Theorem.** For $f : a \to b$, the following are equivalent:
1. $f$ has a right adjoint;
2. the left Kan extension of $\mathbb{1}_a$ along $f$ exists and is absolute;
3. the left Kan extension of $\mathbb{1}_a$ along $f$ exists and commutes with $f$.

*Proof sketch.* The proposition gives 1 to 2, and 2 to 3 is a special case. For 3 to 1, let $(u, \eta)$ be the Kan extension. The whiskering by $f$ is a Kan extension of $\mathbb{1}_a \gg f$ along $f$ with extension $u \gg f$. The extension $\mathbb{1}_b$ with the unit $\mathbb{1}_a \gg f \cong f \cong f \gg \mathbb{1}_b$ is another extension, so there is a unique $\varepsilon : u \gg f \to \mathbb{1}_b$ compatible with the units. The compatibility is the first triangle identity. The second one follows from the uniqueness part of the universal property of $(u, \eta)$. $\square$

This is `Bicategory.isLeftAdjoint_tfae`. The construction of 3 to 1 is `Bicategory.LeftExtension.IsKan.adjunction`, and `Bicategory.LeftExtension.IsAbsKan.adjunction` is the version for an absolute Kan extension. The theorem for right adjoints and left Kan lifts is `Bicategory.isRightAdjoint_tfae`. The instance `Bicategory.LeftExtension.instCommuteWithOfIsLeftAdjoint` says that a left Kan extension commutes with each left adjoint, by `Bicategory.LeftExtension.isKanOfWhiskerLeftAdjoint`.

#### Common errors

1. The 1-morphism $g$ in `LeftExtension f g` is the 1-morphism to extend, and $f$ is the one to extend along. Both have the source $a$. In `LeftLift f g`, both have the target $a$.
2. The left Kan extension of $\mathbb{1}_a$ along a left adjoint $f$ is its right adjoint $u$, not a left adjoint. The unit of the Kan extension is the unit $\mathbb{1}_a \to f \gg u$ of the adjunction.
3. `IsKan t` is data, not a proposition: it contains the 2-morphisms `desc`. Use `Bicategory.HasLeftKanExtension` for the statement that a Kan extension exists.

### Exercises

1. (A) Show that `Bicategory.LeftExtension.alongId g`, with the extension $g$ and the unit from the left unitor, is a left Kan extension of $g$ along $\mathbb{1}_a$.
2. (A) In a locally discrete bicategory, describe `LeftExtension f g` and show that a left Kan extension of $g$ along $f$ exists exactly when there is exactly one 1-morphism $h$ with $g = f \gg h$.
3. (B) Let $f \dashv u$. Write the 2-morphism `desc` of `Bicategory.Adjunction.isAbsoluteLeftKan` for the extension $(u, \eta)$ itself, and show that it is the identity.
4. (B) Use the pasting proposition to show: if $(u_1, \eta_1)$ is a left Kan extension of $\mathbb{1}_a$ along $f_1$ and $(u_2, \eta_2)$ is a left Kan extension of $u_1$ along $f_2$, then $u_2$ is a left Kan extension of $\mathbb{1}_a$ along $f_1 \gg f_2$.
5. (B) In the one-object bicategory of a monoidal category, describe a left Kan extension of the unit object along an object $X$, and relate it to a right dual of $X$ when the extension is absolute.
6. (C) State and prove the dual of the proposition on adjunctions for right Kan extensions: if $f \dashv u$, then $(f, \varepsilon)$ is an absolute right Kan extension of $\mathbb{1}_b$ along $u$.

### Reference

<?reference?>

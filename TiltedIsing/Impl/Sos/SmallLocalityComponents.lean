-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalitySupport
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Support adjacency on an embedded sheet

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Injectivity on a support and its adjacent squares prevents
extra edges between translated copies. The support graph is isomorphic to
the induced quotient support graph, not just equinumerous with it.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A quotient star-edge between embedded squares is exactly their planar
star-edge. The neighborhood hypothesis excludes spurious wraparound edges. -/
theorem sosSmallLocality_axisAdj_iff (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D V : Set Square) (hDV : D ⊆ V)
    (hnb : ∀ x ∈ D, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    {x y : Square} (hx : x ∈ D) (hy : y ∈ D) :
    AxisQuotientSqStarAdj (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) ↔
      SqStarAdj x y := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hadd (u v t : Square) (huv : SqStarAdj u v) : SqStarAdj (u + t) (v + t) := by
      simpa [SqStarAdj, Prod.ext_iff, Prod.add_def] using huv
    let z := b + (x - a)
    have hxz : SqStarAdj x z := by
      have htrans := hadd a b (x - a) hab
      simpa only [show a + (x - a) = x by abel] using htrans
    have hmk : (QuotientAddGroup.mk z : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk y := by
      simp only [z, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, ha, hb, sub_self, add_zero]
    have hzy := hV (hnb x hx z hxz) (hDV hy) hmk
    rwa [hzy] at hxz
  · intro hxy
    exact ⟨x, y, rfl, rfl, hxy⟩

/-- The induced quotient support graph retains distinct embedded squares
and their exact adjacency. -/
def sosSmallLocality_axisSupportGraph (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D : Set Square) : SimpleGraph
      ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D) where
  Adj x y := x ≠ y ∧ AxisQuotientSqStarAdj i x.1 y.1
  symm := ⟨by
    rintro x y ⟨hne, a, b, ha, hb, hab⟩
    exact ⟨hne.symm, b, a, hb, ha, sqStarGraph.adj_symm hab⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Explicit bijection from supported squares to their quotient images. -/
def sosSmallLocality_supportEquiv (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D : Set Square)
    (hD : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) D) :
    D ≃ ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D) where
  toFun x := ⟨QuotientAddGroup.mk x.1, x.1, x.2, rfl⟩
  invFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  left_inv x := by
    let hh : (QuotientAddGroup.mk x.1 : AxisSquareTorus n Θ₁ Θ₂ i) ∈
        (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D :=
      ⟨x.1, x.2, rfl⟩
    apply Subtype.ext
    change Classical.choose hh = x.1
    exact hD (Classical.choose_spec hh).1 x.2 (Classical.choose_spec hh).2
  right_inv y := Subtype.ext (Classical.choose_spec y.2).2

/-- The planar support graph and the quotient support graph are isomorphic.
This retains the graph needed to decompose states into connected defects. -/
def sosSmallLocality_supportGraphIso (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D V : Set Square) (hDV : D ⊆ V)
    (hnb : ∀ x ∈ D, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V) :
    sqStarGraph.induce D ≃g sosSmallLocality_axisSupportGraph n Θ₁ Θ₂ i D where
  toEquiv := sosSmallLocality_supportEquiv n Θ₁ Θ₂ i D (hV.mono hDV)
  map_rel_iff' := by
    intro x y
    change (_ ≠ _ ∧ AxisQuotientSqStarAdj i _ _) ↔ SqStarAdj x.1 y.1
    constructor
    · intro h
      exact (sosSmallLocality_axisAdj_iff n Θ₁ Θ₂ i D V hDV hnb hV x.2 y.2).mp h.2
    · intro hxy
      refine ⟨?_, (sosSmallLocality_axisAdj_iff n Θ₁ Θ₂ i D V hDV hnb hV x.2 y.2).mpr hxy⟩
      intro he
      have hq : (QuotientAddGroup.mk x.1 : AxisSquareTorus n Θ₁ Θ₂ i) =
          QuotientAddGroup.mk y.1 := congrArg Subtype.val he
      exact hxy.1 (hV (hDV x.2) (hDV y.2) hq)

/-- The actual connected defect labels are transported bijectively by the
support graph isomorphism. -/
def sosSmallLocality_defectComponentEquiv (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D V : Set Square) (hDV : D ⊆ V)
    (hnb : ∀ x ∈ D, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V) :
    (sqStarGraph.induce D).ConnectedComponent ≃
      (sosSmallLocality_axisSupportGraph n Θ₁ Θ₂ i D).ConnectedComponent :=
  (sosSmallLocality_supportGraphIso n Θ₁ Θ₂ i D V hDV hnb hV).connectedComponentEquiv

end
end TiltedIsing.Impl.Sos
end

/-!
## Small-locality continuation helpers

### `sosSmallLocality_axisAdj_iff`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_axisAdj_iff (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D V : Set Square) (hDV : D ⊆ V)
    (hnb : ∀ x ∈ D, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    {x y : Square} (hx : x ∈ D) (hy : y ∈ D) :
    AxisQuotientSqStarAdj (n
```

### `sosSmallLocality_axisSupportGraph`

Lean statement, verbatim:

```lean
def sosSmallLocality_axisSupportGraph (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D : Set Square) : SimpleGraph
      ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D)
```

### `sosSmallLocality_supportEquiv`

Lean statement, verbatim:

```lean
def sosSmallLocality_supportEquiv (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D : Set Square)
    (hD : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) D) :
    D ≃ ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D)
```

### `sosSmallLocality_supportGraphIso`

Lean statement, verbatim:

```lean
def sosSmallLocality_supportGraphIso (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D V : Set Square) (hDV : D ⊆ V)
    (hnb : ∀ x ∈ D, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V) :
    sqStarGraph.induce D ≃g sosSmallLocality_axisSupportGraph n Θ₁ Θ₂ i D
```

### `sosSmallLocality_defectComponentEquiv`

Lean statement, verbatim:

```lean
def sosSmallLocality_defectComponentEquiv (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D V : Set Square) (hDV : D ⊆ V)
    (hnb : ∀ x ∈ D, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V) :
    (sqStarGraph.induce D).ConnectedComponent ≃
      (sosSmallLocality_axisSupportGraph n Θ₁ Θ₂ i D).ConnectedComponent
```

Source correspondence for these continuation helpers:

* the proof of Lemma 4.13 [`lem:sos-small-locality`]: the support and its adjacent squares lie in an embedded
  sheet (`D ⊆ V`, `hnb`, `hV`); the quotient retains the axis `i`.
* Local constraints: `sosSmallLocality_axisAdj_iff` identifies the actual
  projected star-adjacency predicate with the planar predicate on `D`.
* Inverse operations: `sosSmallLocality_supportEquiv` projects each supported
  square and lifts its unique embedded representative. `supportGraphIso`
  preserves adjacency; `defectComponentEquiv` transports connected components.
* Scope: these are helpers for the support-component part of the proof of Lemma 4.13 [`lem:sos-small-locality`],
  not the complete history/witness bijection. No source node is claimed.

-/

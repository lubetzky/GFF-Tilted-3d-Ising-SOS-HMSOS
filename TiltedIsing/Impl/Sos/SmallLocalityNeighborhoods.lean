-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFootprints
import TiltedIsing.Impl.Interface.FirstFiberIncidence
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Exact footprint neighborhoods on an embedded sheet

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The two-square neighborhoods in the actual footprint
masks agree with their planar lifts. The argument uses a supported witness
for distance at most two and excludes witnesses on a different period copy.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- No other translated copy of a support contributes to a two-square
neighborhood inside the chosen embedded sheet. -/
theorem sosSmallLocality_nbhd2_on_sheet
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (D U V : Set Square)
    (hDV : D ⊆ V)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    {x : Square} (hx : x ∈ U) :
    x ∈ nbhd2 (axisSupportLift i
      ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D)) ↔
      x ∈ nbhd2 D := by
  constructor
  · intro hn
    obtain ⟨y, hy, hxy⟩ := mem_nbhd2_exists hn
    obtain ⟨d, hd, hed⟩ := hy
    have hdy : d = y := hV (hDV hd) (hball x hx y hxy) hed
    exact mem_nbhd2_of_sqStarDist_le (hdy ▸ hd) hxy
  · intro hn
    obtain ⟨y, hy, hxy⟩ := mem_nbhd2_exists hn
    exact mem_nbhd2_of_sqStarDist_le ⟨y, hy, rfl⟩ hxy

/-- The complete inner or outer footprint mask agrees on the sheet,
including both endpoints of every wall. Directions and side labels are
unchanged by the copying map. -/
theorem sosSmallLocality_copy_footprint_nbhd2_on_sheet
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
    (S : Set Cube) (D U V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V) (hDV : D ⊆ V)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S) :
    axisReferenceFootprint i
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
        (U ∩ nbhd2 (axisSupportLift i
          ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) =
      axisReferenceFootprint i σ.1 (U ∩ nbhd2 D) := by
  have hm : U ∩ nbhd2 (axisSupportLift i
      ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D)) =
      U ∩ nbhd2 D := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, (sosSmallLocality_nbhd2_on_sheet n Θ₁ Θ₂ i D U V hDV hball hV hx.1).mp hx.2⟩
    · intro hx
      exact ⟨hx.1, (sosSmallLocality_nbhd2_on_sheet n Θ₁ Θ₂ i D U V hDV hball hV hx.1).mpr hx.2⟩
  rw [hm]
  apply sosSmallLocality_copy_axisReferenceFootprint n Θ₁ Θ₂ i f S V (U ∩ nbhd2 D) hSV
  · intro x hx
    exact hball x hx.1 x (by simp [sqStarDist_eq_supDist])
  · exact hV

end
end TiltedIsing.Impl.Sos
end

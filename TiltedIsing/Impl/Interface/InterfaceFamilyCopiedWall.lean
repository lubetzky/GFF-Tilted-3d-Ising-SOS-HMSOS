-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilySlotSupport
public import TiltedIsing.Impl.Interface.InterfaceHistoryCopy

/-! # Wall tests for copied planar defects

The actual third-stage incidence of a copied defect is read from its planar
changed-column support on an embedded chart (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- A projected support has the same wall test as its planar representative
when the support and the two endpoint neighborhoods lie in the chart. -/
theorem thirdValid_axisDefect_iff_of_embedded_support
    {n Θ₁ Θ₂ : ℕ+} {S : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 S) (hd : d.support.Nonempty)
    (D V : Set Square) (hD : D ⊆ V)
    (hi : Set.InjOn (QuotientAddGroup.mk : Square → VSlot n Θ₁ Θ₂) V)
    (hproj : d.support = (QuotientAddGroup.mk : Square → VSlot n Θ₁ Θ₂) '' D)
    (x : Square) (k : Fin 3)
    (hv : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 → y ∈ V) :
    ThirdValid (axisDefectStackCoverSlots d) ((QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂), k) ↔
      (∃ y ∈ D, sqStarDist x y ≤ 2) ∧
      (k = 0 ∨ ∃ y ∈ D, sqStarDist (verticalNeighbor x (kindWall k)) y ≤ 2) := by
  rw [thirdValid_axisDefect_iff_exists_support d hd x k]
  have hm (z : Square) (hz : z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square)) :
      (∃ y ∈ axisSupportLift 2 d.support, sqStarDist z y ≤ 2) ↔
        ∃ y ∈ D, sqStarDist z y ≤ 2 := by
    constructor
    · rintro ⟨y, hy, hyz⟩
      change (QuotientAddGroup.mk y : VSlot n Θ₁ Θ₂) ∈ d.support at hy
      rw [hproj] at hy
      obtain ⟨w, hw, hwq⟩ := hy
      have he := hi (hD hw) (hv z hz y hyz) hwq
      exact ⟨y, he ▸ hw, hyz⟩
    · rintro ⟨y, hy, hyz⟩
      refine ⟨y, ?_, hyz⟩
      change (QuotientAddGroup.mk y : VSlot n Θ₁ Θ₂) ∈ d.support
      rw [hproj]
      exact ⟨y, hy, rfl⟩
  rw [hm x (by simp), hm _ (by simp)]

/-- For an actual copied vertical defect, the wall test is the planar test
on the original defect support. -/
theorem interfaceCopyVerticalDefect_thirdValid
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint 2 ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint 2 '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) V)
    (τ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) (hτ : AntitoneIn 2 τ.1)
    (d : InterfaceLocalVerticalDefect φ S τ) (x : Square) (k : Fin 3)
    (hv : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 → y ∈ V) :
    ThirdValid (axisDefectStackCoverSlots
      (interfaceCopyVerticalDefect φ hφ S T hS hST hT V hSV hstar hV τ hτ d))
      ((QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂), k) ↔
      (∃ y ∈ axisDefectSupport 2 d.1.1 τ.1, sqStarDist x y ≤ 2) ∧
      (k = 0 ∨ ∃ y ∈ axisDefectSupport 2 d.1.1 τ.1,
        sqStarDist (verticalNeighbor x (kindWall k)) y ≤ 2) := by
  let D := axisDefectSupport 2 d.1.1 τ.1
  have hD : D ⊆ V := by
    intro y hy
    change y ∈ axisDefectSupport 2 d.1.1 τ.1 at hy
    rw [axisDefectSupport_eq_changedCube_image] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    apply hSV
    by_contra hn
    exact hc ((d.1.2 c hn).trans (τ.2 c hn).symm)
  have hd : (interfaceCopyVerticalDefect φ hφ S T hS hST hT V hSV hstar hV τ hτ d).support.Nonempty := by
    rw [interfaceCopyVerticalDefect_support]
    obtain ⟨y, hy⟩ := d.2.2.2.1
    exact ⟨_, y, hy, rfl⟩
  exact thirdValid_axisDefect_iff_of_embedded_support _ hd D V hD hV
    (interfaceCopyVerticalDefect_support φ hφ S T hS hST hT V hSV hstar hV τ hτ d) x k hv

/-- Each planar vertical member gives an actual member of the copied history,
with the same wall test on the embedded chart. -/
theorem interfaceCopyHistory_vertical_wall
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n Θ₁ Θ₂)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (e : InterfaceFinitePlanarVerticalDefect H.lower.finalState.1) (he : e ∈ H.vertical)
    (x : Square) (k : Fin 3)
    (hv : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 → y ∈ ch.V 2) :
    ∃ d ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects,
      ThirdValid (axisDefectStackCoverSlots d) ((QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂), k) ↔
        (∃ y ∈ axisDefectSupport 2 e.1.1 H.lower.finalState.1, sqStarDist x y ≤ 2) ∧
        (k = 0 ∨ ∃ y ∈ axisDefectSupport 2 e.1.1 H.lower.finalState.1,
          sqStarDist (verticalNeighbor x (kindWall k)) y ≤ 2) := by
  let a := interfaceLocalVerticalOf ch H hlow hvert e he
  let d := interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
    ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
    (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow) a
  have hd : d ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects := by
    change d ∈ interfaceCopiedFamily ch H hlow hvert
    exact (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
      ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
      (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
      (interfaceLocalVerticalFamily ch H hlow hvert) d).mpr
      ⟨a, (mem_interfaceLocalVerticalFamily ch H hlow hvert a).mpr ⟨e, he, rfl⟩, rfl⟩
  refine ⟨d, hd, ?_⟩
  exact interfaceCopyVerticalDefect_thirdValid φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
    ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
    (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow) a x k hv

end
end TiltedIsing.Impl.Interface

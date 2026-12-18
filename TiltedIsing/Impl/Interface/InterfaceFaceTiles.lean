-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceVerticalWallRows

/-! # Planar reference faces and their quotient honeycomb tiles

The quotient tile `faceTile q` of a planar oriented face `q` is the periodic code of the lozenge
`plaquetteEdge q.1.1 q.1.2` (`faceTile` below, a Lean encoding).  On the reference faces of a
monotone periodic surface two faces have the same tile exactly when they have the same normal
and differ by a physical period (`PeriodicFootprintReference.projectFace_eq_iff`).  This is the
carrier on which the three-stage stack cover of `prop:interface-mixed-envelopes` is built.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The quotient tile code of a planar oriented face. -/
def faceTile (n Θ₁ Θ₂ : ℕ+) (q : OrientedReferenceFace) : PeriodicTile n Θ₁ Θ₂ :=
  projectPeriodicTile n Θ₁ Θ₂ (plaquetteEdge q.1.1 q.1.2)

/-- Two reference faces have the same tile exactly when they have the same normal and differ by a
physical period. -/
theorem faceTile_eq_iff {φ : PeriodicTorusSurface n Θ₁ Θ₂} (hφ : IsMonotoneSurface φ.1)
    {q r : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces φ.1)
    (hr : r ∈ orientedReferenceFaces φ.1) :
    faceTile n Θ₁ Θ₂ q = faceTile n Θ₁ Θ₂ r ↔
      ∃ γ ∈ physicalLattice n Θ₁ Θ₂, q.1.1 = r.1.1 + γ ∧ q.1.2 = r.1.2 := by
  let F := physicalFootprintReference φ hφ
  let qs : SurfacePlaquette F.spin :=
    ⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩
  let rs : SurfacePlaquette F.spin :=
    ⟨r.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ r hr).2⟩
  exact F.projectFace_eq_iff qs rs

/-- Reference faces are invariant under the physical periods. -/
theorem mem_orientedReferenceFaces_translate {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) {q : OrientedReferenceFace}
    (hq : q ∈ orientedReferenceFaces φ.1) {γ : Cube} (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) :
    ((q.1.1 + γ, q.1.2), q.2) ∈ orientedReferenceFaces φ.1 := by
  let F := physicalFootprintReference φ hφ
  obtain ⟨hne, hside⟩ := hq
  have h1 : φ.1 (q.1.1 + γ) = φ.1 q.1.1 := F.periodic _ _ hγ
  have h2 : φ.1 (q.1.1 + γ + TiltedIsing.unitVec q.1.2) =
      φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) := by
    have := F.periodic (q.1.1 + TiltedIsing.unitVec q.1.2) γ hγ
    rw [show q.1.1 + γ + TiltedIsing.unitVec q.1.2 =
      q.1.1 + TiltedIsing.unitVec q.1.2 + γ by abel]
    exact this
  refine ⟨?_, ?_⟩
  · change φ.1 (q.1.1 + γ) ≠ φ.1 (q.1.1 + γ + TiltedIsing.unitVec q.1.2)
    rw [h1, h2]; exact hne
  · change φ.1 (q.1.1 + γ) = q.2
    rw [h1]; exact hside

/-- The tile of a translated reference face is unchanged. -/
theorem faceTile_translate {φ : PeriodicTorusSurface n Θ₁ Θ₂} (hφ : IsMonotoneSurface φ.1)
    {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces φ.1) {γ : Cube}
    (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) :
    faceTile n Θ₁ Θ₂ ((q.1.1 + γ, q.1.2), q.2) = faceTile n Θ₁ Θ₂ q := by
  rw [faceTile_eq_iff hφ (mem_orientedReferenceFaces_translate hφ hq hγ) hq]
  exact ⟨γ, hγ, rfl, rfl⟩

/-- Reference faces with the same tile have the same quotient orbit. -/
theorem orbit_eq_of_faceTile_eq {φ : PeriodicTorusSurface n Θ₁ Θ₂} (hφ : IsMonotoneSurface φ.1)
    {q r : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces φ.1)
    (hr : r ∈ orientedReferenceFaces φ.1)
    (h : faceTile n Θ₁ Θ₂ q = faceTile n Θ₁ Θ₂ r) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r := by
  obtain ⟨γ, hγ, hc, hj⟩ := (faceTile_eq_iff hφ hq hr).mp h
  have hsq := (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).1
  have hsr := (orientedReferenceFace_positive_of_monotone φ.1 hφ r hr).1
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [interface_quotientPhysicalPeriods]
      have : q.1.1 - r.1.1 = γ := by rw [hc]; abel
      rw [this]; exact hγ
    · exact hj
  · exact hsq.trans hsr.symm

/-- The (physical) periods act on the vertical-direction transverse torus through their first two
coordinates. -/
theorem physicalLattice_horizontal_mem_range {γ : Cube} (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) :
    (γ.1, γ.2.1) ∈ (axisPeriodMap n Θ₁ Θ₂ 2).range := by
  obtain ⟨p, rfl⟩ := hγ
  exact ⟨p, by simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods]⟩

/-- Conversely, every element of the range of the vertical-direction period map is the horizontal
part of a physical period. -/
theorem exists_physicalPeriod_of_mem_range {y : Square}
    (hy : y ∈ (axisPeriodMap n Θ₁ Θ₂ 2).range) :
    ∃ γ ∈ physicalLattice n Θ₁ Θ₂, (γ.1, γ.2.1) = y := by
  obtain ⟨p, rfl⟩ := hy
  exact ⟨physicalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩, by
    simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods]⟩

end
end TiltedIsing.Impl.Interface
end

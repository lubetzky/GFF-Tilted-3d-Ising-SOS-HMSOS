-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgCompletion

/-! # The marked RG event under the physical HMSOS Gibbs law

Theorem 5.48 [`thm:interacting-witness-tail`]; §6.2.3 [`sec:hmsos-rooting`].
The six-class event is transported as an event on the reference alone.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Classical
noncomputable section

/-- Occurrence of a six-class witness in the volume-selected physical matching. -/
def hmsosPhysicalSixClassEvent {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : Prop :=
  ∃ W ∈ canonicalCompletionPatterns M.1,
    periodicTilePattern n Θ₁ Θ₂ W ∈ markedWitnessFamily hmsosRgSixClassConstant β n Θ₁ Θ₂ ∧
    y ∈ periodicPatternSupport n Θ₁ Θ₂ W ∧ s ≤ W.card

/-- The actual RG marked sector event and the matching-only physical
six-class event have the same probability, including wrapping witnesses. -/
theorem hmsosCoefficientRgWitnessProbability_eq_physical
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {β : ℝ}
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) :
    let p := hmsosRgShapePeriods T hT
    let y := rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT) x
    interactingWitnessSectorProbability
      ((hmsosRgAdmissible K hK).torusCoefficient β () T hT)
      (physicalTorusOrientationCounts p.1 p.2.1 p.2.2)
      (hmsosRgSixClassWitnessFamily K hK β T hT) x s =
      (physicalPalmDiagonalMeasure β (fun q : PhysicalHmsosDiagonalOrbit p.1 p.2.1 p.2.2 =>
        decide (hmsosPhysicalSixClassEvent β y s
          ((rootingVolumeOrbitExactPreimageEquiv p.1 p.2.1 p.2.2 q).1)))).real
        {a : PhysicalPalmDiagonalData Bool | a.2 = true} := by
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  let e := coefficientRgPhysicalSectorEquiv p.1 p.2.1 p.2.2 hL
  let y := rgQuotientVertexEquiv hL x
  have hpos := (hmsosRgAdmissible K hK).beta_positive β hβ
  change _ = (physicalPalmDiagonalMeasure β (fun q : PhysicalHmsosDiagonalOrbit p.1 p.2.1 p.2.2 =>
    decide (hmsosPhysicalSixClassEvent β y s
      ((rootingVolumeOrbitExactPreimageEquiv p.1 p.2.1 p.2.2 q).1)))).real _
  rw [hmsosPhysicalReferenceEvent_real β hpos]
  refine hmsosPhysicalSectorEvent_eq_of_sectorEquiv β hpos _ _ x s
    (hmsosPhysicalSixClassEvent β y s) e
    (hmsosCoefficientRgCompletion_eq_physical K hK hβ T hT ()) ?_
  intro M
  let N := (e M).1
  have hMe : coefficientRgPhysicalMatchingEquiv p.1 p.2.1 p.2.2 hL N = M.1 :=
    (coefficientRgPhysicalMatchingEquiv p.1 p.2.1 p.2.2 hL).apply_symm_apply M.1
  have hgeom (W : RGTorusPattern T) :
      y ∈ periodicPatternSupport p.1 p.2.1 p.2.2
        (hmsosRgPattern T p.1 p.2.1 p.2.2 hL W.1) ↔ x ∈ rgTorusPatternSupport W := by
    rw [hmsosRgPattern_support, ← Finset.mem_coe, @Finset.coe_image _ _ (Classical.decEq _) _ _]
    exact (rgQuotientVertexEquiv hL).injective.mem_set_image
  have hsize (W : RGTorusPattern T) :
      (hmsosRgPattern T p.1 p.2.1 p.2.2 hL W.1).card = rgTorusPatternSize W :=
    hmsosRgPattern_card T p.1 p.2.1 p.2.2 hL W.1
  have hpat := coefficientRgPhysicalPattern_mem_iff hL N
  rw [hMe] at hpat
  constructor
  · rintro ⟨W, hW, hx, hs, hsub⟩
    refine ⟨_, (hpat _).mpr ⟨W, hsub, rfl⟩,
      (mem_hmsosRgSixClassWitnessFamily K hK β T hT W).mp hW, (hgeom W).mpr hx, ?_⟩
    rwa [hsize]
  · rintro ⟨W, hW, hmarked, hy, hs⟩
    obtain ⟨Q, hQ, rfl⟩ := (hpat W).mp hW
    refine ⟨Q, (mem_hmsosRgSixClassWitnessFamily K hK β T hT Q).mpr hmarked,
      (hgeom Q).mp hy, ?_, hQ⟩
    rwa [← hsize Q]

end
end TiltedIsing.Impl.Transfer
end

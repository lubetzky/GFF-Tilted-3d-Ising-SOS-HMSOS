-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitLaw
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement

/-! # The diagonal SOS Gibbs law on its actual orbit carrier

Optional decorations are
observations of the same complete atoms as the unmarked tiling.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Record the actual sorted reference and a decoration of the same atom. -/
def sosPhysicalDiagonalObservation {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    (decorate : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂) : PhysicalPalmDiagonalData Decoration :=
  (fun e => decide (e ∈ surfacePlaquetteImage
    (occupiedCubeConfiguration (physicalSosFinalHeight q.out.1))), decorate q)

private theorem palmEvent_mk_iff {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
    physicalSosPalmEvent (Quotient.mk _ S) ↔
      ∃ k : ℤ, physicalSosFinalHeight S.1 (k,k) = k := by
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨k,hk⟩ := Quotient.exact hK
    refine ⟨k,?_⟩
    rw [hk]
    change physicalSosFinalHeight (physicalHmsosTranslate (k,k,k) K.1.1) (k,k) = k
    rw [physicalSosFinal_translate K.1]
    change physicalSosFinalHeight K.1.1 (k-k,k-k) + k = k
    have hz : physicalSosFinalHeight K.1.1 (0,0) = 0 := K.2
    simp [hz]
  · rintro ⟨k,hk⟩
    let K := physicalSosHeightAction (-k,-k,-k) S
    have hz : physicalSosFinalHeight K.1 0 = 0 := by
      change physicalSosFinalHeight (physicalHmsosTranslate (-k,-k,-k) S.1) 0 = 0
      rw [physicalSosFinal_translate S]
      change physicalSosFinalHeight S.1 (0 - -k,0 - -k) + -k = 0
      simp [hk]
    exact ⟨⟨K,hz⟩, (Quotient.sound
      (show (physicalSosDiagonalSetoid n Θ₁ Θ₂).r S K from ⟨-k,rfl⟩)).symm⟩

/-- In the actual SOS orbit law the source horizontal-face event is
the geometrical origin cylinder. -/
theorem sosPhysicalDiagonalObservation_mem_palm {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    (decorate : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂) :
    sosPhysicalDiagonalObservation decorate q ∈ physicalPalmCylinder Decoration ↔
      physicalSosPalmEvent q := by
  let S := q.out
  have hs : Quotient.mk (physicalSosDiagonalSetoid n Θ₁ Θ₂) S = q := Quotient.out_eq q
  let H := physicalSosFinalClass S
  have ht : rootingT1Config H.1 = occupiedCubeConfiguration (physicalSosFinalHeight S.1) :=
    physicalSosFinal_fixed S
  have hh : rootingT1Height H.1 = physicalSosFinalHeight S.1 :=
    physicalSosHeight_eq_of_graph_eq _ _ ((physicalPalm_reference_graph H).symm.trans ht)
  simp only [sosPhysicalDiagonalObservation, physicalPalmCylinder, Set.mem_ofPred_eq,
    decide_eq_true_eq]
  change (blackVertex 0, whiteVertex 0) ∈
    surfacePlaquetteImage (occupiedCubeConfiguration (physicalSosFinalHeight S.1)) ↔ _
  rw [← ht, ← physicalPalmEvent_iff_projectedFace, physicalPalmEvent_mk_iff, hh,
    ← hs, palmEvent_mk_iff]

/-- The SOS diagonal law with its complete two-step excess weights. -/
def sosPhysicalDiagonalMeasure (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (decorate : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    Measure (PhysicalPalmDiagonalData Decoration) :=
  (ENNReal.ofReal (physicalSosDiagonalPartition β n Θ₁ Θ₂))⁻¹ •
    Measure.sum (fun q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ =>
      ENNReal.ofReal (physicalSosDiagonalWeight β q) •
        Measure.dirac (sosPhysicalDiagonalObservation decorate q))

/-- The orbit law has mass one at every positive inverse temperature. -/
theorem sosPhysicalDiagonalMeasure_isProbabilityMeasure
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (decorate : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    IsProbabilityMeasure (sosPhysicalDiagonalMeasure β decorate) := by
  have hw := physicalSosDiagonalWeight_sum β hβ n Θ₁ Θ₂
  have hnonneg (q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂) : 0 ≤ physicalSosDiagonalWeight β q := by
    rw [← Quotient.out_eq q, physicalSosDiagonalWeight_mk]
    exact (Real.exp_pos _).le
  have hpos : 0 < physicalSosDiagonalPartition β n Θ₁ Θ₂ := by
    have hs := (physicalSos_strip_ratio β hβ n Θ₁ Θ₂).2
    have hp := physicalSos_partition_pos β hβ n Θ₁ Θ₂
    rw [hs] at hp
    exact (mul_pos_iff.mp hp).resolve_right (fun h => (not_lt_of_ge (by positivity)) h.1) |>.2
  rw [isProbabilityMeasure_iff]
  simp only [sosPhysicalDiagonalMeasure, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hw.1, hw.2]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- The actual SOS image law, with any complete-atom observation attached. -/
def sosPhysicalDiagonalLaw (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (decorate : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    ProbabilityMeasure (PhysicalPalmDiagonalData Decoration) :=
  ⟨sosPhysicalDiagonalMeasure β decorate,
    sosPhysicalDiagonalMeasure_isProbabilityMeasure β hβ decorate⟩

/-- Image-law clause of Theorem 5.1 [`thm:coefficient-rg`] on the actual SOS
complete-fiber law. -/
def SosDiagonalReferenceLimit (β θ₁ θ₂ : ℝ) (L : StationaryErgodicLozengeLaw) : Prop :=
  ∀ hβ : 0 < β, ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
    Tendsto (fun k => sosPhysicalDiagonalLaw β hβ
      (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k) (fun _ => PUnit.unit)) atTop
      (𝓝 ((hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation))

end
end TiltedIsing.Impl.Transfer
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgReferenceMarginal
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitFaithfulObservation
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitQuenchedPeriodic
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSectionFaithful
import TiltedIsing.Impl.Transfer.PhysicalHmsosRgSampling

/-! # Faithful HMSOS observations in the physical sector fiber -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- Observe a complete fiber state using its volume-selected reference. -/
def hmsosObserveReferenceFiber {n Θ₁ Θ₂ : ℕ+}
    (p : RootingVolumeExactPreimageSum n Θ₁ Θ₂) : HmsosCommonDecoration :=
  let φ := physicalHmsosMatchingReference p.1
  fun A => hmsosFaithfulObservation φ (physicalHmsosReferenceFiberEquiv φ p.2).val A

/-- Use the volume-selected lift of the actual matching throughout its
complete fiber. The observation retains both planar and wrapping marks. -/
def hmsosReferenceFiberObservationSystem (n Θ₁ Θ₂ : ℕ+)
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) : HmsosCommonDecoration :=
  hmsosObserveReferenceFiber (rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂ q)

private theorem faithful_at_other_reference {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicFootprintReference n Θ₁ Θ₂} (h : φ = ψ)
    (s : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) (L : HmsosCommonMarkedList) :
    HmsosCommonObservationFaithful ψ (h ▸ s) A L ↔
      HmsosCommonObservationFaithful φ s A L := by
  cases h
  rfl

private theorem faithful_at_orbit_out {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂)
    (hq : Quotient.mk _ H = q) (A : Finset HexVertex) (L : HmsosCommonMarkedList)
    (hfaith : HmsosCommonObservationFaithful (physicalHmsosReferenceOfHeight H)
      (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight H) ⟨H,rfl⟩).val A L) :
    HmsosCommonObservationFaithful (hmsosOrbitReference q) (hmsosOrbitFiberState q) A L := by
  obtain ⟨k, hk⟩ := Quotient.exact (hq.trans (Quotient.out_eq q).symm)
  have hheight : q.out.val = physicalHmsosTranslate (k,k,k) H.val := hk
  have href : rootingT1Config q.out.val =
      physicalHmsosCubeTranslate (k,k,k) (rootingT1Config H.val) := by
    rw [hheight]
    have hc : H.val ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
      physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.property
    exact ((physicalHmsos_class_identification n Θ₁ Θ₂ H.val).2 (k,k,k) hc).2
  have hshift := hmsosCommonObservationFaithful_shift (physicalHmsosReferenceOfHeight H) (-k)
    _ A L hfaith
  have hreference := hmsosPhysicalReference_commonShift H q.out k href
  apply (faithful_at_other_reference hreference _ A L).mp
  exact (hmsosPhysicalFiber_commonShift H q.out k hheight href).symm ▸ hshift

private theorem faithful_at_preimage_reference {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (h : rootingT1Config H.1 = φ.spin)
    (A : Finset HexVertex) :
    let ψ := physicalHmsosReferenceOfHeight H
    let σ := (physicalHmsosReferenceFiber_toQuotient ψ ⟨H,rfl⟩).val
    HmsosCommonObservationFaithful ψ σ A
      (hmsosFaithfulObservation φ (physicalHmsosReferenceFiberEquiv φ ⟨H,h⟩).val A) := by
  have ext_ref (P Q : PeriodicFootprintReference n Θ₁ Θ₂) (hs : P.spin = Q.spin) :
      P = Q := by
    cases P
    cases Q
    cases hs
    rfl
  have hφ : φ = physicalHmsosReferenceOfHeight H := ext_ref _ _ h.symm
  subst φ
  exact hmsosFaithfulObservation_faithful _ _ _

/-- The volume-selected decoration is faithful on the actual common-lift
orbit, via the same common translation for its reference and state. -/
theorem hmsosReferenceFiberObservationSystem_faithful :
    HmsosCommonObservationSystemFaithful hmsosReferenceFiberObservationSystem := by
  intro n Θ₁ Θ₂ q A
  let e := rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂
  let p := e q
  have hq : (Quotient.mk _ p.2.1 : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) = q := e.symm_apply_apply q
  have hf := faithful_at_preimage_reference (physicalHmsosMatchingReference p.1)
    p.2.1 p.2.2 A
  exact faithful_at_orbit_out p.2.1 q hq A (hmsosObserveReferenceFiber p A) hf

private theorem observeFiber_orbit {n Θ₁ Θ₂ : ℕ+} (p : RootingVolumeExactPreimageSum n Θ₁ Θ₂) :
    hmsosReferenceFiberObservationSystem n Θ₁ Θ₂
      ((rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂).symm p) = hmsosObserveReferenceFiber p := by
  unfold hmsosReferenceFiberObservationSystem
  rw [Equiv.apply_symm_apply]

private theorem referenceFiberPMF_apply {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hβ : 0 < β)
    (hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (H : PhysicalHmsosReferenceFiber (physicalHmsosMatchingReference M)) :
    let φ := physicalHmsosMatchingReference M
    hmsosCompleteFiberPMF β hnorm φ (physicalHmsosReferenceFiberEquiv φ H) =
      ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) *
        (ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M))⁻¹ := by
  dsimp only
  unfold hmsosCompleteFiberPMF hmsosPeriodicCompleteFiberPMF_of_summable
  rw [PMF.normalize_apply]
  unfold hmsosPeriodicCompleteStateWeight
  rw [physicalHmsosReferenceFiber_weight]
  exact congrArg (ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) * ·⁻¹)
    (physicalHmsosCompleteFiberPartition_eq_rgPartition β hβ M).symm

local instance : Nonempty HmsosCommonDecoration :=
  ⟨fun _ => .inl (Quotient.mk _ ∅)⟩

/-- The regular conditional at a sector reference is the actual complete
marked fiber law on the faithful common-list carrier. The quotient fiber
equivalence preserves the weight of every state. -/
theorem hmsosReferenceFiberObservationSystem_condDistrib
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hβ : 0 < β)
    (hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (E : Set HmsosCommonDecoration) (hE : MeasurableSet E) :
    let observe := hmsosReferenceFiberObservationSystem n Θ₁ Θ₂
    let μ := physicalPalmDiagonalMeasure β observe
    letI := physicalPalmDiagonalMeasure_probability β hβ observe
    let φ := physicalHmsosMatchingReference M
    condDistrib Prod.snd Prod.fst μ (hmsosPhysicalReferenceEdgeField M) E =
      ((hmsosCompleteFiberPMF β hnorm φ).map
        (fun s A => hmsosFaithfulObservation φ s.val A)).toMeasure E := by
  dsimp only
  let φ := physicalHmsosMatchingReference M
  let O (s : HmsosPeriodicCompleteFiberState φ) : HmsosCommonDecoration :=
    fun A => hmsosFaithfulObservation φ s.val A
  let e := physicalHmsosReferenceFiberEquiv φ
  let a := rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂
  rw [hmsosPhysicalDecoratedLaw_condDistrib β hβ _ M E hE,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, ← e.tsum_eq, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro H
  have hO : hmsosReferenceFiberObservationSystem n Θ₁ Θ₂ (a.symm ⟨M,H⟩) = O (e H) :=
    observeFiber_orbit ⟨M,H⟩
  have hmass : hmsosCompleteFiberPMF β hnorm φ (e H) =
      ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) *
        (ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M))⁻¹ :=
    referenceFiberPMF_apply β hβ hnorm M H
  change (_ : ℝ≥0∞) * (ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) *
    E.indicator 1 (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂ (a.symm ⟨M,H⟩))) =
      (O ⁻¹' E).indicator (hmsosCompleteFiberPMF β hnorm φ) (e H)
  rw [hO]
  by_cases h : O (e H) ∈ E
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show e H ∈ O ⁻¹' E from h), hmass]
    simp [mul_comm]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show e H ∉ O ⁻¹' E from h)]
    simp

end
end TiltedIsing.Impl.Transfer
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickInternalIntegral
import all TiltedIsing.Impl.RG.CriticalFlowReferenceGraphSampling
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import Mathlib.Tactic

/-! # Physical angular momenta in the routed reference integrals -/

public section

open scoped BigOperators RealInnerProductSpace SchwartzMap

namespace TiltedIsing.Impl.RG

/-- The physical angular momentum of a line in the negative-exponent
Fourier representation used by the routed integral. -/
@[expose] noncomputable def referenceWickAngularMomentum
    (p : ReferenceSamplingPlane) : ℝ × ℝ :=
  referencePairCoordinates ((2 * Real.pi) • (-p))

/-- The lattice character agrees with the routed Fourier exponential
at the same physical angular momentum. -/
theorem referenceWickAngularMomentum_character
    (p : ReferenceSamplingPlane) (x : Fin 2 → ℤ) :
    renormalizedLatticeCharacter (referenceWickAngularMomentum p) (x 0, x 1) =
      Complex.exp (referenceLatticeFourierPairing p x) := by
  simp only [renormalizedLatticeCharacter, referenceWickAngularMomentum,
    sourceMomentumDot, rgIntegerDisplacement, referenceLatticeFourierPairing,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two,
    referenceLatticePoint, RCLike.inner_apply, conj_trivial, referencePairCoordinates,
    ContinuousLinearEquiv.trans_apply, PiLp.continuousLinearEquiv_apply,
    ContinuousLinearEquiv.finTwoArrow_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- The actual reference spectrum splits into the two signed leg
multipliers and the undifferentiated normalized shell, at the same
routed angular momentum for the black and white occurrence. The chart
orientation changes neither physical momentum nor jet signs
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgComplexReferenceWickGraphLine_oriented_spectrum
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) {n : ℕ}
    (tail head : Option (Fin n)) (j : ℕ) (w : Fin 2)
    (black white : JetMultiIndex) (hz : ‖z j‖ < 1) (p : ReferenceSamplingPlane) :
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let v := referenceLatticeOrientedFlavor D w
    let q := referenceWickAngularMomentum p
    ((coefficientRgComplexReferenceWickGraphLine D' hdet z tail head j v black white hz).propagator.spectrum
      (D'.cutoffConvention hdet)) p =
      (jetLegMultiplier (jetBlackLabel w) black q * jetLegMultiplier (jetWhiteLabel w) white q) *
        criticalComplexShells D z true j w q := by
  intro D' hdet v q
  change (_ : ReferenceCutoffFactor (D'.cutoffConvention hdet)).reverseMomentum.spectrum
    (D'.cutoffConvention hdet) p = _
  rw [ReferenceCutoffFactor.reverseMomentum_spectrum, ReferenceCutoffFactor.withMultiplier_spectrum,
    coefficientRgComplexReferenceSamplingFactor_spectrum, criticalComplexShells_referenceLatticeOriented]
  have hb (u : Fin 2) : jetLabelSign (jetBlackLabel u) = 1 := by fin_cases u <;> rfl
  have hw (u : Fin 2) : jetLabelSign (jetWhiteLabel u) = -1 := by fin_cases u <;> rfl
  simp only [v, referenceLatticeOrientedFlavor_involutive, jetLegMultiplier, hb, hw, q,
    referenceWickAngularMomentum]

/-- A nonzero normalized reference spectrum is supported on the 
input ball at its own shell. The bound applies to every reciprocal
branch and is independent of the endpoint derivative labels. -/
theorem coefficientRgComplexReferenceWickGraphLine_oriented_spectrum_radius
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) {n : ℕ}
    (tail head : Option (Fin n)) (j : ℕ) (w : Fin 2)
    (black white : JetMultiIndex) (hz : ‖z j‖ < 1) (p : ReferenceSamplingPlane) :
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let v := referenceLatticeOrientedFlavor D w
    ((coefficientRgComplexReferenceWickGraphLine D' hdet z tail head j v black white hz).propagator.spectrum
      (D'.cutoffConvention hdet)) p ≠ 0 →
    momentumNorm (referenceWickAngularMomentum p) ≤ jetEnlargedSamplingRadius D j := by
  intro D' hdet v hp
  let q := referenceWickAngularMomentum p
  rw [coefficientRgComplexReferenceWickGraphLine_oriented_spectrum D z tail head j w black white hz p] at hp
  have hg : criticalComplexShells D z true j w q ≠ 0 := right_ne_zero_of_mul hp
  have hq : q ∈ adaptedInfraredMomentumAnnulus D j :=
    jetWickAdaptedRunningMultiplier_support D j w _ _ _ true hg
  let t : ℂ := ⟨q.1, q.2⟩
  have ht : t ∈ jetAdaptedLowRegion D j := hq.2
  have h := jetAdaptedLowRegion_subset_enlargedBall D j ht
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact (jetComplexCoordinates_norm q).symm ▸ h

end TiltedIsing.Impl.RG

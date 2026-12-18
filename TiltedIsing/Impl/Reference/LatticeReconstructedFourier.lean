-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeSamplingDifference
public import TiltedIsing.Impl.Reference.NativeCoefficientPlateau
public import TiltedIsing.Impl.Reference.C3SeedRestorePhase
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import TiltedIsing.Impl.Reference.NativeUVInputC3Radius
import Mathlib.Tactic

/-! # Retained native Fourier tests of the signed reconstructed rows -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The Haar-restored Fourier factor of an ordered row with any number
of passive source positions is the pinned phase times the common
translation integral. This identity includes the non-neutral tests. -/
theorem nativeJetRestoredFourier_eq_translation_mul_pinned
    {f m : ℕ} (T : ℝ) [Fact (0 < T)]
    (n : Fin f → ℤ × ℤ) (ε : Fin f → Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let φ (i : Fin f) (y : ℝ × ℝ) := Complex.exp
      (referenceDensityTorusRawFourierPhase T (n i) (packet7C3RetainedPhaseSign (ε i) • y))
    let F (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := ∏ i, φ i (x (.inl i))
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) =
      (∫ a : ReferenceUVSquareTorus T, ∏ i, φ i (referenceUV_squareCellLift T a)) *
        (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) := by
  intro φ F
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let P (a : ReferenceUVSquareTorus T) := ∏ i, φ i (referenceUV_squareCellLift T a)
  have hφ (i : Fin f) : Continuous (φ i) := by
    unfold φ referenceDensityTorusRawFourierPhase
    fun_prop
  have hnorm (i : Fin f) (x : ℝ × ℝ) : ‖φ i x‖ = 1 := by
    simp only [φ, referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero]
  have hF : Measurable F :=
    Finset.measurable_prod _ fun i _ => (hφ i).measurable.comp (measurable_pi_apply _)
  have hFn (x : X) : ‖F x‖ ≤ 1 := by simp [F, norm_prod, hnorm]
  have hrestored (a : ReferenceUVSquareTorus T) (x : X) :
      F (referenceUV_restoreLift T (a,x)) *
        referenceUV_liftSign (referenceUV_restoreLiftImages T (a,x)) = P a * F x := by
    let A := referenceUV_restoreLiftImages T (a,x)
    let y := referenceUV_squareCellLift T a
    let e (i : Fin f) := packet7C3RetainedPhaseSign (ε i)
    have hslot (i : Fin f) :
        φ i (referenceUV_restoreLift T (a,x) (.inl i)) =
          referenceDensityTorusImageSign (A (.inl i)) * (φ i (x (.inl i)) * φ i y) := by
      have hwrap : e i • referenceUV_imageDisplacement T (A (.inl i)) =
          referenceUV_imageDisplacement T (if ε i then A (.inl i) else -A (.inl i)) := by
        cases h : ε i <;> simp [e, h, packet7C3RetainedPhaseSign, referenceUV_imageDisplacement, mul_neg]
      have hchar : referenceDensityTorusImageSign (if ε i then A (.inl i) else -A (.inl i)) =
          referenceDensityTorusImageSign (A (.inl i)) := by
        cases h : ε i <;> simp [referenceDensityTorusImageSign_neg]
      rw [referenceUV_restoreLift_apply_eq_add_image T (a,x) (.inl i)]
      change Complex.exp (referenceDensityTorusRawFourierPhase T (n i)
        (e i • (x (.inl i) + y + referenceUV_imageDisplacement T (A (.inl i))))) = _
      rw [smul_add, hwrap]
      change Complex.exp (referenceDensityTorusRawFourierPhase T (n i)
        (e i • (x (.inl i) + y) + (T * (↑(if ε i then A (.inl i) else -A (.inl i)).1 : ℝ),
          T * (↑(if ε i then A (.inl i) else -A (.inl i)).2 : ℝ)))) = _
      rw [referenceTorus_rawPhase_add_image T Fact.out, hchar, smul_add, quarticRawPhase_add, Complex.exp_add]
    have hsign : referenceUV_liftSign A * referenceUV_liftSign A = 1 := by
      rcases referenceUV_wrapSign_one_or_neg_one A with h | h <;> simp [h]
    change (∏ i, φ i (referenceUV_restoreLift T (a,x) (.inl i))) *
      referenceUV_liftSign A = P a * F x
    simp only [hslot, Finset.prod_mul_distrib]
    change (referenceUV_liftSign A * (F x * P a)) * referenceUV_liftSign A = _
    rw [mul_right_comm, hsign, one_mul, mul_comm]
  rw [referenceUV_restoreCoefficient_complexPair T U F hF 1 hFn]
  simp_rw [hrestored, integral_mul_const]
  exact referenceUV_pair_const_mul U F
    (Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall hFn)) _

private theorem nativeJet_receivingFourier_of_chartPair
    {f m : ℕ} (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius G / 2 * L)]
    (i : Fin f → Fin (irDim (packet7InitialRadius G) L))
    (hi : ∀ l, i l ∈ lowShellModes (packet7InitialRadius G) L j) (ε : Fin f → Bool)
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let e := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2) (packet7C3PositionScale_pos G)
    let n l := ((irEquiv c L).symm (i l)).1.val
    (∀ q : (Fin f ⊕ Fin m) → ℝ × ℝ, (∀ k, ‖q k‖ ≤ jetEnlargedSamplingRadius G j) →
      let test (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := ∏ k, o4WardSamplingPhase (q k) (e.symm (x k))
      (∫ᵛ x, test x ∂[ContinuousLinearMap.mul ℝ ℂ; V]) =
        ∫ᵛ x, test x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) →
    let F (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := ∏ l, Complex.exp
      (referenceDensityTorusRawFourierPhase T (n l) (packet7C3RetainedPhaseSign (ε l) • x (.inl l)))
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
      ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U] := by
  intro c T e n hPair F
  let P := packet7C3Parameters G
  let s := c/2
  have hs : 0 < s := packet7C3PositionScale_pos G
  let q : Fin f ⊕ Fin m → ℝ × ℝ :=
    Sum.elim (fun l => (-packet7C3RetainedPhaseSign (ε l)) • P.modeMomentum L (n l)) (fun _ => 0)
  have hq : ∀ k, ‖q k‖ ≤ jetEnlargedSamplingRadius G j := by
    intro k
    cases k with
    | inl l =>
      have hsign : |(-packet7C3RetainedPhaseSign (ε l))| = 1 := by
        cases he : ε l <;> simp [packet7C3RetainedPhaseSign, he]
      change ‖(-packet7C3RetainedPhaseSign (ε l)) • P.modeMomentum L (n l)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, hsign, one_mul]
      exact (momentumProductNorm_le _).trans
        (packet7C3NativeLowMode_mem_samplingPlateau G j L (i l) (hi l))
    | inr l =>
      simpa [q] using (jetEnlargedSamplingRadius_valid_of_adaptedCutoff G j).1.le
  have hphase (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :
      (∏ k, o4WardSamplingPhase (q k) (e.symm (x k))) = F x := by
    rw [Fintype.prod_sum_type]
    have hzero (l : Fin m) : o4WardSamplingPhase (q (.inr l)) (e.symm (x (.inr l))) = 1 := by
      simp [q, o4WardSamplingPhase, momentumPairing]
    simp only [hzero, Finset.prod_const_one, mul_one]
    apply Finset.prod_congr rfl
    intro l _
    rw [nativeUVC3PositionEquiv_symm_phase]
    have hlin : P.chartInv (q (.inl l)) =
        (-packet7C3RetainedPhaseSign (ε l)) • adaptedMode L (n l) := by
      change P.chartLinearEquiv.symm
        ((-packet7C3RetainedPhaseSign (ε l)) • P.modeMomentum L (n l)) = _
      rw [map_smul]
      exact congrArg ((-packet7C3RetainedPhaseSign (ε l)) • ·) (P.chartInv_modeMomentum L _)
    rw [hlin, ← smul_comm (-packet7C3RetainedPhaseSign (ε l)) s⁻¹,
      nativeUVC3_adaptedMode_dilate s L hs hL, smul_smul s⁻¹ s, inv_mul_cancel₀ hs.ne', one_smul]
    unfold o4WardSamplingPhase momentumPairing referenceDensityTorusRawFourierPhase
    rw [show referenceDensityShellMomentum T (n l) = adaptedMode (s * L) (n l) from rfl]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_neg]
    congr 1
    ring
  have hPinned := hPair q hq
  simp_rw [hphase] at hPinned
  rw [nativeJetRestoredFourier_eq_translation_mul_pinned T n ε V,
    nativeJetRestoredFourier_eq_translation_mul_pinned T n ε U, hPinned]

/-- A corrected lattice row in the square C.3 chart has the same
Haar-restored Fourier coordinates at the actual receiving momenta.
Passive source slots take the constant test. Derivative multipliers
are fixed scalars for each of these Fourier coordinates. -/
theorem nativeJetSiteCorrectedSampler_receivingFourier_of_row_le
    {f m : ℕ} (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius G / 2 * L)]
    (B : ℝ≥0) (hrow : ∀ x, (∑' z,
      ‖nativeJetSiteCorrectedSampler G j nativeJetFloorSite x z‖ₑ) ≤ B)
    (i : Fin f → Fin (irDim (packet7InitialRadius G) L))
    (hi : ∀ l, i l ∈ lowShellModes (packet7InitialRadius G) L j) (ε : Fin f → Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let e := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2) (packet7C3PositionScale_pos G)
    let n l := ((irEquiv c L).symm (i l)).1.val
    let V := nativeJetReconstructRow (e ∘ rgIntegerDisplacement)
      (fun _ x z => nativeJetSiteCorrectedSampler G j nativeJetFloorSite (e.symm x) z) U
    IsFiniteMeasure V.variation →
    let F (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := ∏ l, Complex.exp
      (referenceDensityTorusRawFourierPhase T (n l) (packet7C3RetainedPhaseSign (ε l) • x (.inl l)))
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
      ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U] := by
  intro c T e n V hV F
  letI := hV
  exact nativeJet_receivingFourier_of_chartPair G j L hL i hi ε U V
    (fun q hq => nativeJetSiteCorrectedSampler_chartPair_of_row_le G j e B hrow q hq U)

/-- The uncorrected sampler preserves the same receiving Fourier
tests at all depths. It can be used for bounded-arity Taylor rows,
whose fixed-weight mass bound needs only a finite row constant. -/
theorem nativeJetF54Row_receivingFourier
    {f m : ℕ} (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius G / 2 * L)]
    (i : Fin f → Fin (irDim (packet7InitialRadius G) L))
    (hi : ∀ l, i l ∈ lowShellModes (packet7InitialRadius G) L j) (ε : Fin f → Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let e := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2) (packet7C3PositionScale_pos G)
    let n l := ((irEquiv c L).symm (i l)).1.val
    let k := (jetF54SamplingKernel G).kernel G.shell j
    let V := nativeJetReconstructRow (e ∘ rgIntegerDisplacement)
      (fun _ x z => k (e.symm x - rgIntegerDisplacement z)) U
    IsFiniteMeasure V.variation →
    let F (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := ∏ l, Complex.exp
      (referenceDensityTorusRawFourierPhase T (n l) (packet7C3RetainedPhaseSign (ε l) • x (.inl l)))
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
      ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U] := by
  intro c T e n k V hV F
  letI := hV
  apply nativeJet_receivingFourier_of_chartPair G j L hL i hi ε U V
  intro q hq test
  obtain ⟨B, hB, H⟩ := o4Ward_f54Sampling_row_bound
  have hk : Continuous k := (jetF54SamplingKernel G).continuous G.shell j
  refine nativeJetReconstructRow_pair_of_productTests (e ∘ rgIntegerDisplacement)
    (fun _ x z => k (e.symm x - rgIntegerDisplacement z))
    (fun _ z => hk.measurable.comp (e.symm.continuous.measurable.sub_const _))
    (fun _ => B.toNNReal) (fun _ x => ?_)
    (fun l x => o4WardSamplingPhase (q l) (e.symm x))
    (fun l => (o4WardSamplingPhase_continuous (q l)).measurable.comp e.symm.continuous.measurable)
    (fun l x => o4WardSamplingPhase_norm (q l) (e.symm x)) (fun l x => ?_) U
  · rw [ENNReal.coe_toNNReal hB]
    exact (H G j).1 (e.symm x)
  · simpa only [Function.comp_apply, e.symm_apply_apply] using
      o4Ward_f54Sampling_planeWave G j (e.symm x) (q l) (hq l)

end TiltedIsing.Impl.Reference.Packet7R1

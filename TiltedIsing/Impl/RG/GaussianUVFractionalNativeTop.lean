-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVScaledKernel
public import TiltedIsing.Impl.RG.GaussianUVEnlargedCarrier
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeCutoff
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import TiltedIsing.Impl.Reference.GMT20UVFourierMesh
import Mathlib.Tactic

/-! # Fractional native top shell and signed uncentered phases -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
  GMT20Parameters
open scoped BigOperators ENNReal InnerProductSpace

/-- The real fractional offset is the dilation of a native top shell. -/
noncomputable def packet8GaussianUVFractionalTopDilation (θ : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : NativeUVC3TopDilation :=
  ⟨Real.rpow 2 (-θ), by
    constructor
    · have hpow : Real.rpow 2 (-1 : ℝ) ≤ Real.rpow 2 (-θ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) (by linarith)
      have hhalf : Real.rpow 2 (-1 : ℝ) = (1 / 2 : ℝ) := by
        change (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ)
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) 1, Real.rpow_one]
        norm_num
      calc
        (1 / 2 : ℝ) = Real.rpow 2 (-1 : ℝ) := hhalf.symm
        _ ≤ Real.rpow 2 (-θ) := hpow
    · have hpow : Real.rpow 2 (-θ) ≤ Real.rpow 2 (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) (by linarith)
      simpa using hpow⟩

/-- The real-offset multiplier is precisely the native fractional top
shell at dilation `2⁻ᶿ`, after the length-unit pullback. -/
theorem packet8GaussianPartialShellMultiplier_eq_nativeUVC3TopShellPropagator
    (D : AdaptedInfraredCutoffData) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ω : Bool) (q : ℝ × ℝ) :
    packet8GaussianPartialShellMultiplier D j θ ω q =
      nativeUVC3TopShellPropagator
        (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁) j ω q := by
  have hjpow : (2 : ℝ)^(-(j : ℤ)) = Real.rpow 2 (-(j : ℝ)) := by
    simpa using (Real.rpow_intCast 2 (-(j : ℤ))).symm
  have hsplit : Real.rpow 2 (-(j : ℝ) - θ) =
      Real.rpow 2 (-θ) * Real.rpow 2 (-(j : ℝ)) := by
    calc
      Real.rpow 2 (-(j : ℝ) - θ) =
          Real.rpow 2 ((-θ) + (-(j : ℝ))) := by congr 1 <;> ring
      _ = Real.rpow 2 (-θ) * Real.rpow 2 (-(j : ℝ)) :=
        Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
  have hnum : packet8GaussianPartialShellCutoff D j θ q =
      GMT17Native.chartProfile
          ((Real.rpow 2 (-θ) : ℝ) * (2 : ℝ)^(-(j : ℤ)) * momentumNorm q) -
        GMT17Native.chartProfile
          ((2 : ℝ)^(-(j : ℤ)) * momentumNorm q) := by
    rw [packet8GaussianPartialShellCutoff]
    change (packet7C3Parameters D).chi
          (Real.rpow 2 (-(j : ℝ) - θ) * momentumNorm q) -
        (packet7C3Parameters D).chi
          (Real.rpow 2 (-(j : ℝ)) * momentumNorm q) = _
    rw [show (packet7C3Parameters D).chi = GMT17Native.chartProfile from rfl,
      hsplit, hjpow]
  have ht :
      (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁ : ℝ) =
        Real.rpow 2 (-θ) := rfl
  change (packet8GaussianPartialShellCutoff D j θ q : ℂ) /
      referenceDensityShellDispersion ω q =
    nativeUVC3TopShellPropagator
      (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁) j ω q
  rw [nativeUVC3TopShellPropagator]
  rw [ht, hnum]

/-- Pulling the signed shell kernel back by `z ↦ σz` multiplies its amplitude
by `σ` and its weighted mass by `σ⁻¹`. -/
theorem packet8GaussianPartialShellKernel_scaled_weighted_planar_mass
    (D : AdaptedInfraredCutoffData) (σ : ℝ) (hσ : 0 < σ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ j : ℕ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ chirality : Bool,
        Integrable (fun z : ℝ × ℝ => σ *
          (‖shellInverseFourierInterpolation
            (packet8GaussianPartialShellMultiplier D j θ chirality) (σ • z)‖ *
            ((1 + ‖σ • z‖)^2 * Real.exp
              (2 * κ * Real.sqrt ‖σ • z‖)))) ∧
        (∫ z : ℝ × ℝ, σ *
          (‖shellInverseFourierInterpolation
            (packet8GaussianPartialShellMultiplier D j θ chirality) (σ • z)‖ *
            ((1 + ‖σ • z‖)^2 * Real.exp
              (2 * κ * Real.sqrt ‖σ • z‖)))) ≤
          σ⁻¹ * (C * Real.rpow 2 (-(j : ℝ))) := by
  obtain ⟨κ, C, hκ, hC, H⟩ := packet8GaussianPartialShellKernel_weighted_planar_mass D
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro j θ hθ₀ hθ₁ chirality
  let F : (ℝ × ℝ) → ℝ := fun x =>
    ‖shellInverseFourierInterpolation
      (packet8GaussianPartialShellMultiplier D j θ chirality) x‖ *
      ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))
  have hF := H j θ hθ₀ hθ₁ chirality
  have hFint : Integrable F := by simpa [F] using hF.1
  have hFscale := Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (ℝ × ℝ))) F σ (hR := hσ.le)
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, smul_eq_mul] at hFscale
  change Integrable (fun z : ℝ × ℝ => σ * F (σ • z)) ∧
      (∫ z : ℝ × ℝ, σ * F (σ • z)) ≤
        σ⁻¹ * (C * Real.rpow 2 (-(j : ℝ)))
  refine ⟨(hFint.comp_smul hσ.ne').const_mul σ, ?_⟩
  rw [integral_const_mul]
  calc
    σ * (∫ z, F (σ • z)) = σ * ((σ ^ 2)⁻¹ * ∫ x, F x) := by rw [hFscale]
    _ = σ⁻¹ * ∫ x, F x := by field_simp [ne_of_gt hσ]
    _ ≤ σ⁻¹ * (C * Real.rpow 2 (-(j : ℝ))) :=
      mul_le_mul_of_nonneg_left hF.2 (inv_nonneg.mpr hσ.le)

/-- The Gram vectors for the finite fractional shell also represent its
native C.3 top-shell propagator on every enlarged carrier. -/
theorem packet8GaussianUVC3FractionalTop_enlargedCarrier_grid_gram
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hsize : 8 ≤ packet8UVTorusSize D L) (N : ℤ) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (chirality : Bool)
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) :
    let σ := packet8UVLengthUnit D
    let T := packet8UVTorusSize D L
    let q := fun z : ℤ × ℤ =>
      ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ)
    let S := irModes (gmt20NativeUVRadius N) L
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℤ, N ≤ Q →
      ∃ U W : (ℝ × ℝ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure S
        (infraredReciprocalPoint (packet8GaussianUVSpatialReciprocalEquiv D)
          T (1 / 2, 1 / 2)) (T⁻¹ ^ 2)),
        (∀ x y, ((L : ℂ)^2)⁻¹ * (∑ z ∈ S,
          (σ : ℂ)⁻¹ * nativeUVC3TopShellPropagator
            (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁) j chirality (q z) *
            Complex.exp (Complex.I *
              (momentumPairing (adaptedMode L z) (x - y) : ℂ))) = ⟪U x, W y⟫_ℂ) ∧
        (∀ x, ‖U x‖ ^ 2 ≤ C * σ * Real.rpow 2 (j : ℝ)) ∧
        (∀ y, ‖W y‖ ^ 2 ≤ C * σ * Real.rpow 2 (j : ℝ)) ∧
        (∀ x, (∑' z : ℤ × ℤ,
          packet8GaussianPartialShellMultiplier D j θ chirality (q z) *
            Complex.exp (Complex.I * (momentumPairing (q z) x : ℂ))) =
          ∑ z ∈ S, packet8GaussianPartialShellMultiplier D j θ chirality (q z) *
            Complex.exp (Complex.I * (momentumPairing (q z) x : ℂ))) ∧
        S ⊆ irModes (gmt20NativeUVRadius Q) L := by
  dsimp only
  let σ := packet8UVLengthUnit D
  let T := packet8UVTorusSize D L
  let q := fun z : ℤ × ℤ =>
    ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ)
  let S := irModes (gmt20NativeUVRadius N) L
  obtain ⟨C, hC, hbase⟩ := packet8GaussianPartialShell_enlargedCarrier_grid_gram
    D hL hsize N j hθ₀ hθ₁ chirality hscale
  refine ⟨C, hC, ?_⟩
  intro Q hNQ
  obtain ⟨U, W, hinner, hU, hW, hsum, hsubset⟩ := hbase Q hNQ
  refine ⟨U, W, ?_, hU, hW, hsum, hsubset⟩
  intro x y
  have hsumEq :
      (∑ z ∈ S, (σ : ℂ)⁻¹ *
        nativeUVC3TopShellPropagator
          (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁) j chirality (q z) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L z) (x - y) : ℂ))) =
      ∑ z ∈ S, (σ : ℂ)⁻¹ *
        packet8GaussianPartialShellMultiplier D j θ chirality (q z) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L z) (x - y) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [← packet8GaussianPartialShellMultiplier_eq_nativeUVC3TopShellPropagator
      D j hθ₀ hθ₁ chirality (q z)]
  calc
    _ = ((L : ℂ)^2)⁻¹ * (∑ z ∈ S, (σ : ℂ)⁻¹ *
        packet8GaussianPartialShellMultiplier D j θ chirality (q z) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L z) (x - y) : ℂ))) := by
      rw [hsumEq]
    _ = ⟪U x, W y⟫_ℂ := hinner x y

/-- The antiperiodic phase of an adapted mode changes by the native image
sign under an uncentered displacement. -/
theorem packet8UVAdaptedMode_phase_add_image (L : ℝ) (hL : 0 < L)
    (n k : ℤ × ℤ) (x : ℝ × ℝ) :
    Complex.exp (Complex.I *
      (momentumPairing (adaptedMode L n)
        (x + referenceUV_imageDisplacement L k) : ℂ)) =
      referenceDensityTorusImageSign k * Complex.exp (Complex.I *
        (momentumPairing (adaptedMode L n) x : ℂ)) := by
  change twoPointFourierPhase (adaptedMode L n)
      (x + referenceUV_imageDisplacement L k) =
    referenceDensityTorusImageSign k * twoPointFourierPhase (adaptedMode L n) x
  have hm : referenceDensityShellMomentum L n = adaptedMode L n := rfl
  have hphase (y : ℝ × ℝ) :
      twoPointFourierPhase (adaptedMode L n) y =
      Complex.exp (referenceDensityTorusRawFourierPhase L n (-y)) := by
    unfold twoPointFourierPhase referenceDensityTorusRawFourierPhase dot
    rw [hm, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring_nf
  rw [hphase, hphase, neg_add]
  have hi : -(referenceUV_imageDisplacement L k) =
      (L * ((-k).1 : ℝ), L * ((-k).2 : ℝ)) := by
    simp [referenceUV_imageDisplacement, mul_neg]
  rw [hi, referenceTorus_rawPhase_add_image L hL]
  congr 1
  simp only [referenceDensityTorusImageSign, Prod.fst_neg, Prod.snd_neg]
  simp only [← neg_add, even_neg]

/-- The uncentered Fourier sum retains the antiperiodic wrap sign. Here
`z₀` is the centered representative and `k` is the image index. -/
theorem packet8UVUnitFourierSum_eq_scaled_signedPeriodization_add_image
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hsize : 8 ≤ packet8UVTorusSize D L) (N : ℤ) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ω : Bool)
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D))
    (z₀ : ℝ × ℝ) (hz₀ : packet8UVLengthUnit D • z₀ ∈
      packet8GaussianUVCenteredCell (packet8UVTorusSize D L) (by positivity))
    (k : ℤ × ℤ) :
    ((L : ℂ)^2)⁻¹ *
      ∑ n ∈ irModes (gmt20NativeUVRadius N) L,
        (((packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n -
          (packet7C3Parameters D).irCutoff
            (min (packet7InitialRadius D * (2 : ℝ)^j)
              (gmt20NativeUVRadius N)) 0 (adaptedMode L n) : ℝ) : ℂ) /
          referenceDensityShellDispersion ω (adaptedMode L n)) *
        Complex.exp (Complex.I *
          (momentumPairing (adaptedMode L n)
            (z₀ + referenceUV_imageDisplacement L k) : ℂ)) =
      (packet8UVLengthUnit D : ℂ) * referenceDensityTorusImageSign k *
        packet8GaussianUVAdaptedSignedPeriodization D L j θ ω
          (packet8UVLengthUnit D • z₀) := by
  let S := irModes (gmt20NativeUVRadius N) L
  let a := fun n : ℤ × ℤ =>
    (((packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n -
      (packet7C3Parameters D).irCutoff
        (min (packet7InitialRadius D * (2 : ℝ)^j)
          (gmt20NativeUVRadius N)) 0 (adaptedMode L n) : ℝ) : ℂ) /
      referenceDensityShellDispersion ω (adaptedMode L n))
  have hphase (n : ℤ × ℤ) :
      Complex.exp (Complex.I *
        (momentumPairing (adaptedMode L n)
          (z₀ + referenceUV_imageDisplacement L k) : ℂ)) =
        referenceDensityTorusImageSign k *
          Complex.exp (Complex.I *
            (momentumPairing (adaptedMode L n) z₀ : ℂ)) := by
    exact packet8UVAdaptedMode_phase_add_image L hL n k z₀
  have hsum :
      (∑ n ∈ S, a n * Complex.exp (Complex.I *
        (momentumPairing (adaptedMode L n)
          (z₀ + referenceUV_imageDisplacement L k) : ℂ))) =
        referenceDensityTorusImageSign k *
          ∑ n ∈ S, a n * Complex.exp (Complex.I *
            (momentumPairing (adaptedMode L n) z₀ : ℂ)) := by
    calc
      _ = ∑ n ∈ S, referenceDensityTorusImageSign k *
          (a n * Complex.exp (Complex.I *
            (momentumPairing (adaptedMode L n) z₀ : ℂ))) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hphase n]
        ring
      _ = referenceDensityTorusImageSign k *
          ∑ n ∈ S, a n * Complex.exp (Complex.I *
            (momentumPairing (adaptedMode L n) z₀ : ℂ)) := by
        rw [Finset.mul_sum]
  have hcenter := packet8UVUnitFourierSum_eq_scaled_signedPeriodization
    D hL hsize N j hθ₀ hθ₁ ω hscale z₀ hz₀
  change ((L : ℂ)^2)⁻¹ *
    ∑ n ∈ S, a n * Complex.exp (Complex.I *
      (momentumPairing (adaptedMode L n)
        (z₀ + referenceUV_imageDisplacement L k) : ℂ)) = _
  rw [hsum]
  calc
    ((L : ℂ)^2)⁻¹ *
        (referenceDensityTorusImageSign k *
          ∑ n ∈ S, a n * Complex.exp (Complex.I *
            (momentumPairing (adaptedMode L n) z₀ : ℂ))) =
      referenceDensityTorusImageSign k *
        (((L : ℂ)^2)⁻¹ * ∑ n ∈ S, a n * Complex.exp (Complex.I *
          (momentumPairing (adaptedMode L n) z₀ : ℂ))) := by ring
    _ = referenceDensityTorusImageSign k *
        ((packet8UVLengthUnit D : ℂ) *
          packet8GaussianUVAdaptedSignedPeriodization D L j θ ω
            (packet8UVLengthUnit D • z₀)) := by rw [← hcenter]
    _ = _ := by ring

/-- The weighted smoothed difference of two native fractional top shells,
with the Gaussian potential at width `w`. -/
noncomputable def packet8GaussianUVSmoothedFractionalTopBubbleDifference
    (T w κ : ℝ) (hT : 0 < T) (hw : 0 < w) (h j j' : ℕ)
    (θ θ' : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hθ'₀ : 0 ≤ θ') (hθ'₁ : θ' ≤ 1) (ω : Bool) : ℝ≥0∞ := by
  letI : Fact (0 < T) := ⟨hT⟩
  exact ∫⁻ z, referenceUV_torusScalarEdgeWeight T κ z *
    ‖referenceUV_smoothBubble T
      (nativeUVTorusPotential T w hT hw)
      (nativeUVC3TopBubble T hT
          (packet8GaussianUVFractionalTopDilation θ' hθ'₀ hθ'₁) h j' ω -
        nativeUVC3TopBubble T hT
          (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁) h j ω) z‖ₑ

/-- The uniform native C.3 cutoff comparison applies to the fractional top
shell at every pair of offsets and every enlarged period. -/
theorem packet8GaussianUVFractionalTopBubbleDifference_smoothed_le
    (D : AdaptedInfraredCutoffData) (K : Set ℝ) (hK : IsCompact K)
    (hpos : K ⊆ Set.Ioi 0) (ω : Bool) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) (hL : 0 < L)
        (hsize : 8 ≤ packet8UVTorusSize D L)
        (h j j' : ℕ), h ≤ j → j ≤ j' →
        ∀ (θ θ' : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
          (hθ'₀ : 0 ≤ θ') (hθ'₁ : θ' ≤ 1),
          packet8GaussianUVSmoothedFractionalTopBubbleDifference
              (packet8UVTorusSize D L) w κ
              (mul_pos (div_pos D.shell.dStar.property
                (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))) hL)
              (hpos hw) h j j' θ θ' hθ₀ hθ₁ hθ'₀ hθ'₁ ω ≤
            ENNReal.ofReal (C * (1/4 : ℝ)^j) := by
  obtain ⟨κ, C, hκ, hC, H⟩ :=
    nativeUVC3TopBubbleDifference_smoothed_le K hK hpos ω
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro w hw L hL hsize h j j' hh hj θ θ' hθ₀ hθ₁ hθ'₀ hθ'₁
  let T := packet8UVTorusSize D L
  have hT : 0 < T := by
    dsimp [T, packet8UVTorusSize]
    exact mul_pos (div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))) hL
  letI : Fact (0 < T) := ⟨hT⟩
  have hTlarge : 1 ≤ T := by
    dsimp [T, packet8UVTorusSize] at hsize ⊢
    linarith
  change (∫⁻ z, referenceUV_torusScalarEdgeWeight T κ z *
    ‖referenceUV_smoothBubble T (nativeUVTorusPotential T w hT (hpos hw))
      (nativeUVC3TopBubble T hT
          (packet8GaussianUVFractionalTopDilation θ' hθ'₀ hθ'₁) h j' ω -
        nativeUVC3TopBubble T hT
          (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁) h j ω) z‖ₑ) ≤ _
  simpa [T] using H w hw T hT
      (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁)
      (packet8GaussianUVFractionalTopDilation θ' hθ'₀ hθ'₁)
      h j j' hTlarge hh hj

end TiltedIsing.Impl.RG.Weak51

end

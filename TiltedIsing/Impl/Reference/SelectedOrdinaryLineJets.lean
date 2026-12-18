-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumTorusLine
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLifts
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialInterpolation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Weighted spatial mass of the derivative-bearing ordinary shell line -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters MeasureTheory
open scoped ENNReal ContDiff

/-- Derivatives of total order a+b on a selected spanning line cost
B * r^(a+b) / r in weighted spatial mass. This includes a line hit
twice by a quadratic subtraction or at both ends by distinct ordinary
Taylor remainders (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem absorbedPlanarShell_coordinateWeightedMass (P : GMT20Parameters)
    {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t →
        let r := ((2 : ℝ) ^ j)⁻¹
        t ≤ r →
        (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
          ‖shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w))
            (a,b) x‖ₑ) ≤ ENNReal.ofReal (B * r ^ (a+b) / r) := by
  obtain ⟨A, d, hA, hd, hdecay⟩ := absorbedPlanarShell_coordinateDecay P hc a b
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay hd
  refine ⟨A * I, d/4, by positivity, by positivity, ?_⟩
  intro j z hz w κ t hκ hκ₀ ht r htr
  have hr : 0 < r := by dsimp [r]; positivity
  refine (hmass hr (show 0 ≤ A * r ^ (1+(a+b)) by positivity) hκ hκ₀ ht htr _
    (fun x => ?_)).trans_eq ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hdecay j z hz w x)
  · congr 1
    rw [pow_add, pow_one]
    field_simp [hr.ne']

/-- The Fourier line with coordinate derivatives on the absorbed
covariance, sampled on the same native modes as the undifferentiated line. -/
@[expose] noncomputable def absorbedTorusShellCoordinate (P : GMT20Parameters)
    (c L : ℝ) (j : ℕ) (z : ℂ) (w : ℤˣ) (a b : ℕ) (x : ℝ × ℝ) : ℂ :=
  (((L ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ irModes c L,
    (infraredMomentumPower a b (adaptedMode L n) *
      P.shellMultiplier c j z w (adaptedMode L n)) *
    Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ))

/-- At derivative order zero this is the actual absorbed torus propagator. -/
theorem absorbedTorusShellCoordinate_zero (P : GMT20Parameters)
    (c L : ℝ) (j : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    absorbedTorusShellCoordinate P c L j z w 0 0 x = P.positionPropagator c L j z w x := by
  simp [absorbedTorusShellCoordinate, positionPropagator, infraredMomentumPower]

/-- A displacement acts on the actual finite-volume line. The two
coordinate terms preserve its signs and its Fourier modes. -/
theorem absorbedTorusShellCoordinate_fderiv_apply (P : GMT20Parameters)
    (c L : ℝ) (j : ℕ) (z : ℂ) (w : ℤˣ) (a b : ℕ) (x v : ℝ × ℝ) :
    fderiv ℝ (absorbedTorusShellCoordinate P c L j z w a b) x v =
      v.1 • absorbedTorusShellCoordinate P c L j z w (a+1) b x +
        v.2 • absorbedTorusShellCoordinate P c L j z w a (b+1) x := by
  let S := irModes c L
  let Q := adaptedMode L
  let M (n : ℤ × ℤ) : (ℝ × ℝ) →L[ℝ] ℂ :=
    Complex.I • (Complex.ofRealCLM.comp (momentumPairingCLM (Q n)))
  let A (n : ℤ × ℤ) := infraredMomentumPower a b (Q n) * P.shellMultiplier c j z w (Q n)
  have h (n : ℤ × ℤ) :
      HasFDerivAt (fun y => A n * Complex.exp (M n y))
        ((A n * Complex.exp (M n x)) • M n) x := by
    simpa only [smul_smul] using (M n).hasFDerivAt.cexp.const_mul (A n)
  have hsum := HasFDerivAt.fun_sum (u := S) (fun n _ => h n)
  have hF : HasFDerivAt (absorbedTorusShellCoordinate P c L j z w a b)
      ((((L ^ 2)⁻¹ : ℝ) : ℂ) • ∑ n ∈ S, (A n * Complex.exp (M n x)) • M n) x := by
    unfold absorbedTorusShellCoordinate
    simpa only [S, A, M, Q, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, momentumPairingCLM_apply,
      smul_eq_mul] using hsum.const_mul (((L^2)⁻¹ : ℝ) : ℂ)
  rw [hF.fderiv]
  simp only [absorbedTorusShellCoordinate, smul_apply,
    sum_apply, smul_eq_mul, S, A, M, Q, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, momentumPairingCLM_apply, Complex.real_smul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [infraredMomentumPower, momentumPairing, pow_succ, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

private theorem absorbedTorusShellCoordinate_add_image (P : GMT20Parameters)
    (c L : ℝ) (hL : 0 < L) (j : ℕ) (z : ℂ) (w : ℤˣ) (a b : ℕ)
    (x : ℝ × ℝ) (n : ℤ × ℤ) :
    absorbedTorusShellCoordinate P c L j z w a b (x + referenceUV_imageDisplacement L n) =
      imageSign n * absorbedTorusShellCoordinate P c L j z w a b x := by
  unfold absorbedTorusShellCoordinate
  rw [mul_left_comm (imageSign n)]
  apply congrArg (fun y : ℂ => (((L ^ 2)⁻¹ : ℝ) : ℂ) * y)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h := signedProbePhase_add_period hL.ne' true k n x
  simp only [signedProbePhase, ite_true] at h
  rw [referenceUV_imageDisplacement, h]
  ring

/-- The signed periodization of a derivative-bearing line is bounded by
the corresponding planar mass at the same weight. -/
theorem absorbedTorusShell_coordinateWeightedMass_le_planar (P : GMT20Parameters)
    {c : ℝ} (hc : 0 < c) (a b j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (w : ℤˣ) (L : ℝ) [hL : Fact (0 < L)] (κ t : ℝ) (hκ : 0 ≤ κ) :
    (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • referenceUV_squareCellLift L x) 0) *
      ‖absorbedTorusShellCoordinate P c L j z w a b (referenceUV_squareCellLift L x)‖ₑ) ≤
    ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
      ‖shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w))
        (a,b) x‖ₑ := by
  let Q := referenceUV_toSquareTorus L
  let F := absorbedTorusShellCoordinate P c L j z w a b
  let W (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0)
  let m (q : ℝ × ℝ) := infraredMomentumPower a b q * P.shellMultiplier c j z w q
  let G := shellInverseFourierInterpolation m
  have hz' : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hdiff := P.contDiff_shellMultiplier c hc j hz' w
  have hcompact := P.hasCompactSupport_shellMultiplier c hc j z w
  have hm : ContDiff ℝ ∞ m := (infraredMomentumPower_contDiff a b).mul hdiff
  have hG : shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) (a,b) =
      G := shellInverseFourierInterpolation_multiPartial hdiff hcompact a b
  have himage (x : ℝ × ℝ) : F x = ∑' n : ℤ × ℤ, imageSign n *
      G (x - referenceUV_imageDisplacement L n) :=
    irModeSum_eq_image hc m hm (fun _ hq => by
      simp [m, P.shellMultiplier_eq_zero_of_le c hc j z w hq]) hL.out x
  have hFcont : Continuous F := by
    unfold F absorbedTorusShellCoordinate
    refine continuous_const.mul (continuous_finsetSum _ fun n _ => continuous_const.mul ?_)
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (momentumPairingCLM (adaptedMode L n)).continuous))
  have hW : Measurable W := by
    unfold W referenceUV_steinerEdgeWeight
    simp only [dist_zero_right]
    exact (by fun_prop : Continuous (fun x : ℝ × ℝ =>
      (1 + ‖t • x‖)^2 * Real.exp (2 * κ * √‖t • x‖))).measurable.ennreal_ofReal
  have hweight (x : ℝ × ℝ) : W (referenceUV_squareCellLift L (Q x)) ≤ W x := by
    have hx : ‖Q x‖ ≤ ‖x‖ := by
      change max ‖(x.1 : AddCircle L)‖ ‖(x.2 : AddCircle L)‖ ≤ max ‖x.1‖ ‖x.2‖
      exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
    apply ENNReal.ofReal_le_ofReal
    simp only [referenceUV_steinerEdgeWeight, dist_zero_right, norm_smul,
      referenceUV_squareCellLift_norm L hL.out]
    gcongr
  have hnorm (x : ℝ × ℝ) : ‖F (referenceUV_squareCellLift L (Q x))‖ₑ = ‖F x‖ₑ := by
    let y := referenceUV_squareCellLift L (Q x)
    let n := referenceUV_liftImageIndex L x y
    have hy : y = x + referenceUV_imageDisplacement L n :=
      referenceUV_add_image_of_quotient_eq L x y (referenceUV_squareCellLift_quotient L _)
    change ‖F y‖ₑ = ‖F x‖ₑ
    have hf : F (x + referenceUV_imageDisplacement L n) = imageSign n * F x :=
      absorbedTorusShellCoordinate_add_image P c L hL.out j z w a b x n
    rw [hy, hf, enorm_mul, ← ofReal_norm, norm_imageSign, ENNReal.ofReal_one, one_mul]
  have hmeas : Measurable (fun x => W (referenceUV_squareCellLift L x) *
      ‖F (referenceUV_squareCellLift L x)‖ₑ) :=
    (hW.mul hFcont.enorm.measurable).comp (referenceUV_squareCellLift_measurable L)
  have hgMeas : Measurable G :=
    (continuous_shellInverseFourierInterpolation hm.continuous hcompact.mul_left).measurable
  change (∫⁻ x, W (referenceUV_squareCellLift L x) *
    ‖F (referenceUV_squareCellLift L x)‖ₑ) ≤ _
  rw [← (referenceUV_squareCell_measurePreserving L).lintegral_comp hmeas]
  change (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
    W (referenceUV_squareCellLift L (Q x)) *
      ‖F (referenceUV_squareCellLift L (Q x))‖ₑ) ≤ _
  simp_rw [hnorm]
  calc
    _ ≤ ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
        ∑' n : ℤ × ℤ, W (x + referenceUV_imageDisplacement L n) *
          ‖G (x + referenceUV_imageDisplacement L n)‖ₑ := by
      apply lintegral_mono
      intro x
      change W (referenceUV_squareCellLift L (Q x)) * ‖F x‖ₑ ≤ _
      rw [himage x]
      refine (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans ?_
      rw [← ENNReal.tsum_mul_left]
      conv_lhs => rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
      apply ENNReal.tsum_le_tsum
      intro n
      have he : x - referenceUV_imageDisplacement L (-n) =
          x + referenceUV_imageDisplacement L n := by
        apply Prod.ext <;> simp [referenceUV_imageDisplacement, mul_neg, sub_neg_eq_add]
      have hQ : Q (x + referenceUV_imageDisplacement L n) = Q x :=
        referenceUV_toSquareTorus_add_image L x n
      rw [Equiv.neg_apply, he, enorm_mul, ← ofReal_norm (imageSign _), norm_imageSign,
        ENNReal.ofReal_one, one_mul]
      have hv := hweight (x + referenceUV_imageDisplacement L n)
      rw [hQ] at hv
      exact mul_le_mul' hv le_rfl
    _ = ∫⁻ x, W x * ‖G x‖ₑ := lintegral_square_images_eq L hL.out _
      (hW.mul hgMeas.enorm)
    _ = _ := by rw [hG]

/-- Weighted Haar mass of a differentiated spanning line in the native
period. Use the antiperiodic signed image identity before taking the
modulus. The result retains both powers for a quadratic Taylor jet
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem absorbedTorusShell_coordinateWeightedMass (P : GMT20Parameters)
    {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (L : ℝ) [Fact (0 < L)] (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t →
        let r := ((2 : ℝ) ^ j)⁻¹
        t ≤ r →
        (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • referenceUV_squareCellLift L x) 0) *
          ‖absorbedTorusShellCoordinate P c L j z w a b (referenceUV_squareCellLift L x)‖ₑ) ≤
          ENNReal.ofReal (B * r ^ (a+b) / r) := by
  obtain ⟨B, κ₀, hB, hκ₀, hmass⟩ := absorbedPlanarShell_coordinateWeightedMass P hc a b
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro j z hz w L hL κ t hκ hκcap ht r htr
  exact (absorbedTorusShell_coordinateWeightedMass_le_planar P hc a b j z hz w L κ t hκ).trans
    (hmass j z hz w κ t hκ hκcap ht htr)

end TiltedIsing.Impl.Reference.Packet7R1

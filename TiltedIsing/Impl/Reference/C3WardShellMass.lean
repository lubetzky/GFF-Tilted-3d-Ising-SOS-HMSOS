-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardShellImages
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import all TiltedIsing.Impl.Reference.C3WardShellGevrey
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellMass
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Weighted lines for the absorbed C.3 Ward history -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- A planar stretched-exponential estimate passes to the antiperiodic
image series in the central cell above the volume scale. -/
theorem packet7C3_imageSeries_norm_le (a : ℝ) (ha : 0 < a) :
    ∃ K > (0 : ℝ), ∀ (s L : ℝ), 0 < s → 0 < L → Real.pi / 2 ≤ L*s →
      ∀ (x : ℝ × ℝ), ‖x‖ ≤ L/2 → ∀ (A : ℝ), 0 ≤ A →
        ∀ (f : ℝ × ℝ → ℂ),
          (∀ y, ‖f y‖ ≤ A * Real.exp (-a * Real.sqrt (s*momentumNorm y))) →
          ‖∑' n : ℤ × ℤ, imageSign n * f (x - (L * (n.1 : ℝ), L * (n.2 : ℝ)))‖ ≤
            (A*K) * Real.exp (-(a/2) * Real.sqrt (s*‖x‖)) := by
  let σ := Real.pi / 8
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨K,hK,hSum⟩ := infrared_exp_sqrt_lattice_sum (a/2) σ (by positivity) hσ
  obtain ⟨hSummable,hMass⟩ := hSum σ hσ le_rfl
  refine ⟨K/σ^2,by positivity,?_⟩
  intro s L hs hL hstop x hx A hA f hF
  let e := Real.exp (-(a/2)*Real.sqrt (s*‖x‖))
  let g (n : ℤ × ℤ) := Real.exp (-(a/2)*Real.sqrt (σ*momentumNorm (n.1,n.2)))
  let I (n : ℤ × ℤ) := x - (L * (n.1 : ℝ), L * (n.2 : ℝ))
  let F (n : ℤ × ℤ) := imageSign n *
    f (I n)
  have hdom (n : ℤ × ℤ) : ‖F n‖ ≤ (A*e) * g n := by
    obtain ⟨hc₀,hc₁⟩ := c3CentralImageDistances L hL x hx (-n)
    have hI : x + (L * ((-n).1 : ℝ), L * ((-n).2 : ℝ)) = I n := by
      simp [I, sub_eq_add_neg, mul_neg]
    rw [hI] at hc₀ hc₁
    have hn : momentumNorm (((-n).1 : ℝ), ((-n).2 : ℝ)) = momentumNorm (n.1,n.2) := by
      simp [momentumNorm]
    rw [hn] at hc₁
    have h₀ := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (hc₀.trans (momentumProductNorm_le (I n))) hs.le)
    have h₁ : Real.sqrt (σ * momentumNorm (n.1,n.2)) ≤ Real.sqrt (s * momentumNorm (I n)) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ (L*s/4)*momentumNorm (n.1,n.2) :=
          mul_le_mul_of_nonneg_right (by dsimp [σ]; linarith) (momentumNorm_nonneg _)
        _ = s*((L/4)*momentumNorm (n.1,n.2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hc₁.trans (momentumProductNorm_le (I n))) hs.le
    rw [show F n = _ from rfl, norm_mul, norm_imageSign, one_mul, mul_assoc]
    refine (hF (I n)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp [e,g]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left h₀ ha.le, mul_le_mul_of_nonneg_left h₁ ha.le]
  have hmajor := hSummable.mul_left (A*e)
  have habs : Summable (fun n => ‖F n‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  change ‖∑' n, F n‖ ≤ _
  calc
    _ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' n, (A*e) * g n := habs.tsum_le_tsum hdom hmajor
    _ = (A*e) * ∑' n, g n := tsum_mul_left
    _ ≤ (A*e) * (K/σ^2) := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by ring

/-- The dressed finite shell has stretched-exponential decay in the
central period cell. The bound includes shells below the volume scale,
whose antiperiodic mode sum is zero. -/
theorem packet7C3_positionPropagator_decay :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (G : AdaptedInfraredCutoffData)
      (c : ℝ), 0 < c → ∀ (L : ℝ), 0 < L → ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 →
      ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖x‖ ≤ L/2 →
      let P := packet7C3Parameters G
      let s := c / (2 * (2 : ℝ)^j)
      ‖P.positionPropagator c L j z w x‖ ≤
        (C * s / P.sqrtDisc) * Real.exp (-a * Real.sqrt (s * ‖x‖)) := by
  obtain ⟨C,a,hC,ha,H⟩ := packet7C3_shellMultiplier_inverse_fourier_decay
  obtain ⟨K,hK,hImages⟩ := packet7C3_imageSeries_norm_le a ha
  refine ⟨C*K,a/2,by positivity,by positivity,?_⟩
  intro G c hc L hL j z hz w x hx P s
  have hs : 0 < s := by dsimp [s]; positivity
  have hDisc : 0 < P.sqrtDisc := P.sqrtDisc_pos
  by_cases hSmall : L / 2^j ≤ Real.pi / c
  · unfold positionPropagator
    rw [Finset.sum_eq_zero (fun n _ => ?_), mul_zero]
    · rw [norm_zero]
      positivity
    · have hd := le_two_pow_mul_planeNorm_adaptedMode c hc hL j hSmall n
      have hq : 2 ≤ momentumNorm (s⁻¹ • adaptedMode L n) := by
        have hNorm : momentumNorm (s⁻¹ • adaptedMode L n) =
            s⁻¹ * planeNorm (adaptedMode L n) := momentumNorm_scale _ _ (inv_pos.mpr hs)
        rw [hNorm, ← div_eq_inv_mul, le_div_iff₀ hs]
        change 2*s ≤ planeNorm (adaptedMode L n)
        dsimp [s]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      rw [packet7C3_shellMultiplier_eq_dressedUnit G c hc, wardDressedUnit_zero_above z _ _ hq,
        mul_zero, zero_mul]
  have hstop : Real.pi / 2 ≤ L*s := by
    have hd := (div_lt_div_iff₀ hc (by positivity : (0 : ℝ) < 2^j)).mp (lt_of_not_ge hSmall)
    dsimp [s]
    rw [mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  rw [packet7C3_positionPropagator_eq_image G c hc L hL j z hz w x]
  exact (hImages s L hs hL hstop x hx (C*s/P.sqrtDisc)
    (by positivity) _ (H G c hc j z hz w)).trans_eq (by ring)

private theorem wardSampledLine_add_period
    (c L : ℝ) (hL : 0 < L) (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (n : ℤ × ℤ) :
    let F (x : ℝ × ℝ) := (((L^2)⁻¹ : ℝ) : ℂ) * ∑ k ∈ irModes c L,
      m (adaptedMode L k) * Complex.exp (Complex.I * (momentumPairing (adaptedMode L k) x : ℂ))
    F (x + referenceUV_imageDisplacement L n) = referenceDensityTorusImageSign (-n) * F x := by
  dsimp only
  have hPhase (k : ℤ × ℤ) (y : ℝ × ℝ) :
      Complex.I * (momentumPairing (adaptedMode L k) y : ℂ) =
        referenceDensityTorusRawFourierPhase L k (-y) := by
    have hk : referenceDensityShellMomentum L k = adaptedMode L k := rfl
    rw [referenceDensityTorusRawFourierPhase, hk]
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  have hn : -(referenceUV_imageDisplacement L n) =
      (L * ((-n).1 : ℝ), L * ((-n).2 : ℝ)) := by
    simp [referenceUV_imageDisplacement, mul_neg]
  simp only [hPhase, neg_add, hn, referenceTorus_rawPhase_add_image L hL,
    mul_left_comm, ← Finset.mul_sum]

/-- The absolute value of a sampled antiperiodic line is independent of
the lift chosen for its displacement. -/
theorem packet7C3_sampledLine_norm_cellLift
    (c L : ℝ) [Fact (0 < L)] (hL : 0 < L) (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    let F (x : ℝ × ℝ) := (((L^2)⁻¹ : ℝ) : ℂ) * ∑ k ∈ irModes c L,
      m (adaptedMode L k) * Complex.exp (Complex.I * (momentumPairing (adaptedMode L k) x : ℂ))
    ‖F (referenceUV_squareCellLift L (referenceUV_toSquareTorus L x))‖ = ‖F x‖ := by
  intro F
  let y := referenceUV_squareCellLift L (referenceUV_toSquareTorus L x)
  let n := referenceUV_liftImageIndex L x y
  have h := referenceUV_add_image_of_quotient_eq L x y (referenceUV_squareCellLift_quotient L _)
  change ‖F y‖ = _
  have hF : F (x + referenceUV_imageDisplacement L n) =
      referenceDensityTorusImageSign (-n) * F x := wardSampledLine_add_period c L hL m x n
  rw [show y = x + referenceUV_imageDisplacement L n from h, hF, norm_mul]
  have hn : ‖referenceDensityTorusImageSign (-n)‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  rw [hn, one_mul]

/-- Absolute values of the dressed shell may be evaluated on any lift
of the displacement in the square torus. -/
theorem packet7C3_positionPropagator_norm_cellLift
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (j : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    ‖P.positionPropagator c L j z w
      (referenceUV_squareCellLift L (referenceUV_toSquareTorus L x))‖ =
      ‖P.positionPropagator c L j z w x‖ :=
  packet7C3_sampledLine_norm_cellLift c L hL (P.shellMultiplier c j z w) x

/-- Integrating the central-cell decay bound gives a weighted Haar
mass with the inverse momentum scale and the dispersion factor. -/
theorem packet7C3_haarMass_le_of_central_decay (C a : ℝ) (hC : 0 < C) (ha : 0 < a) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 < B ∧
      ∀ (L : ℝ) [Fact (0 < L)], 0 < L → ∀ (s d : ℝ), 0 < s → 0 < d →
        ∀ line : ℝ × ℝ → ℂ, Continuous line →
          (∀ x, ‖x‖ ≤ L/2 → ‖line x‖ ≤
            (C*s/d) * Real.exp (-a * Real.sqrt (s * ‖x‖))) →
          (∫⁻ p : ReferenceUVSquareTorus L,
            ENNReal.ofReal (‖line (referenceUV_squareCellLift L p)‖ *
              ((1+s*‖p‖)^2 * Real.exp (2*κ*Real.sqrt (s*‖p‖))))) ≤
            ENNReal.ofReal (B / (s*d)) := by
  let F (x : ℝ × ℝ) := (1+‖x‖)^2 * Real.exp (-(a/2)*Real.sqrt ‖x‖)
  have hF : Integrable F := referenceUV_planar_weight_integrable (a/2) (by positivity)
  let J := ∫ x, F x
  have hJ : 0 ≤ J := integral_nonneg fun _ => by dsimp [F]; positivity
  refine ⟨a/4,C*(J+1),by positivity,by positivity,?_⟩
  intro L _ hL s d hs hd line hline hbound
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let A (x : ℝ × ℝ) := ‖line x‖ *
    ((1+s*‖x‖)^2 * Real.exp (2*(a/4)*Real.sqrt (s*‖x‖)))
  have hA : Continuous A := by
    unfold A
    fun_prop
  have hI : IntegrableOn A B := hA.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hM : Integrable (fun x => (C*s/d)*F (s • x)) :=
    (hF.comp_smul hs.ne').const_mul _
  simp_rw [← referenceUV_squareCellLift_norm L hL]
  change (∫⁻ p : ReferenceUVSquareTorus L,
    ENNReal.ofReal (A (referenceUV_squareCellLift L p))) ≤ _
  rw [(referenceUV_squareCellLift_preserving L).lintegral_comp hA.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun x => by
      dsimp [A]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∫ x in B, A x) ≤ ∫ x in B, (C*s/d)*F (s • x) := by
      refine setIntegral_mono_on hI hM.integrableOn measurableSet_closedBall fun x hx => ?_
      have hx' : ‖x‖ ≤ L/2 := by simpa [B, dist_zero_right] using hx
      unfold A
      refine (mul_le_mul_of_nonneg_right (hbound x hx') (by positivity)).trans_eq ?_
      unfold F
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      rw [show -(a/2) * Real.sqrt (s*‖x‖) =
        -a * Real.sqrt (s*‖x‖) + 2*(a/4)*Real.sqrt (s*‖x‖) by ring, Real.exp_add]
      ring
    _ ≤ ∫ x, (C*s/d)*F (s • x) :=
      setIntegral_le_integral hM (Filter.Eventually.of_forall fun _ => by dsimp [F]; positivity)
    _ = C*J/(s*d) := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le)]
      rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change (C*s/d)*((s^2)⁻¹*J) = _
      field_simp
    _ ≤ C*(J+1)/(s*d) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le)
        (mul_nonneg hs.le hd.le)

/-- The complex dressed shell has the weighted Haar line budget with
the distance measured in units of its inverse momentum scale. -/
theorem packet7C3_positionPropagator_haarMass_le :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (G : AdaptedInfraredCutoffData) (c : ℝ),
      0 < c → ∀ (L : ℝ) [Fact (0 < L)], 0 < L →
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ℤˣ),
      let P := packet7C3Parameters G
      let s := c / (2 * (2 : ℝ)^j)
      (∫⁻ p : ReferenceUVSquareTorus L,
        ENNReal.ofReal (‖P.positionPropagator c L j z w (referenceUV_squareCellLift L p)‖ *
          ((1+s*‖p‖)^2 * Real.exp (2*κ*Real.sqrt (s*‖p‖))))) ≤
        ENNReal.ofReal (C / (s*P.sqrtDisc)) := by
  obtain ⟨C,a,hC,ha,H⟩ := packet7C3_positionPropagator_decay
  obtain ⟨κ,B,hκ,hB,hMass⟩ := packet7C3_haarMass_le_of_central_decay C a hC ha
  refine ⟨κ,B,hκ,hB,?_⟩
  intro G c hc L _ hL j z hz w P s
  have hs : 0 < s := by dsimp [s]; positivity
  have hcont : Continuous (P.positionPropagator c L j z w) := by
    unfold positionPropagator momentumPairing
    fun_prop
  exact hMass L hL s P.sqrtDisc hs P.sqrtDisc_pos _ hcont (H G c hc L hL j z hz w)

end TiltedIsing.Impl.Reference

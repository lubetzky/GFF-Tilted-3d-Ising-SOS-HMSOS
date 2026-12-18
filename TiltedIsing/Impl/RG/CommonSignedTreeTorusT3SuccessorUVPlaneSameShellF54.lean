-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedTaylorMass
public import TiltedIsing.Impl.RG.JetKernelTranslatedJetProduct
import TiltedIsing.Impl.RG.JetKernelQuadraticTaylorMass
import TiltedIsing.Impl.RG.JetKernelDirectionalCoordinates
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # Same-shell absolute samples at the independently pinned plane input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory
open scoped ENNReal

local notation "Pt" => ℤ × ℤ

/-- A supported low field pays each coordinate derivative by its
spectral radius, with only the undifferentiated density mass. -/
theorem uvPlaneLowJet_norm_le_of_radius
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) (m : JetMultiIndex) (x : ℂ) :
    ‖(φ.jet m).value x‖ ≤ R ^ m.order * ∫ q, ‖φ.density q‖ ∂φ.spectralMeasure := by
  refine ((φ.jet m).norm_value_le x).trans ?_
  have hjet : Integrable (fun q => ‖(φ.jet m).density q‖) φ.spectralMeasure := by
    simpa only [JetLowFunction.jet_spectralMeasure] using (φ.jet m).density_integrable.norm
  rw [JetLowFunction.jet_spectralMeasure, ← integral_const_mul]
  apply integral_mono_ae hjet (φ.density_integrable.norm.const_mul _)
  filter_upwards [φ.support] with q hq
  rw [JetLowFunction.jet_density, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply jetLegMultiplier_norm_le_of_coordinates
  intro i
  fin_cases i
  · exact (Complex.abs_re_le_norm q).trans hq
  · exact (Complex.abs_im_le_norm q).trans hq

private theorem jetPositionWeight_doubleScale (κ s : ℝ) (z : Pt) :
    jetPositionWeight κ (2*s) ![0,z] = jetPositionWeight (κ * Real.sqrt 2) s ![0,z] := by
  unfold jetPositionWeight
  rw [mul_assoc (2 : ℝ), Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]

/-- The zeroth and directional terms of the plane test are paid at
the same shell as the samples by the same enlarged incoming exponent. -/
theorem physicalT3_planeF54_sameShell_localMass_le_of_scaledJets (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R s : ℝ} (hs : 0 < s) {α : Fin 2 → Fin 4}
      (φ : (i : Fin 2) → JetLowFunction R (α i)) (r : ℂ) (z : Pt) {M : ℝ}
      (hM : 0 ≤ M) (hvalue : ∀ i, ‖(φ i).value r‖ ≤ M)
      (hRe : ‖((φ 1).directional 1).value r‖ ≤ M*s)
      (hIm : ‖((φ 1).directional Complex.I).value r‖ ≤ M*s),
      let ℓ := (φ 0).value r *
        ((φ 1).value r + ((φ 1).directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value r)
      jetPositionWeight κ s ![0,z] * ‖ℓ‖ ≤
        C * M^2 * jetPositionWeight (κ * Real.sqrt 2) s ![0,z] := by
  obtain ⟨C, hC, hbound⟩ := jetPositionWeight_scale_moment κ hκ
  refine ⟨3*C, by positivity, ?_⟩
  intro R s hs α φ r z M hM hvalue hRe hIm ℓ
  let x := jetQuadraticRelativeEquiv.symm z
  let d := (jetPositionDiameter ![(0 : Pt),z] : ℝ)
  let w := jetPositionWeight κ s ![0,z]
  let W := jetPositionWeight (κ * Real.sqrt 2) s ![0,z]
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hd : 0 ≤ d := NNReal.coe_nonneg _
  have hnorm : ‖rgIntegerDisplacement z‖ ≤ d := jetAnchoredPosition_norm_le_diameter x 1
  have h₁ : |(z.1 : ℝ)| ≤ d :=
    (by simpa only [Real.norm_eq_abs, rgIntegerDisplacement] using norm_fst_le (rgIntegerDisplacement z) :
      |(z.1 : ℝ)| ≤ ‖rgIntegerDisplacement z‖).trans hnorm
  have h₂ : |(z.2 : ℝ)| ≤ d :=
    (by simpa only [Real.norm_eq_abs, rgIntegerDisplacement] using norm_snd_le (rgIntegerDisplacement z) :
      |(z.2 : ℝ)| ≤ ‖rgIntegerDisplacement z‖).trans hnorm
  have hdir : ‖((φ 1).directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value r‖ ≤ 2*d*(M*s) := by
    rw [JetLowFunction.directional_coordinate_value]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hr := mul_le_mul h₁ hRe (norm_nonneg _) hd
    have hi := mul_le_mul h₂ hIm (norm_nonneg _) hd
    linarith only [hr, hi]
  have hconstant : w ≤ C*W := by
    have h := hbound (2*s) s (by positivity) hs.le le_rfl 2 ![0,z] 0 (by omega)
    simpa only [pow_zero, one_mul, jetPositionWeight_doubleScale] using h
  have hlinear : (s*d)*w ≤ C*W := by
    have h := hbound (2*s) s (by positivity) hs.le le_rfl 2 ![0,z] 1 (by omega)
    simpa only [pow_one, jetPositionWeight_doubleScale] using h
  have hl : ‖ℓ‖ ≤ M * (M + 2*d*(M*s)) := by
    rw [show ℓ = _ from rfl, norm_mul]
    exact mul_le_mul (hvalue 0) ((norm_add_le _ _).trans (add_le_add (hvalue 1) hdir))
      (norm_nonneg _) hM
  calc
    _ ≤ w * (M * (M + 2*d*(M*s))) := mul_le_mul_of_nonneg_left hl hw
    _ = M^2 * (w + 2*((s*d)*w)) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hconstant
        (mul_le_mul_of_nonneg_left hlinear (by norm_num : (0 : ℝ) ≤ 2))) (sq_nonneg M)
      nlinarith only [h]

/-- At shell zero the independent plane samples use the shell-zero
sampler. A stronger incoming spatial exponent pays the Taylor monomial
at the same scale. The sum is over individual samples, so any mask or
its complement has the same majorant. -/
theorem physicalT3_planeF54_sameShell_sampleMass_le :
    ∃ κCap : ℝ, 0 < κCap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κCap →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : AdaptedInfraredCutoffData) (k : ℕ) (m : JetMultiIndex)
        (z : Pt),
        let s := infraredScale A.shell k
        let sample := @jetTaylorSampling (jetF54SamplingKernel A) A.shell k m.order
        (∑' y : Pt, ENNReal.ofReal (s ^ m.order * jetPositionWeight κ s ![0,y]) *
          ‖jetTaylorMonomial z m * (m.order.factorial : ℂ) * sample z y‖ₑ) ≤
          ENNReal.ofReal (C * (m.order.factorial : ℝ) *
            jetPositionWeight (κ * Real.sqrt 2) s ![0,z]) := by
  obtain ⟨C, κCap, hC, hκCap, hrow⟩ := physicalT3_f54TaylorSampling_output_mass_le
  refine ⟨κCap, hκCap, ?_⟩
  intro κ hκ hκcap
  obtain ⟨M, hM, hmon⟩ := jetTaylorMonomial_scale_moment κ hκ
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  intro A k m z s sample
  have hs : 0 < s := div_pos A.shell.dStar.property (by positivity)
  let x := jetQuadraticRelativeEquiv.symm z
  have hsample := hrow A k hκ.le hκcap x 1 m.order
  have hout (y : Pt) : jetTaylorOutput x 1 y = ![0,y] := jetTaylorOutput_quadratic z y
  simp only [hout] at hsample
  change (∑' y : Pt, ENNReal.ofReal (jetPositionWeight κ s ![0,y]) * ‖sample z y‖ₑ) ≤
    ENNReal.ofReal (C * jetPositionWeight κ s ![0,z]) at hsample
  have hmono := hmon (2*s) s (by positivity) hs.le le_rfl 1 x 1 m
  change s ^ m.order * ‖jetTaylorMonomial z m‖ * jetPositionWeight κ s ![0,z] ≤
    M * jetPositionWeight κ (2*s) ![0,z] at hmono
  rw [jetPositionWeight_doubleScale] at hmono
  have hfact : ‖(m.order.factorial : ℂ)‖ₑ = (m.order.factorial : ℝ≥0∞) := by simp [enorm]
  let J := s ^ m.order * ‖jetTaylorMonomial z m‖
  have hJ : 0 ≤ J := mul_nonneg (pow_nonneg hs.le _) (norm_nonneg _)
  calc
    _ = (m.order.factorial : ℝ≥0∞) * (ENNReal.ofReal J *
        ∑' y : Pt, ENNReal.ofReal (jetPositionWeight κ s ![0,y]) * ‖sample z y‖ₑ) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      simp only [J, ENNReal.ofReal_mul (pow_nonneg hs.le _), enorm_mul, ofReal_norm, hfact]
      ring
    _ ≤ (m.order.factorial : ℝ≥0∞) * (ENNReal.ofReal J *
        ENNReal.ofReal (C * jetPositionWeight κ s ![0,z])) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hsample)
    _ = ENNReal.ofReal ((m.order.factorial : ℝ) * (C * (J * jetPositionWeight κ s ![0,z]))) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hJ]
      congr 2
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hC.le)
        (Nat.cast_nonneg _)).trans_eq ?_
      ring

/-- The actual plane quadratic translated test can multiply a
signed history and its two pairings before taking norms. A retained or
omitted sample mask is allowed independently at every history. -/
theorem physicalT3_planeF54_sameShell_testedSampleMass_le_of_scaledJets :
    ∃ κCap : ℝ, 0 < κCap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κCap →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : AdaptedInfraredCutoffData) (k : ℕ)
        {R : ℝ} {α : Fin 2 → Fin 4} (φ : (i : Fin 2) → JetLowFunction R (α i))
        (z : Pt) (r : ℂ) (m : JetMultiIndex) (hm : m.order = 2)
        (amplitude : ℂ) (keep : Pt → Prop) [DecidablePred keep] {M : ℝ} (hM : 0 ≤ M),
        let b : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
        let hb : (∑ i, (b i).order) < 2 := by simp [b, JetMultiIndex.zero, JetMultiIndex.order]
        let hm' : m.order = 2 - ∑ i, (b i).order := by
          simpa [b, JetMultiIndex.zero, JetMultiIndex.order] using hm
        let word := jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm')
        let s := infraredScale A.shell k
        let sample := @jetTaylorSampling (jetF54SamplingKernel A) A.shell k m.order
        (∀ y : Pt, ‖jetTranslatedJetProduct φ word r ![0,y]‖ ≤ M * s ^ m.order) →
        (∑' y : Pt, if keep y then ENNReal.ofReal (jetPositionWeight κ s ![0,y]) *
          ‖amplitude * (jetTaylorMonomial z m * (m.order.factorial : ℂ) * sample z y *
            jetTranslatedJetProduct φ word r ![0,y])‖ₑ else 0) ≤
          ENNReal.ofReal (M * (C * (m.order.factorial : ℝ) *
            jetPositionWeight (κ * Real.sqrt 2) s ![0,z])) * ‖amplitude‖ₑ := by
  obtain ⟨κCap, hκCap, hb⟩ := physicalT3_planeF54_sameShell_sampleMass_le
  refine ⟨κCap, hκCap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hsample⟩ := hb κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro A k R α φ z r m hm amplitude keep _ M hM b hsmall hm' word s sample htest
  have hs : 0 ≤ s := div_nonneg A.shell.dStar.property.le (by positivity)
  let weight (y : Pt) := ENNReal.ofReal (s ^ m.order * jetPositionWeight κ s ![0,y]) *
    ‖jetTaylorMonomial z m * (m.order.factorial : ℂ) * sample z y‖ₑ
  have hbound := hsample A k m z
  calc
    _ ≤ ∑' y : Pt, (ENNReal.ofReal M * ‖amplitude‖ₑ) * weight y := by
      apply ENNReal.tsum_le_tsum
      intro y
      by_cases hy : keep y
      · rw [ite_eq_left hy]
        have hpoint := ENNReal.ofReal_le_ofReal (htest y)
        rw [ofReal_norm, ENNReal.ofReal_mul hM] at hpoint
        simp only [enorm_mul, weight, ENNReal.ofReal_mul (pow_nonneg hs _)]
        refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hpoint))).trans_eq ?_
        ring
      · rw [ite_eq_right hy]
        exact bot_le
    _ ≤ (ENNReal.ofReal M * ‖amplitude‖ₑ) * ENNReal.ofReal (C * (m.order.factorial : ℝ) *
          jetPositionWeight (κ * Real.sqrt 2) s ![0,z]) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl hbound
    _ = _ := by rw [ENNReal.ofReal_mul hM]; ac_rfl

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVGaussianTheta
public import TiltedIsing.Impl.RG.ReferenceUVTorusUniformComparison
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! # The periodized Gaussian reference potential satisfies the potential bounds `ReferenceUVTorusPotentialBounds`

The potential is
`v₀(y) = π⁻¹ e^{-|y|²}` (the formula of `Reference.gaussianPotential`), periodized on the square
torus of side `L`:
`v_L([y]) = Σ_{m ∈ ℤ²} v₀(y + L m) = π⁻¹ θ_L(y₁) θ_L(y₂)`. For every `κ ≥ 0` it
satisfies `ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂` with constants
independent of `L ≥ 1`.
-/

public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace TiltedIsing.Impl.RG

/-- `θ_L` on the circle `ℝ / L ℤ`. -/
@[expose] noncomputable def referenceUV_thetaCircle (L : ℝ) : AddCircle L → ℝ :=
  (referenceUV_thetaSum_periodic referenceUV_gauss0 L).lift

theorem referenceUV_thetaCircle_coe (L u : ℝ) :
    referenceUV_thetaCircle L (u : AddCircle L) = referenceUV_theta L u :=
  Function.Periodic.lift_coe _ u

/-- **The periodized Gaussian reference potential** on the square torus of side `L`. -/
@[expose] noncomputable def referenceUV_gaussianTorusPotential (L : ℝ) :
    ReferenceUVSquareTorus L → ℂ :=
  fun z => ((Real.pi⁻¹ * referenceUV_thetaCircle L z.1 * referenceUV_thetaCircle L z.2 : ℝ) : ℂ)

theorem referenceUV_gaussianTorusPotential_toSquareTorus (L : ℝ) (y : ℝ × ℝ) :
    referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L y) =
      ((Real.pi⁻¹ * referenceUV_theta L y.1 * referenceUV_theta L y.2 : ℝ) : ℂ) := by
  simp only [referenceUV_gaussianTorusPotential, referenceUV_toSquareTorus,
    referenceUV_thetaCircle_coe]

/-- The potential is the periodization of `v₀(y) = π⁻¹ e^{-|y|²}`. -/
theorem referenceUV_gaussianTorusPotential_eq_tsum {L : ℝ} (hL : 1 ≤ L) (y : ℝ × ℝ) :
    referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L y) =
      ((∑' m : ℤ × ℤ, Real.pi⁻¹ *
        Real.exp (-((y.1 + L * m.1) ^ 2 + (y.2 + L * m.2) ^ 2)) : ℝ) : ℂ) := by
  rw [referenceUV_gaussianTorusPotential_toSquareTorus]
  congr 1
  have h1 := referenceUV_thetaSum_summable (fun x => (referenceUV_gaussJet_le x).1) hL y.1
  have h2 := referenceUV_thetaSum_summable (fun x => (referenceUV_gaussJet_le x).1) hL y.2
  have n1 : Summable fun a : ℤ => ‖referenceUV_gauss0 (y.1 + L * a)‖ :=
    h1.congr fun a => (Real.norm_of_nonneg (by unfold referenceUV_gauss0; positivity)).symm
  have n2 : Summable fun a : ℤ => ‖referenceUV_gauss0 (y.2 + L * a)‖ :=
    h2.congr fun a => (Real.norm_of_nonneg (by unfold referenceUV_gauss0; positivity)).symm
  rw [mul_assoc, referenceUV_theta, referenceUV_thetaSum, referenceUV_thetaSum,
    tsum_mul_tsum_of_summable_norm n1 n2, ← tsum_mul_left]
  apply tsum_congr
  intro m
  simp only [referenceUV_gauss0, ← Real.exp_add]
  ring_nf

private theorem edgeWeight_one_le (κ r : ℝ) (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    1 ≤ referenceUV_edgeWeight κ r := by
  unfold referenceUV_edgeWeight
  have h1 : 1 ≤ (1 + r) ^ 2 := one_le_pow₀ (by linarith)
  have h2 : 1 ≤ Real.exp (2 * κ * Real.sqrt r) := Real.one_le_exp (by positivity)
  nlinarith

private theorem edgeWeight_mono (κ : ℝ) (hκ : 0 ≤ κ) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    referenceUV_edgeWeight κ r ≤ referenceUV_edgeWeight κ s := by
  unfold referenceUV_edgeWeight
  apply mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity)))
    (Real.exp_pos _).le (by positivity)

private theorem edgeWeight_max_le (κ : ℝ) (hκ : 0 ≤ κ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    referenceUV_edgeWeight κ (max a b) ≤
      referenceUV_edgeWeight κ a * referenceUV_edgeWeight κ b := by
  have h1 := edgeWeight_one_le κ a hκ ha
  have h2 := edgeWeight_one_le κ b hκ hb
  rcases le_total a b with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- The one-dimensional profile `(1+r)² e^{2κ√r} e^{-r²/4} ≤ e^{κ²+18} e^{-r²/8}`. -/
private theorem profile_le (κ : ℝ) (_hκ : 0 ≤ κ) {r : ℝ} (hr : 0 ≤ r) :
    referenceUV_edgeWeight κ r * Real.exp (-r ^ 2 / 4) ≤
      Real.exp (κ ^ 2 + 18) * Real.exp (-(1 / 8) * r ^ 2) := by
  unfold referenceUV_edgeWeight
  have h1 : (1 + r) ^ 2 ≤ Real.exp (2 * r) := by
    have := Real.add_one_le_exp r
    calc (1 + r) ^ 2 ≤ Real.exp r ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = Real.exp (2 * r) := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : 2 * κ * Real.sqrt r ≤ κ ^ 2 + r := by
    nlinarith [sq_nonneg (κ - Real.sqrt r), Real.sq_sqrt hr]
  calc (1 + r) ^ 2 * Real.exp (2 * κ * Real.sqrt r) * Real.exp (-r ^ 2 / 4)
      ≤ Real.exp (2 * r) * Real.exp (κ ^ 2 + r) * Real.exp (-r ^ 2 / 4) := by
        gcongr
    _ = Real.exp (κ ^ 2 + 18 + (-(1 / 8) * r ^ 2 + (3 * r - r ^ 2 / 8 - 18))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (κ ^ 2 + 18 + -(1 / 8) * r ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (r - 12)]
    _ = _ := by rw [Real.exp_add]

/-- The circle integral of the weighted Gaussian envelope, uniformly in `L`. -/
private theorem circle_lintegral_le (κ : ℝ) (hκ : 0 ≤ κ) (L : ℝ) [hL : Fact (0 < L)] :
    (∫⁻ x : AddCircle L, ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖ *
      Real.exp (-‖x‖ ^ 2 / 4))) ≤
      ENNReal.ofReal (Real.exp (κ ^ 2 + 18) * Real.sqrt (Real.pi / (1 / 8))) := by
  rw [← AddCircle.lintegral_preimage L (-(L / 2))]
  have hcongr : ∀ a ∈ Ioc (-(L / 2)) (-(L / 2) + L),
      ENNReal.ofReal (referenceUV_edgeWeight κ ‖(a : AddCircle L)‖ *
        Real.exp (-‖(a : AddCircle L)‖ ^ 2 / 4)) =
      ENNReal.ofReal (referenceUV_edgeWeight κ |a| * Real.exp (-|a| ^ 2 / 4)) := by
    intro a ha
    have : ‖(a : AddCircle L)‖ = |a| := by
      rw [AddCircle.norm_coe_eq_abs_iff (p := L) hL.out.ne', abs_of_pos hL.out, abs_le]
      constructor <;> linarith [ha.1, ha.2]
    rw [this]
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  calc (∫⁻ a : ℝ, ENNReal.ofReal (referenceUV_edgeWeight κ |a| * Real.exp (-|a| ^ 2 / 4)))
      ≤ ∫⁻ a : ℝ, ENNReal.ofReal (Real.exp (κ ^ 2 + 18) * Real.exp (-(1 / 8) * a ^ 2)) := by
        apply lintegral_mono
        intro a
        apply ENNReal.ofReal_le_ofReal
        have := profile_le κ hκ (abs_nonneg a)
        rw [sq_abs] at this ⊢
        exact this
    _ = ENNReal.ofReal (Real.exp (κ ^ 2 + 18) * Real.sqrt (Real.pi / (1 / 8))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _)
          (Filter.Eventually.of_forall fun a => by positivity),
          integral_const_mul, integral_gaussian]

private theorem thetaCircle_le {L : ℝ} (hL : 1 ≤ L) (x : AddCircle L) :
    |referenceUV_thetaCircle L x| ≤
      10 * (∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ) ^ 2)) * Real.exp (-‖x‖ ^ 2 / 4) := by
  induction x using QuotientAddGroup.induction_on with
  | H u =>
    rw [referenceUV_thetaCircle_coe]
    exact (referenceUV_theta_jets_le hL u).1

private theorem thetaCircle_continuous {L : ℝ} (hL : 1 ≤ L) :
    Continuous (referenceUV_thetaCircle L) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff]
  have : referenceUV_thetaCircle L ∘ QuotientAddGroup.mk = referenceUV_theta L := by
    funext u; exact referenceUV_thetaCircle_coe L u
  rw [this]
  exact (referenceUV_theta_contDiff hL).continuous

private theorem theta_neg (L u : ℝ) : referenceUV_theta L (-u) = referenceUV_theta L u := by
  unfold referenceUV_theta referenceUV_thetaSum
  rw [← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro a
  simp only [Equiv.neg_apply, Int.cast_neg, referenceUV_gauss0]
  ring_nf

private theorem norm_iteratedFDeriv_fst_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {i : ℕ}
    (hi : i ≤ 2) (y : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun y : ℝ × ℝ => h y.1) y‖ ≤ ‖iteratedFDeriv ℝ i h y.1‖ := by
  have e := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right hh y
    (i := i) (by exact_mod_cast hi)
  change ‖iteratedFDeriv ℝ i (h ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) y‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc _ ≤ ‖iteratedFDeriv ℝ i h y.1‖ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
    _ = _ := mul_one _

private theorem norm_iteratedFDeriv_snd_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {i : ℕ}
    (hi : i ≤ 2) (y : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun y : ℝ × ℝ => h y.2) y‖ ≤ ‖iteratedFDeriv ℝ i h y.2‖ := by
  have e := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hh y
    (i := i) (by exact_mod_cast hi)
  change ‖iteratedFDeriv ℝ i (h ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) y‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc _ ≤ ‖iteratedFDeriv ℝ i h y.2‖ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
    _ = _ := mul_one _

private theorem theta_iteratedFDeriv_le {L : ℝ} (hL : 1 ≤ L) {i : ℕ} (hi : i ≤ 2) (u : ℝ) :
    ‖iteratedFDeriv ℝ i (referenceUV_theta L) u‖ ≤
      10 * (∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ) ^ 2)) *
        Real.exp (-‖(u : AddCircle L)‖ ^ 2 / 4) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  obtain ⟨h0, h1, h2⟩ := referenceUV_theta_jets_le hL u
  interval_cases i
  · simpa using h0
  · simpa [iteratedDeriv_one] using h1
  · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2

/-- **The potential bounds `ReferenceUVTorusPotentialBounds` for the periodized Gaussian.**
For every `κ ≥ 0` there are constants such that, for every side `L ≥ 1`,
the periodized Gaussian `v_L` satisfies `ReferenceUVTorusPotentialBounds L κ`. -/
theorem referenceUV_gaussianTorusPotential_bounds (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ vInf v₁ v₂ : ℝ, 0 ≤ vInf ∧ 0 ≤ v₁ ∧ 0 ≤ v₂ ∧
      ∀ (L : ℝ) [Fact (0 < L)], 1 ≤ L →
        ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ (referenceUV_gaussianTorusPotential L) := by
  set M : ℝ := 10 * (∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ) ^ 2)) with hMdef
  have hM : 0 ≤ M := by
    rw [hMdef]; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => (Real.exp_pos _).le)
  set I : ℝ := Real.exp (κ ^ 2 + 18) * Real.sqrt (Real.pi / (1 / 8)) with hIdef
  have hI : 0 ≤ I := by positivity
  have hpi : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  refine ⟨Real.pi⁻¹ * M ^ 2, Real.pi⁻¹ * M ^ 2 * I ^ 2, Real.pi⁻¹ * 4 * M ^ 2 * I ^ 2,
    by positivity, by positivity, by positivity, ?_⟩
  intro L _ hL
  set v := referenceUV_gaussianTorusPotential L
  let E : AddCircle L → ℝ := fun x => Real.exp (-‖x‖ ^ 2 / 4)
  have hE1 (x : AddCircle L) : E x ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := sq_nonneg ‖x‖; linarith)
  have hE0 (x : AddCircle L) : 0 ≤ E x := (Real.exp_pos _).le
  have hθ (x : AddCircle L) : |referenceUV_thetaCircle L x| ≤ M * E x := thetaCircle_le hL x
  have hθc := thetaCircle_continuous hL
  have hvc : Continuous v := by
    refine Complex.continuous_ofReal.comp ?_
    exact ((continuous_const.mul (hθc.comp continuous_fst)).mul (hθc.comp continuous_snd))
  have hvpt (z : ReferenceUVSquareTorus L) : ‖v z‖ ≤ Real.pi⁻¹ * M ^ 2 * (E z.1 * E z.2) := by
    simp only [v, referenceUV_gaussianTorusPotential, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hpi]
    have a1 := hθ z.1
    have a2 := hθ z.2
    calc Real.pi⁻¹ * |referenceUV_thetaCircle L z.1| * |referenceUV_thetaCircle L z.2|
        ≤ Real.pi⁻¹ * (M * E z.1) * (M * E z.2) := by gcongr
      _ = _ := by ring
  -- the circle integral and the product weight
  have hcirc := circle_lintegral_le κ hκ L
  let F : AddCircle L → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖ * Real.exp (-‖x‖ ^ 2 / 4))
  have hFm : Measurable F := by
    unfold F referenceUV_edgeWeight; fun_prop
  have hprod : (∫⁻ z : ReferenceUVSquareTorus L, F z.1 * F z.2) ≤ ENNReal.ofReal (I ^ 2) := by
    rw [Measure.volume_eq_prod, lintegral_prod_mul hFm.aemeasurable hFm.aemeasurable,
      sq, ENNReal.ofReal_mul hI]
    exact mul_le_mul' hcirc hcirc
  have hweight (z : ReferenceUVSquareTorus L) (c : ℝ) (hc : 0 ≤ c) :
      referenceUV_torusScalarEdgeWeight L κ z * ENNReal.ofReal (c * (E z.1 * E z.2)) ≤
        ENNReal.ofReal c * (F z.1 * F z.2) := by
    have e1 := edgeWeight_one_le κ ‖z.1‖ hκ (norm_nonneg _)
    have e2 := edgeWeight_one_le κ ‖z.2‖ hκ (norm_nonneg _)
    have e0 := edgeWeight_one_le κ ‖z‖ hκ (norm_nonneg _)
    have h1 := hE0 z.1
    have h2 := hE0 z.2
    unfold referenceUV_torusScalarEdgeWeight F
    rw [← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith) h1), ← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    have hw := edgeWeight_max_le κ hκ (norm_nonneg z.1) (norm_nonneg z.2)
    rw [Prod.norm_def]
    calc referenceUV_edgeWeight κ (max ‖z.1‖ ‖z.2‖) * (c * (E z.1 * E z.2))
        ≤ (referenceUV_edgeWeight κ ‖z.1‖ * referenceUV_edgeWeight κ ‖z.2‖) *
            (c * (E z.1 * E z.2)) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = c * ((referenceUV_edgeWeight κ ‖z.1‖ * E z.1) *
            (referenceUV_edgeWeight κ ‖z.2‖ * E z.2)) := by ring
  refine ⟨hvc, ?_, ?_, ?_, ?_⟩
  · -- evenness
    intro z
    have hneg (x : AddCircle L) : referenceUV_thetaCircle L (-x) = referenceUV_thetaCircle L x := by
      induction x using QuotientAddGroup.induction_on with
      | H u =>
        rw [← QuotientAddGroup.mk_neg, referenceUV_thetaCircle_coe, referenceUV_thetaCircle_coe,
          theta_neg]
    simp only [v, referenceUV_gaussianTorusPotential, Prod.fst_neg, Prod.snd_neg, hneg]
  · -- sup bound
    intro z
    refine (hvpt z).trans ?_
    have : E z.1 * E z.2 ≤ 1 := by nlinarith [hE1 z.1, hE1 z.2, hE0 z.1, hE0 z.2]
    calc Real.pi⁻¹ * M ^ 2 * (E z.1 * E z.2) ≤ Real.pi⁻¹ * M ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := mul_one _
  · -- weighted variation
    have hint : Integrable v volume := by
      refine Integrable.of_bound hvc.aestronglyMeasurable (Real.pi⁻¹ * M ^ 2) ?_
      refine Filter.Eventually.of_forall fun z => (hvpt z).trans ?_
      have : E z.1 * E z.2 ≤ 1 := by nlinarith [hE1 z.1, hE1 z.2, hE0 z.1, hE0 z.2]
      calc Real.pi⁻¹ * M ^ 2 * (E z.1 * E z.2) ≤ Real.pi⁻¹ * M ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_one _
    have hpt (z : ReferenceUVSquareTorus L) : ‖v z‖ₑ * referenceUV_torusScalarEdgeWeight L κ z ≤
        ENNReal.ofReal (Real.pi⁻¹ * M ^ 2) * (F z.1 * F z.2) := by
      rw [mul_comm]
      calc referenceUV_torusScalarEdgeWeight L κ z * ‖v z‖ₑ ≤
          referenceUV_torusScalarEdgeWeight L κ z *
            ENNReal.ofReal (Real.pi⁻¹ * M ^ 2 * (E z.1 * E z.2)) := by
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hvpt z)
        _ ≤ _ := hweight z _ (by positivity)
    rw [Measure.variation_withDensityᵥ hint, lintegral_withDensity_eq_lintegral_mul₀
      hvc.measurable.enorm.aemeasurable
      (referenceUV_torusScalarEdgeWeight_measurable L κ).aemeasurable]
    refine (lintegral_mono fun z => hpt z).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hprod).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  · -- Hessian
    have hT := referenceUV_theta_contDiff hL
    let P : ℝ × ℝ → ℝ := fun y => referenceUV_theta L y.1 * referenceUV_theta L y.2
    have hP1 : ContDiff ℝ 2 (fun y : ℝ × ℝ => referenceUV_theta L y.1) := hT.comp contDiff_fst
    have hP2 : ContDiff ℝ 2 (fun y : ℝ × ℝ => referenceUV_theta L y.2) := hT.comp contDiff_snd
    have hP : ContDiff ℝ 2 P := hP1.mul hP2
    have hVeq : v ∘ referenceUV_toSquareTorus L =
        Complex.ofRealLI ∘ (Real.pi⁻¹ • P) := by
      funext y
      simp only [Function.comp_apply, v, referenceUV_gaussianTorusPotential_toSquareTorus,
        Complex.ofRealLI_apply, Pi.smul_apply, smul_eq_mul, P, mul_assoc]
    have hsP : ContDiff ℝ 2 (Real.pi⁻¹ • P) := hP.const_smul (Real.pi⁻¹)
    have hbound (y : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 (v ∘ referenceUV_toSquareTorus L) y‖ ≤
        Real.pi⁻¹ * 4 * M ^ 2 * (E (y.1 : AddCircle L) * E (y.2 : AddCircle L)) := by
      rw [hVeq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hsP.contDiffAt le_rfl,
        iteratedFDeriv_const_smul_apply hP.contDiffAt, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hpi]
      have hm := norm_iteratedFDeriv_mul_le hP1 hP2 y (n := 2) le_rfl
      have hb (i : ℕ) (hi : i ≤ 2) :
          ‖iteratedFDeriv ℝ i (fun y : ℝ × ℝ => referenceUV_theta L y.1) y‖ *
            ‖iteratedFDeriv ℝ (2 - i) (fun y : ℝ × ℝ => referenceUV_theta L y.2) y‖ ≤
          (M * E (y.1 : AddCircle L)) * (M * E (y.2 : AddCircle L)) :=
        mul_le_mul ((norm_iteratedFDeriv_fst_le hT hi y).trans (theta_iteratedFDeriv_le hL hi _))
          ((norm_iteratedFDeriv_snd_le hT (by omega) y).trans
            (theta_iteratedFDeriv_le hL (by omega) _)) (norm_nonneg _)
          (mul_nonneg hM (hE0 _))
      have hsum : (∑ i ∈ Finset.range (2 + 1), ((2 : ℕ).choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y : ℝ × ℝ => referenceUV_theta L y.1) y‖ *
          ‖iteratedFDeriv ℝ (2 - i) (fun y : ℝ × ℝ => referenceUV_theta L y.2) y‖) ≤
          4 * ((M * E (y.1 : AddCircle L)) * (M * E (y.2 : AddCircle L))) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have c0 : (((2 : ℕ).choose 0 : ℕ) : ℝ) = 1 := by norm_num
        have c1 : (((2 : ℕ).choose 1 : ℕ) : ℝ) = 2 := by norm_num
        have c2 : (((2 : ℕ).choose 2 : ℕ) : ℝ) = 1 := by norm_num
        have b0 := hb 0 (by norm_num)
        have b1 := hb 1 (by norm_num)
        have b2 := hb 2 le_rfl
        rw [c0, c1, c2]
        have s0 : (2 : ℕ) - 0 = 2 := rfl
        have s1 : (2 : ℕ) - 1 = 1 := rfl
        have s2 : (2 : ℕ) - 2 = 0 := rfl
        rw [s0] at b0 ⊢
        rw [s1] at b1 ⊢
        rw [s2] at b2 ⊢
        linarith
      calc Real.pi⁻¹ * ‖iteratedFDeriv ℝ 2 P y‖
          ≤ Real.pi⁻¹ * (4 * ((M * E (y.1 : AddCircle L)) * (M * E (y.2 : AddCircle L)))) :=
            mul_le_mul_of_nonneg_left (hm.trans hsum) hpi
        _ = _ := by ring
    let Dfun : ReferenceUVSquareTorus L → ℝ≥0∞ :=
      fun z => ENNReal.ofReal (Real.pi⁻¹ * 4 * M ^ 2 * (E z.1 * E z.2))
    have hD (y : ℝ × ℝ) : Dfun (referenceUV_toSquareTorus L y) =
        ENNReal.ofReal (Real.pi⁻¹ * 4 * M ^ 2 *
          (E (y.1 : AddCircle L) * E (y.2 : AddCircle L))) := by
      simp only [Dfun, referenceUV_toSquareTorus]
    refine ⟨by rw [hVeq]; exact Complex.ofRealLI.contDiff.comp hsP, Dfun, ?_, ?_, ?_⟩
    · unfold Dfun E; fun_prop
    · intro y
      rw [hD, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbound y)
    · refine (lintegral_mono fun z => hweight z (Real.pi⁻¹ * 4 * M ^ 2) (by positivity)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl hprod).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]

/-! ## Statement

* Source: §5.7.2 [`sec:height-covariance`] (the comparison with "the signed plane shells of the integrated reference action of `lem:gaussian-uv-input`"); the
 three potential bounds.
* Lean: `referenceUV_gaussianTorusPotential_bounds`;
 `referenceUV_gaussianTorusPotential_eq_tsum` (the potential is the
 periodization `Σ_m v₀(y + L m)` of `v₀(y) = π⁻¹ e^{-|y|²}`).
* Quantifier order: `∀ κ ≥ 0, ∃ vInf v₁ v₂ ≥ 0, ∀ L ≥ 1`: the constants
 depend only on `κ`. Explicitly `vInf = π⁻¹M²`, `v₁ = π⁻¹M²I²`,
 `v₂ = 4π⁻¹M²I²` with `M = 10 Σ_a e^{-a²/16}`,
 `I = e^{κ²+18} √(8π)`.
* Premises: `κ ≥ 0`, `L ≥ 1` (no decay hypothesis: everything is proved
 for the Gaussian).
-/

end TiltedIsing.Impl.RG

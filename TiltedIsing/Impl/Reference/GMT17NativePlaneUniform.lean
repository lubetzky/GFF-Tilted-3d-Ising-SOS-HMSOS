-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLine
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! # Bounds for the dressed line on a compact incoming-ratio disc

At a fixed scale, the normalized multiplier (6.43)–(6.45) is the
free smooth multiplier times the dressing quotient. The momentum
derivatives have a common support and uniform integral bounds on
every closed ratio disc strictly inside the unit disc. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG MeasureTheory Set Filter
open scoped ContDiff Topology FourierTransform

private theorem covarianceLift_factor (j : ℕ) (z : ℂ) (γ : Fin 4) (p : ℝ × ℝ) :
    covarianceLift j z γ p =
      covarianceLift j 0 γ p * ((1 + z) / (1 + z * (cutoffLift j p : ℂ))) := by
  simp only [covarianceLift, add_zero, zero_mul, mul_one, div_eq_mul_inv]
  ring

private def ratioDomain : Set (ℂ × (ℝ × ℝ)) := {a | ‖a.1‖ < 1}

private theorem ratioDomain_open : IsOpen ratioDomain :=
  isOpen_lt continuous_fst.norm continuous_const

private def momentumBox : Set (ℝ × ℝ) :=
  Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3) ×ˢ Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3)

private theorem momentumBox_compact : IsCompact momentumBox :=
  isCompact_Icc.prod isCompact_Icc

private theorem covarianceLift_tsupport_subset (j : ℕ) (z : ℂ) (γ : Fin 4) :
    tsupport (covarianceLift j z γ) ⊆ momentumBox := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro p hp
  have h (i : ℝ) (hi : |i| ≤ 2 * Real.pi / 3) :
      i ∈ Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3) := abs_le.mp hi
  exact ⟨h _ (le_of_not_ge fun h' => hp (covarianceLift_zero_of_axis j z γ (Or.inl h'))),
    h _ (le_of_not_ge fun h' => hp (covarianceLift_zero_of_axis j z γ (Or.inr h')))⟩

private theorem cutoffLift_unit_interval (j : ℕ) (p : ℝ × ℝ) :
    0 ≤ cutoffLift j p ∧ cutoffLift j p ≤ 1 := by
  cases j with
  | zero =>
    have h (x : ℝ) : 0 ≤ topFactor x ∧ topFactor x ≤ 1 := by
      unfold topFactor GMT17NativeShell.theta
      have ha := GMT17NativeShell.cdf_range ((x + Real.pi / 2) / GMT17NativeShell.width)
      have hb := GMT17NativeShell.cdf_range ((-x + Real.pi / 2) / GMT17NativeShell.width)
      refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (show 1 * _ ≤ 1 by simpa using hb.2)
    rw [cutoffLift, topLift]
    refine ⟨mul_nonneg (h _).1 (h _).1, ?_⟩
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (h p.1).2 (h p.2).1).trans
        (show 1 * topFactor p.2 ≤ 1 by simpa only [one_mul] using (h p.2).2)
  | succ j => exact GMT17NativeShell.cutoff_range (j + 1) p

private theorem covarianceLift_joint_contDiffOn (j : ℕ) (γ : Fin 4) :
    ContDiffOn ℝ ∞ (fun a : ℂ × (ℝ × ℝ) => covarianceLift j a.1 γ a.2) ratioDomain := by
  have hχ : ContDiff ℝ ∞ (fun a : ℂ × (ℝ × ℝ) => (cutoffLift j a.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((cutoffLift_gevrey j).1.comp contDiff_snd)
  have hD : ContDiff ℝ ∞ (fun a : ℂ × (ℝ × ℝ) => 1 + a.1 * (cutoffLift j a.2 : ℂ)) :=
    contDiff_const.add (contDiff_fst.mul hχ)
  have hden (a : ℂ × (ℝ × ℝ)) (ha : a ∈ ratioDomain) :
      1 + a.1 * (cutoffLift j a.2 : ℂ) ≠ 0 := by
    have hr : ‖a.1‖ < 1 := ha
    have hc := cutoffLift_unit_interval j a.2
    intro he
    have he' := congrArg norm (eq_neg_of_add_eq_zero_right he)
    rw [norm_mul, norm_neg, norm_one, Complex.norm_real, Real.norm_of_nonneg hc.1] at he'
    have hle := mul_le_mul_of_nonneg_left hc.2 (norm_nonneg a.1)
    linarith
  rw [show (fun a : ℂ × (ℝ × ℝ) => covarianceLift j a.1 γ a.2) =
    (fun a => covarianceLift j 0 γ a.2 * ((1 + a.1) / (1 + a.1 * (cutoffLift j a.2 : ℂ)))) from
      funext fun a => covarianceLift_factor j a.1 γ a.2]
  have hN : ContDiff ℝ ∞ (fun a : ℂ × (ℝ × ℝ) => 1 + a.1) :=
    contDiff_const.add contDiff_fst
  have hfree : ContDiff ℝ ∞ (fun a : ℂ × (ℝ × ℝ) => covarianceLift j 0 γ a.2) :=
    (covarianceLift_contDiff j (by simp) γ).comp contDiff_snd
  intro a ha
  have hN' := hN.contDiffAt (x := a)
  have hD' := hD.contDiffAt (x := a)
  have hf' := hfree.contDiffAt (x := a)
  simpa only [div_eq_mul_inv] using
    (hf'.mul (hN'.mul (hD'.fun_inv (hden a ha)))).contDiffWithinAt

private theorem norm_iteratedFDeriv_slice_le (j : ℕ) (γ : Fin 4) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (covarianceLift j z γ) p‖ ≤
      ‖iteratedFDeriv ℝ k (fun a : ℂ × (ℝ × ℝ) => covarianceLift j a.1 γ a.2) (z, p)‖ := by
  let F := fun a : ℂ × (ℝ × ℝ) => covarianceLift j a.1 γ a.2
  let G := fun a : ℂ × (ℝ × ℝ) => F ((z, 0) + a)
  let U := {a : ℂ × (ℝ × ℝ) | (z, 0) + a ∈ ratioDomain}
  let E : (ℝ × ℝ) →L[ℝ] ℂ × (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℂ).prod
    (ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have he (q : ℝ × ℝ) : E q = (0, q) := rfl
  have hU : IsOpen U := ratioDomain_open.preimage (continuous_const.add continuous_id)
  have hEU : IsOpen (E ⁻¹' U) := hU.preimage E.continuous
  have hp : E p ∈ U := by simpa [U, he, ratioDomain] using hz
  have hG : ContDiffOn ℝ ∞ G U :=
    (covarianceLift_joint_contDiffOn j γ).comp ((contDiff_const.add contDiff_id).contDiffOn)
      (fun _ h => h)
  have hcomp := E.iteratedFDerivWithin_comp_right hG hU.uniqueDiffOn hEU.uniqueDiffOn hp
    (show (k : ℕ∞ω) ≤ ∞ by simp)
  rw [iteratedFDerivWithin_of_isOpen k hEU (show p ∈ E ⁻¹' U from hp),
    iteratedFDerivWithin_of_isOpen k hU hp] at hcomp
  have hslice : G ∘ E = covarianceLift j z γ := by
    funext q
    simp [G, F, he]
  rw [hslice] at hcomp
  have hshift : iteratedFDeriv ℝ k G (E p) = iteratedFDeriv ℝ k F (z, p) := by
    dsimp only [G]
    rw [iteratedFDeriv_comp_add_left k (z, 0), he]
    simp
  have hE : ‖E‖ ≤ 1 := by
    apply E.opNorm_le_bound zero_le_one
    intro q
    simp [he]
  rw [hcomp, hshift]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hE)

/-- Uniform momentum derivative integrals for the fixed-scale dressed shell
on any compact incoming-ratio disc. -/
theorem covarianceLift_iteratedFDeriv_integral_le (j : ℕ) (γ : Fin 4) (k : ℕ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖z‖ ≤ r →
      (∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (covarianceLift j z γ) p‖) ≤ B := by
  let K : Set (ℂ × (ℝ × ℝ)) := Metric.closedBall 0 r ×ˢ momentumBox
  let f := fun a : ℂ × (ℝ × ℝ) => covarianceLift j a.1 γ a.2
  have hK : IsCompact K := (isCompact_closedBall 0 r).prod momentumBox_compact
  have hKU : K ⊆ ratioDomain := fun a ha => by
    have hz := Metric.mem_closedBall.mp ha.1
    rw [dist_zero_right] at hz
    exact hz.trans_lt hr₁
  have hfc : ContinuousOn (fun a => ‖iteratedFDeriv ℝ k f a‖) K :=
    (ContinuousOn.continuousOn_iteratedFDeriv (covarianceLift_joint_contDiffOn j γ)
      ratioDomain_open (show (k : ℕ∞ω) ≤ ∞ by simp)).norm.mono hKU
  have hk₀ : (0, 0) ∈ K := by
    exact ⟨by simpa using hr₀, ⟨⟨by simp; positivity, by simp; positivity⟩,
      ⟨by simp; positivity, by simp; positivity⟩⟩⟩
  obtain ⟨a, _, hmax⟩ := hK.exists_isMaxOn ⟨_, hk₀⟩ hfc
  refine ⟨volume.real momentumBox * ‖iteratedFDeriv ℝ k f a‖, by positivity, ?_⟩
  intro z hz
  let d := fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ k (covarianceLift j z γ) p‖
  have hd₀ (p : ℝ × ℝ) (hp : p ∉ momentumBox) : d p = 0 := by
    have he : iteratedFDeriv ℝ k (covarianceLift j z γ) p = 0 := by
      by_contra hn
      exact hp (covarianceLift_tsupport_subset j z γ (support_iteratedFDeriv_subset k hn))
    simp [d, he]
  have hset : (∫ p, d p) = ∫ p in momentumBox, d p := by
    rw [← integral_indicator (momentumBox_compact.isClosed.measurableSet)]
    apply congrArg (fun g : ℝ × ℝ → ℝ => ∫ p, g p)
    funext p
    by_cases hp : p ∈ momentumBox
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, hd₀ p hp]
  change (∫ p, d p) ≤ _
  rw [hset]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs, mul_comm]
  apply norm_setIntegral_le_of_norm_le_const momentumBox_compact.measure_lt_top
  intro p hp
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_iteratedFDeriv_slice_le j γ k (hz.trans_lt hr₁) p).trans
    (hmax ⟨by simpa using hz, hp⟩)

private theorem covarianceLift_fourier_power_le (j : ℕ) (γ : Fin 4) (k : ℕ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖z‖ ≤ r → ∀ v : ℝ × ℝ, ‖v‖ = 1 → ∀ w : ℝ × ℝ,
      |momentumPairing v w| ^ k *
        ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ (covarianceLift j z γ) w‖ ≤ B := by
  choose A hA₀ hA using fun d => covarianceLift_iteratedFDeriv_integral_le j γ d hr₀ hr₁
  refine ⟨(2 : ℝ) ^ k * ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (k + 1), A p.2,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hA₀ _), ?_⟩
  intro z hz v hv w
  have hs := covarianceLift_contDiff j (hz.trans_lt hr₁) γ
  have hi (d : ℕ) :
      Integrable (fun p => ‖iteratedFDeriv ℝ d (covarianceLift j z γ) p‖) :=
    ((hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).integrable_of_hasCompactSupport
      ((covarianceLift_hasCompactSupport j z γ).iteratedFDeriv d).norm
  have h := fourierIteratedIntegrationByPartsBound (covarianceLift j z γ) k hs hi v w
  simp only [norm_iteratedFDeriv_zero, momentumPairingCLM_apply, hv, one_pow, pow_zero,
    mul_one, one_mul, mul_zero, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_)
    (show 0 ≤ (2 : ℝ) ^ k by positivity))
  have hp₀ : p.1 = 0 := by
    have h := (Finset.mem_product.mp hp).1
    simpa using h
  rw [hp₀]
  simpa using hA p.2 z hz

/-- At fixed scale the dressed line decays to arbitrary polynomial order,
uniformly for incoming ratios in a compact subdisc of the unit disc. -/
theorem covarianceLift_interpolation_decay_uniform (j : ℕ) (γ : Fin 4) (k : ℕ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ r → ∀ x : ℝ × ℝ,
      ‖shellInverseFourierInterpolation (covarianceLift j z γ) x‖ * (1 + ‖x‖) ^ k ≤ C := by
  obtain ⟨B₀, hB₀, hb₀⟩ := covarianceLift_fourier_power_le j γ 0 hr₀ hr₁
  obtain ⟨B, hB, hb⟩ := covarianceLift_fourier_power_le j γ k hr₀ hr₁
  let s := 2 * Real.pi
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨(s ^ 2)⁻¹ * ((2 : ℝ) ^ k * (B₀ + s ^ k * B)), by positivity, ?_⟩
  intro z hz x
  let y : ℝ × ℝ := (-x.1 / s, -x.2 / s)
  let F := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ (covarianceLift j z γ)
  have hG : ‖shellInverseFourierInterpolation (covarianceLift j z γ) x‖ =
      (s ^ 2)⁻¹ * ‖F y‖ := by
    rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hv₁ : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by norm_num [Prod.norm_def]
  have hv₂ : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by norm_num [Prod.norm_def]
  have hy₁ : |x.1| = s * |y.1| := by
    simp only [y, abs_div, abs_neg, abs_of_pos hs]
    field_simp
  have hy₂ : |x.2| = s * |y.2| := by
    simp only [y, abs_div, abs_neg, abs_of_pos hs]
    field_simp
  have h₀ : ‖F y‖ ≤ B₀ := by simpa using hb₀ z hz (1, 0) hv₁ y
  have h₁ : |y.1| ^ k * ‖F y‖ ≤ B := by
    simpa [momentumPairing] using hb z hz (1, 0) hv₁ y
  have h₂ : |y.2| ^ k * ‖F y‖ ≤ B := by
    simpa [momentumPairing] using hb z hz (0, 1) hv₂ y
  have hpow : ‖x‖ ^ k * ‖F y‖ ≤ s ^ k * B := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hy₁, hy₂]
    rcases le_total |y.1| |y.2| with h | h
    · rw [max_eq_right (mul_le_mul_of_nonneg_left h hs.le), mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h₂ (by positivity)
    · rw [max_eq_left (mul_le_mul_of_nonneg_left h hs.le), mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  rw [hG, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hx : ‖x‖ ≤ 1
  · have h : (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ (2 : ℝ) ^ k * B₀ :=
        (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by
          rw [mul_comm ‖F y‖]
          exact mul_le_mul_of_nonneg_left h₀ (by positivity))
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h : (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge hx]) _
    calc
      ‖F y‖ * (1 + ‖x‖) ^ k ≤ ‖F y‖ * (2 * ‖x‖) ^ k :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖x‖ ^ k * ‖F y‖) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ k * (s ^ k * B) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hB₀

/-- On a compact incoming-ratio disc, a small change of the ratio changes
the shell multiplier uniformly in its momentum argument. -/
theorem covarianceLift_uniform_ratio (j : ℕ) (γ : Fin 4) {r : ℝ} (hr : r < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → dist z w < δ →
      ∀ p : ℝ × ℝ, ‖covarianceLift j z γ p - covarianceLift j w γ p‖ < ε := by
  let K : Set (ℂ × (ℝ × ℝ)) := Metric.closedBall 0 r ×ˢ momentumBox
  let f := fun a : ℂ × (ℝ × ℝ) => covarianceLift j a.1 γ a.2
  have hK : IsCompact K := (isCompact_closedBall 0 r).prod momentumBox_compact
  have hKU : K ⊆ ratioDomain := fun a ha => by
    have hz := Metric.mem_closedBall.mp ha.1
    rw [dist_zero_right] at hz
    exact hz.trans_lt hr
  have hUC := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous
      ((covarianceLift_joint_contDiffOn j γ).continuousOn.mono hKU))
  obtain ⟨δ, hδ, h⟩ := hUC ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z w hz hw hd p
  by_cases hp : p ∈ momentumBox
  · have hz' : (z, p) ∈ K := ⟨by simpa using hz, hp⟩
    have hw' : (w, p) ∈ K := ⟨by simpa using hw, hp⟩
    have hd' : dist (z, p) (w, p) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg (x := z) (y := w))] using hd
    simpa only [f, dist_eq_norm] using h (z, p) hz' (w, p) hw' hd'
  · have hzero (a : ℂ) : covarianceLift j a γ p = 0 := by
      by_contra hn
      exact hp (covarianceLift_tsupport_subset j a γ (subset_closure hn))
    simpa only [hzero, sub_self, norm_zero] using hε

/-- The fixed-scale multiplier is uniformly bounded over a compact
incoming-ratio disc, including outside its common momentum support. -/
theorem covarianceLift_norm_le_compact (j : ℕ) (γ : Fin 4) {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ r → ∀ p : ℝ × ℝ, ‖covarianceLift j z γ p‖ ≤ C := by
  let K : Set (ℂ × (ℝ × ℝ)) := Metric.closedBall 0 r ×ˢ momentumBox
  let f := fun a : ℂ × (ℝ × ℝ) => covarianceLift j a.1 γ a.2
  have hK : IsCompact K := (isCompact_closedBall 0 r).prod momentumBox_compact
  have hKU : K ⊆ ratioDomain := fun a ha => by
    have hz := Metric.mem_closedBall.mp ha.1
    rw [dist_zero_right] at hz
    exact hz.trans_lt hr
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((covarianceLift_joint_contDiffOn j γ).continuousOn.mono hKU : ContinuousOn f K)
  refine ⟨max C 0, le_max_right _ _, fun z hz p => ?_⟩
  by_cases hp : p ∈ momentumBox
  · have he : (z, p) ∈ K := ⟨by simpa using hz, hp⟩
    exact (hC (z, p) he).trans (le_max_left _ _)
  · have he : covarianceLift j z γ p = 0 := by
      by_contra hn
      exact hp (covarianceLift_tsupport_subset j z γ (subset_closure hn))
    rw [he, norm_zero]
    exact le_max_right _ _

end TiltedIsing.Impl.Reference.GMT17Native

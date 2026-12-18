-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalarPlane
public import TiltedIsing.Impl.Reference.C3WardZeroStopLimit
public import Mathlib.Analysis.Analytic.Basic
import all TiltedIsing.Impl.Reference.C3WardUVScalarPlane
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # Iterated UV and plane limit of the native two-labelled scalar -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem wardUVVariation_bound {γ : ℝ} (hγ : 0 < γ) (r : ℕ)
    {a E : ℝ≥0∞} (hE : E ≠ ⊤) (h : (ENNReal.ofReal γ)^r * a ≤ E) :
    a ≠ ⊤ ∧ a.toReal * γ^r ≤ E.toReal := by
  have ha : a ≠ ⊤ := by
    intro he
    rw [he, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne')] at h
    exact hE (top_le_iff.mp h)
  refine ⟨ha, ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ.le,
    mul_comm] using ENNReal.toReal_mono hE h

private theorem wardUVOrder_bound {γ : ℝ} (hγ : 0 < γ) (u : ℂ) (r : ℕ)
    (x : ℂ) (E : ℝ) (h : ‖x‖ * γ^r ≤ E) :
    ‖u^r * x‖ ≤ E * (‖u‖ / γ)^r := by
  rw [norm_mul, norm_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hγ _)]
  rw [mul_comm E, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) _)

private theorem wardUVPlaneVariation_le_of_etvDist
    {ι : Type*} {l : Filter ι} [l.NeBot] {a A : ℝ≥0∞} (ha : a ≠ ⊤)
    (U : ι → VectorMeasure (ℝ × ℝ) ℂ) (V : VectorMeasure (ℝ × ℝ) ℂ)
    (hU : ∀ i, a * (U i).variation univ ≤ A)
    (hV : Tendsto (fun i => VectorMeasure.etvDist (U i) V) l (𝓝 0)) :
    a * V.variation univ ≤ A := by
  have hlim : Tendsto (fun i => A + a * VectorMeasure.etvDist (U i) V) l (𝓝 A) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hV (Or.inr ha))
  refine ge_of_tendsto hlim (Eventually.of_forall fun i => ?_)
  have h := VectorMeasure.etvDist_triangle V (U i) 0
  rw [VectorMeasure.etvDist_comm V (U i), add_comm] at h
  have hb : V.variation univ ≤ (U i).variation univ + VectorMeasure.etvDist (U i) V := by
    simpa only [VectorMeasure.etvDist, sub_zero] using h
  calc
    _ ≤ a * ((U i).variation univ + VectorMeasure.etvDist (U i) V) :=
      mul_le_mul' le_rfl hb
    _ = a * (U i).variation univ + a * VectorMeasure.etvDist (U i) V := mul_add _ _ _
    _ ≤ _ := add_le_add (hU i) le_rfl

private theorem wardUVPlaneSeries_analytic {s γ : ℝ} {d : ℂ} {A : ℝ≥0∞}
    (hγ : 0 < γ) (hd : 0 < ‖d‖) (hA : A ≠ ⊤)
    (V : ℕ → VectorMeasure (ℝ × ℝ) ℂ) (hVf : ∀ r, IsFiniteMeasure (V r).variation)
    (hMass : ∀ r, (ENNReal.ofReal γ)^r * (V r).variation univ ≤ A)
    (φ : (ℝ × ℝ) → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    AnalyticOnNhd ℂ (fun g : ℂ => ∑' r, (g / d)^r *
      ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[ContinuousLinearMap.mul ℝ ℂ; V r])
      (ball 0 (γ * ‖d‖ / 2)) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let U := ball (0 : ℂ) (γ * ‖d‖ / 2)
  let b r := ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[B; V r]
  let f r (g : ℂ) := (g / d)^r * b r
  obtain ⟨_, hLimit, D, hD, hBounds⟩ := packet7C3WardUVPeriodicTest_tendsto s φ hφ hc
  have hPlane (y : ℝ × ℝ) : ‖packet7C3WardUVPlaneTest s φ y‖ ≤ D :=
    le_of_tendsto (hLimit y).norm (hBounds.mono fun L hL => hL y)
  let E := D * ‖B‖ * A.toReal
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hCoeff (r : ℕ) : ‖b r‖ * γ^r ≤ E := by
    let finiteV := hVf r
    have hNorm : ‖b r‖ ≤ D * ‖B‖ * (V r).variation.real univ :=
      VectorMeasure.norm_integral_le_of_norm_le_const (.of_forall hPlane)
    exact (mul_le_mul_of_nonneg_right hNorm (pow_nonneg hγ.le _)).trans (by
      rw [mul_assoc, Measure.real_def]
      exact mul_le_mul_of_nonneg_left (wardUVVariation_bound hγ r hA (hMass r)).2 (by positivity))
  have hBound (r : ℕ) (g : ℂ) (hg : g ∈ U) : ‖f r g‖ ≤ E * (1/2 : ℝ)^r := by
    refine (wardUVOrder_bound hγ (g / d) r (b r) E (hCoeff r)).trans ?_
    have hz : ‖g / d‖ / γ ≤ 1/2 := by
      rw [norm_div, div_div, div_le_iff₀ (mul_pos hd hγ)]
      linarith [mem_ball_zero_iff.mp hg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz r) hE
  have hSumm := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num)).mul_left E
  have hConv := (tendstoUniformlyOn_tsum_nat hSumm hBound).tendstoLocallyUniformlyOn
  have hf (r : ℕ) : AnalyticOnNhd ℂ (f r) U := fun _ _ =>
    ((analyticAt_id.div_const (c := d)).pow r).mul analyticAt_const
  have hn : ∀ᶠ N : ℕ in atTop, DifferentiableOn ℂ
      (fun g => ∑ r ∈ Finset.range N, f r g) U :=
    Eventually.of_forall fun N => ((Finset.range N).analyticOnNhd_fun_sum
      fun r _ => hf r).differentiableOn
  exact (hConv.differentiableOn hn isOpen_ball).analyticOnNhd isOpen_ball

/-- The contact-inclusive UV volume limit with the holomorphic raw series
on the same signed smoothed measures. The density calibration multiplies
this series after the UV and volume passages. -/
theorem packet7C3WardUVScalar_iteratedPlane_with_analyticRaw (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    ∃ γ > 0, ∀ ω : Fin 2 → ℤˣ, ∃ V : ℕ → VectorMeasure (ℝ × ℝ) ℂ,
      (∀ r, IsFiniteMeasure (V r).variation) ∧
      (∀ φ : (ℝ × ℝ) → ℂ, Continuous φ → HasCompactSupport φ →
        AnalyticOnNhd ℂ (fun g : ℂ => ∑' r, (g / (P.discriminant : ℂ))^r *
          ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[ContinuousLinearMap.mul ℝ ℂ; V r])
          (ball 0 (γ * ‖(P.discriminant : ℂ)‖ / 2))) ∧
      ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ (Jhat : Fin 2 → (ℝ × ℝ) → ℂ), (∀ i, HasCompactSupport (Jhat i)) →
      let φ p := Jhat 0 (P.chart (-p)) * Jhat 1 (P.chart p)
      Continuous φ → HasCompactSupport φ →
      let B := ContinuousLinearMap.mul ℝ ℂ
      let W (L : Ici (1 : ℝ)) (N : ℕ) :=
        packet7C3WardZeroStopWeights G g L.val N (ω 0) (ω 1) (Jhat 0) (Jhat 1)
      let uv (L : Ici (1 : ℝ)) := limUnder atTop (fun N : ℕ => scalarPart (W L N).1.mixedLog)
      let z := g / (P.discriminant : ℂ)
      let C := (∏ i, packet7C3WardLabelCalibration G g (ω i)) * 2
      let plane := C * ∑' r, z^r * ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[B; V r]
      Tendsto uv atTop (𝓝 plane) := by
  intro s P
  obtain ⟨hs, k, hk, t, ht⟩ := packet7C3_selectedTopCarrier G
  obtain ⟨γ, hγ, A, hA, H⟩ := nativeUVC3TopSmoothed_totalVariation s hs t
  obtain ⟨δ, hδ, L₀, N₀, hVac⟩ := packet7C3WardUVVacuum_ne_zero_on_disc G
  let Δ := ‖(P.discriminant : ℂ)‖
  have hΔ : 0 < Δ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne')
  let Side := Ici (1 : ℝ)
  let scale (L : Side) : Side := ⟨max 1 (s*L.val), le_max_left _ _⟩
  have hscale : Tendsto scale atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun x => ?_
    refine ⟨⟨max 1 (x.val/s), le_max_left _ _⟩, fun L hL => ?_⟩
    have hx : x.val/s ≤ L.val := (le_max_right _ _).trans hL
    exact ((div_le_iff₀ hs).mp hx).trans (by rw [mul_comm]; exact le_max_right _ _)
  refine ⟨min γ (δ / (2*Δ)), lt_min hγ (div_pos hδ (by positivity)), ?_⟩
  intro ω
  let χ i := decide (ω i = 1)
  obtain ⟨U,V,hUV,hU,hV,_⟩ := H χ
  have hUf (L : Side) (r : ℕ) : IsFiniteMeasure (U L r).variation :=
    ⟨lt_top_iff_ne_top.mpr (wardUVVariation_bound hγ r hA (hU L r)).1⟩
  have hVf (r : ℕ) : IsFiniteMeasure (V r).variation := by
    obtain ⟨L,hL⟩ := ((hV r).eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
    have finiteUL := hUf L r
    have : IsFiniteMeasure (V r - U L r).variation := by
      refine ⟨?_⟩
      change VectorMeasure.etvDist (V r) (U L r) < ⊤
      rw [VectorMeasure.etvDist_comm]
      exact hL.trans ENNReal.one_lt_top
    rw [show V r = (V r - U L r) + U L r from (sub_add_cancel _ _).symm]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  have hMassV (r : ℕ) : (ENNReal.ofReal γ)^r * (V r).variation univ ≤ A :=
    wardUVPlaneVariation_le_of_etvDist (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (fun L => U L r) (V r) (fun L => hU L r) (hV r)
  have hγ' : min γ (δ / (2*Δ)) ≤ γ := min_le_left _ _
  have hBall : ball (0 : ℂ) (min γ (δ / (2*Δ)) * Δ / 2) ⊆ ball 0 (γ*Δ/2) :=
    ball_subset_ball (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ' hΔ.le) (by norm_num))
  refine ⟨V,hVf,fun φ hφ hc =>
    (wardUVPlaneSeries_analytic hγ hΔ hA V hVf hMassV φ hφ hc).mono hBall,?_⟩
  intro g hg Jhat hJhat φ hφ hc B W uv z C plane
  let F (L : Side) := packet7C3WardUVPeriodicTest s L.val φ
  let I (L : Side) (r : ℕ) := ∫ᵛ y, F L y ∂[B; U (scale L) r]
  let b (r : ℕ) := ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[B; V r]
  have hz : ‖z‖ < γ := hg.trans_le (min_le_left _ _)
  have hg' : ‖g‖ < δ/2 := by
    have h := hg.trans_le (min_le_right _ _)
    rw [norm_div] at h
    have h' := (div_lt_iff₀ hΔ).mp h
    rwa [show δ / (2*Δ) * Δ = δ/2 by field_simp] at h'
  obtain ⟨hF,_,D,hD,hBound⟩ := packet7C3WardUVPeriodicTest_tendsto s φ hφ hc
  have hS : Summable (fun r : ℕ => (‖z‖ / γ)^r) :=
    summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hγ.le) ((div_lt_one hγ).mpr hz)
  have hEach (r : ℕ) : Tendsto (fun L : Side => z^r * I L r) atTop (𝓝 (z^r * b r)) := by
    let finiteV := hVf r
    exact (packet7C3WardUVPeriodicTest_integral_tendsto s φ hφ hc (fun L => U (scale L) r)
      (V r) (fun L => hUf (scale L) r) ((hV r).comp hscale)).const_mul _
  have hBnd (L : Side) (r : ℕ) {E : ℝ} (hE : 0 ≤ E) (hbL : ∀ y, ‖F L y‖ ≤ E) :
      ‖I L r‖ * γ^r ≤ E * ‖B‖ * A.toReal := by
    let finiteUL := hUf (scale L) r
    have hNorm : ‖I L r‖ ≤ E * ‖B‖ * (U (scale L) r).variation.real univ :=
      VectorMeasure.norm_integral_le_of_norm_le_const (.of_forall hbL)
    exact (mul_le_mul_of_nonneg_right hNorm (pow_nonneg hγ.le _)).trans (by
      rw [mul_assoc, Measure.real_def]
      exact mul_le_mul_of_nonneg_left (wardUVVariation_bound hγ r hA (hU (scale L) r)).2 (by positivity))
  have hPlane := tendsto_tsum_of_dominated_convergence
    (hS.mul_left (D * ‖B‖ * A.toReal)) hEach
    (hBound.mono fun L hL r => wardUVOrder_bound hγ z r _ _ (hBnd L r hD hL))
  refine (hPlane.const_mul C).congr' ?_
  let lower : Side := ⟨max 1 (max L₀ s⁻¹), le_max_left _ _⟩
  filter_upwards [eventually_ge_atTop lower] with L hLarge
  have hL : 0 < L.val := zero_lt_one.trans_le L.property
  have hL₀ : L₀ ≤ L.val := (le_max_left _ _).trans ((le_max_right _ _).trans hLarge)
  have hTside : 1 ≤ s*L.val := by
    have h := (le_max_right L₀ s⁻¹).trans ((le_max_right (1 : ℝ) _).trans hLarge)
    rw [inv_eq_one_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
  let T := s * L.val
  let hT := mul_pos hs hL
  let periodPositive : Fact (0 < T) := ⟨hT⟩
  obtain ⟨E, hE, hEL⟩ := packet7C3WardUVPeriodicTest_bounded s L.val hL φ hc
  let X (M r : ℕ) := nativeUVC3TopSmoothed T s hT hs t M r χ
  let J (M r : ℕ) := ∫ᵛ y, F L y ∂[B; X M r]
  have hX (M r : ℕ) : (ENNReal.ofReal γ)^r * VectorMeasure.etvDist (X M r) (U (scale L) r) ≤
      A * (3/4 : ℝ≥0∞)^M := by
    have h := hUV (scale L) t M r
    simpa only [scale, max_eq_right hTside] using h
  have hMass (M r : ℕ) : (ENNReal.ofReal γ)^r * (X M r).variation univ ≤ A + A := by
    have h := mul_le_mul' (le_refl ((ENNReal.ofReal γ)^r))
      (VectorMeasure.etvDist_triangle (X M r) (U (scale L) r) 0)
    simp only [mul_add, VectorMeasure.etvDist, sub_zero] at h
    refine h.trans (add_le_add ((hX M r).trans ?_) (hU (scale L) r))
    have hθ : (3/4 : ℝ≥0∞) < 1 := by norm_num [ENNReal.div_lt_iff]
    exact mul_le_of_le_one_right' (pow_le_one' hθ.le _)
  have hTop : A + A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hA,hA⟩
  have hXf (M r : ℕ) : IsFiniteMeasure (X M r).variation :=
    ⟨lt_top_iff_ne_top.mpr (wardUVVariation_bound hγ r hTop (hMass M r)).1⟩
  have hDom (M r : ℕ) : ‖z^r * J M r‖ ≤ (E * ‖B‖ * (A+A).toReal) * (‖z‖/γ)^r := by
    let finiteX := hXf M r
    apply wardUVOrder_bound hγ
    have hNorm : ‖J M r‖ ≤ E * ‖B‖ * (X M r).variation.real univ :=
      VectorMeasure.norm_integral_le_of_norm_le_const (.of_forall hEL)
    exact (mul_le_mul_of_nonneg_right hNorm (pow_nonneg hγ.le _)).trans (by
      rw [mul_assoc, Measure.real_def]
      exact mul_le_mul_of_nonneg_left (wardUVVariation_bound hγ r hTop (hMass M r)).2 (by positivity))
  have hLim (r : ℕ) : Tendsto (fun M => z^r * J M r) atTop (𝓝 (z^r * I L r)) := by
    apply Tendsto.const_mul
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let E' := E * ‖B‖ * A.toReal / γ^r
    have hErr (M : ℕ) : ‖J M r - I L r‖ ≤ E' * (3/4 : ℝ)^M := by
      let finiteX := hXf M r
      let finiteU := hUf (scale L) r
      have htM : A * (3/4 : ℝ≥0∞)^M ≠ ⊤ := ENNReal.mul_ne_top hA (by finiteness)
      have h := (wardUVVariation_bound hγ r htM (hX M r)).2
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, show (3/4 : ℝ≥0∞).toReal = 3/4 by norm_num [ENNReal.toReal_div]] at h
      refine (wardUVIntegral_sub_le (X M r) (U (scale L) r) (F L) (hF L).measurable hEL).trans ?_
      calc
        _ ≤ E * ‖B‖ * (A.toReal * (3/4 : ℝ)^M / γ^r) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hγ _)).mpr h) (by positivity)
        _ = _ := by unfold E'; ring
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).const_mul E'
    rw [mul_zero] at h
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall hErr) h
  have hCut := tendsto_tsum_of_dominated_convergence (hS.mul_left (E * ‖B‖ * (A+A).toReal))
    hLim (.of_forall hDom)
  let n (N : ℕ) := ((N : ℤ)-k-1).toNat
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ((M : ℤ)+k+1)
    filter_upwards [eventually_ge_atTop N] with N' hN'
    have h := hN.trans (Int.ofNat_le.mpr hN')
    unfold n
    omega
  have hRead : ∀ᶠ N : ℕ in atTop, C * (∑' r, z^r * J (n N) r) = scalarPart (W L N).1.mixedLog := by
    obtain ⟨N₁,hN₁⟩ := exists_nat_ge (max (k+2) N₀)
    filter_upwards [eventually_ge_atTop N₁] with N hN
    have hN' := hN₁.trans (Int.ofNat_le.mpr hN)
    let M := n N
    have hM : 1 ≤ M := by have := (le_max_left (k+2) N₀).trans hN'; dsimp [M,n]; omega
    have hIndex : (M : ℤ)+k+1 = N := by have := (le_max_left (k+2) N₀).trans hN'; dsimp [M,n]; omega
    have hAct (x : ℂ) (hx : x ∈ closedBall 0 (3/2 : ℝ)) :
        scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G)
          packet7Gaussian (x*g) L.val ((M : ℤ)+k+1)) ≠ 0 := by
      rw [hIndex]
      apply hVac L.val hL₀ N ((le_max_right _ _).trans hN')
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)).trans_lt (by linarith)
    have hSum := packet7C3WardUVScalar_smoothed_modes_hasSum_of_vacuum G g L.val hL k hs hk
      t M hM (ht L.val hL M) ω Jhat hJhat hTside hAct
    dsimp only at hSum
    rw [hIndex] at hSum
    rw [← tsum_mul_left]
    apply (hSum.congr_fun ?_).tsum_eq
    intro r
    let finiteX := hXf M r
    have h := packet7C3WardUVPeriodicTest_integral s L.val hL φ hc (X M r)
    dsimp only at h
    rw [show J M r = _ from h]
    let Y := ((L.val : ℂ)^2)⁻¹ * ∑' q, ∫ᵛ y,
      packet7C3WardUVFourierTest s φ (packet7C3WardPeriodicMode L.val q) y ∂[B; X M r]
    change C * (z^r * Y) = (z^r * (∏ i, packet7C3WardLabelCalibration G g (ω i)) * 2) * Y
    dsimp only [C]
    ring
  exact ((hCut.comp hn).const_mul C |>.congr' hRead).limUnder_eq.symm

/-- In the actual selected run the fixed-period limits of the UV scalar
converge to the smoothed plane tests, order by order and then summed on
one common disc. Both labels and the physical Fourier profiles are
arbitrary. The upper multiplier is the selected residual dilation. -/
theorem packet7C3WardUVScalar_iteratedPlane (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    ∃ γ > 0, ∀ ω : Fin 2 → ℤˣ, ∃ V : ℕ → VectorMeasure (ℝ × ℝ) ℂ,
      (∀ r, IsFiniteMeasure (V r).variation) ∧
      ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ (Jhat : Fin 2 → (ℝ × ℝ) → ℂ), (∀ i, HasCompactSupport (Jhat i)) →
      let φ p := Jhat 0 (P.chart (-p)) * Jhat 1 (P.chart p)
      Continuous φ → HasCompactSupport φ →
      let B := ContinuousLinearMap.mul ℝ ℂ
      let W (L : Ici (1 : ℝ)) (N : ℕ) :=
        packet7C3WardZeroStopWeights G g L.val N (ω 0) (ω 1) (Jhat 0) (Jhat 1)
      let uv (L : Ici (1 : ℝ)) := limUnder atTop (fun N : ℕ => scalarPart (W L N).1.mixedLog)
      let z := g / (P.discriminant : ℂ)
      let C := (∏ i, packet7C3WardLabelCalibration G g (ω i)) * 2
      let plane := C * ∑' r, z^r * ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[B; V r]
      Tendsto uv atTop (𝓝 plane) := by
  intro s P
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVScalar_iteratedPlane_with_analyticRaw G
  exact ⟨γ, hγ, fun ω => by
    obtain ⟨V, hf, _, hV⟩ := H ω
    exact ⟨V, hf, hV⟩⟩

end TiltedIsing.Impl.Reference

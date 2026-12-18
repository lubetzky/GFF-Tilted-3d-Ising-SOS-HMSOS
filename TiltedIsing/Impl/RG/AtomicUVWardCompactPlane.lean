-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalarPlane
public import TiltedIsing.Impl.Reference.C3WardZeroStopLimit
public import Mathlib.Analysis.Analytic.Basic
import all TiltedIsing.Impl.Reference.C3WardUVScalarPlane
import all TiltedIsing.Impl.Reference.C3WardUVScalarVolume
import TiltedIsing.Impl.RG.AtomicUVSmoothedCompactVariation
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # The Ward scalar plane limit with a common width interval -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The signed volume-limit measures are fixed before the Fourier test.
The common variation budget controls every test of the same UV order. -/
theorem packet7C3WardUVScalar_iteratedPlane_on_interval_of_vacuum_with_orders
    {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ γ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (G : AdaptedInfraredCutoffData),
      let s := packet7InitialRadius G / 2
      let P := packet7C3Parameters G
      s ∈ Icc lo hi →
      ∀ {δ L₀ : ℝ},
        (∀ L ≥ L₀, ∀ᶠ N : ℤ in atTop, ∀ g ∈ ball (0 : ℂ) δ,
          scalarPart (gmt20NativeUVWeight P packet7C3UVProfile
            (packet7InitialRadius G) packet7Gaussian g L N) ≠ 0) →
      ∀ ω : Fin 2 → ℤˣ, ∃ V : ℕ → VectorMeasure (ℝ × ℝ) ℂ,
        (∀ r, IsFiniteMeasure (V r).variation) ∧
        (∀ r, (ENNReal.ofReal γ)^r * (V r).variation univ ≤ A) ∧
      ∀ (Jhat : Fin 2 → (ℝ × ℝ) → ℂ), (∀ i, HasCompactSupport (Jhat i)) →
      let φ p := Jhat 0 (P.chart (-p)) * Jhat 1 (P.chart p)
      Continuous φ → HasCompactSupport φ →
      ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ → ‖g‖ < δ / 2 →
        Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
          scalarPart (packet7C3WardZeroStopWeights G g L.val N (ω 0) (ω 1) (Jhat 0)
            (Jhat 1)).1.mixedLog) atTop
          (𝓝 (((∏ i, packet7C3WardLabelCalibration G g (ω i)) * 2) *
            ∑' r, (g / (P.discriminant : ℂ))^r *
              ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[ContinuousLinearMap.mul ℝ ℂ; V r])) := by
  obtain ⟨γ, hγ, A, hA, H⟩ := nativeUVC3TopSmoothed_totalVariation_on_interval (hi := hi) hlo
  refine ⟨γ, hγ, A, hA, ?_⟩
  intro G s P hWidth δ L₀ hVac ω
  obtain ⟨hs, k, hk, t, ht⟩ := packet7C3_selectedTopCarrier G
  let Side := Ici (1 : ℝ)
  let scale (L : Side) : Side := ⟨max 1 (s*L.val), le_max_left _ _⟩
  have hscale : Tendsto scale atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun x => ?_
    refine ⟨⟨max 1 (x.val/s), le_max_left _ _⟩, fun L hL => ?_⟩
    have hx : x.val/s ≤ L.val := (le_max_right _ _).trans hL
    exact ((div_le_iff₀ hs).mp hx).trans (by rw [mul_comm]; exact le_max_right _ _)
  let χ i := decide (ω i = 1)
  obtain ⟨U,V,hUV,hU,hV,_⟩ := H ⟨s, hWidth⟩ t χ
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
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hΔ : 0 < ‖(P.discriminant : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne')
  have hMassV (r : ℕ) : (ENNReal.ofReal γ)^r * (V r).variation univ ≤ A :=
    wardUVPlaneVariation_le_of_etvDist (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (fun L => U L r) (V r) (fun L => hU L r) (hV r)
  refine ⟨V, hVf, hMassV, ?_⟩
  intro Jhat hJhat φ hφ hc
  let b (r : ℕ) := ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[B; V r]
  intro g hz hg'
  let W (L : Side) (N : ℕ) :=
    packet7C3WardZeroStopWeights G g L.val N (ω 0) (ω 1) (Jhat 0) (Jhat 1)
  let z := g / (P.discriminant : ℂ)
  let C := (∏ i, packet7C3WardLabelCalibration G g (ω i)) * 2
  let F (L : Side) := packet7C3WardUVPeriodicTest s L.val φ
  let I (L : Side) (r : ℕ) := ∫ᵛ y, F L y ∂[B; U (scale L) r]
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
    obtain ⟨N₁,hN₁⟩ := exists_nat_ge (k+2)
    have hNat : Tendsto (fun N : ℕ => (N : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop N₁, hNat.eventually (hVac L.val hL₀)] with N hN hVacu
    have hN' := hN₁.trans (Int.ofNat_le.mpr hN)
    let M := n N
    have hM : 1 ≤ M := by dsimp [M,n]; omega
    have hIndex : (M : ℤ)+k+1 = N := by dsimp [M,n]; omega
    have hAct (x : ℂ) (hx : x ∈ closedBall 0 (3/2 : ℝ)) :
        scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G)
          packet7Gaussian (x*g) L.val ((M : ℤ)+k+1)) ≠ 0 := by
      rw [hIndex]
      apply hVacu
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)).trans_lt (by linarith [norm_nonneg g])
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

/-- A compact interval of Gaussian widths supplies one coupling budget for
the signed Ward scalar plane limit. The vacuum guard is used on the same
finite UV carrier, including its zero-transfer contribution. -/
theorem packet7C3WardUVScalar_iteratedPlane_on_interval_of_vacuum_with_analyticRaw
    {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData),
      let s := packet7InitialRadius G / 2
      let P := packet7C3Parameters G
      s ∈ Icc lo hi →
      ∀ {δ L₀ : ℝ},
        (∀ L ≥ L₀, ∀ᶠ N : ℤ in atTop, ∀ g ∈ ball (0 : ℂ) δ,
          scalarPart (gmt20NativeUVWeight P packet7C3UVProfile
            (packet7InitialRadius G) packet7Gaussian g L N) ≠ 0) →
      ∀ (ω : Fin 2 → ℤˣ) (Jhat : Fin 2 → (ℝ × ℝ) → ℂ), (∀ i, HasCompactSupport (Jhat i)) →
      let φ p := Jhat 0 (P.chart (-p)) * Jhat 1 (P.chart p)
      Continuous φ → HasCompactSupport φ →
      ∃ raw : ℂ → ℂ, AnalyticOnNhd ℂ raw (ball 0 (γ * ‖(P.discriminant : ℂ)‖ / 2)) ∧
      ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ → ‖g‖ < δ / 2 →
        Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
          scalarPart (packet7C3WardZeroStopWeights G g L.val N (ω 0) (ω 1) (Jhat 0)
            (Jhat 1)).1.mixedLog) atTop
          (𝓝 (((∏ i, packet7C3WardLabelCalibration G g (ω i)) * 2) * raw g)) := by
  obtain ⟨γ, hγ, A, hA, hOrders⟩ :=
    packet7C3WardUVScalar_iteratedPlane_on_interval_of_vacuum_with_orders (hi := hi) hlo
  refine ⟨γ, hγ, ?_⟩
  intro G s P hWidth δ L₀ hVac ω Jhat hJhat φ hφ hc
  obtain ⟨V, hVf, hMass, hPlane⟩ := hOrders G hWidth hVac ω
  have hΔ : 0 < ‖(P.discriminant : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne')
  exact ⟨_, wardUVPlaneSeries_analytic hγ hΔ hA V hVf hMass φ hφ hc,
    hPlane Jhat hJhat hφ hc⟩

/-- The compact-width Ward ultraviolet plane limit at each admissible coupling. -/
theorem packet7C3WardUVScalar_iteratedPlane_on_interval_of_vacuum
    {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData),
      let s := packet7InitialRadius G / 2
      let P := packet7C3Parameters G
      s ∈ Icc lo hi →
      ∀ {δ L₀ : ℝ},
        (∀ L ≥ L₀, ∀ᶠ N : ℤ in atTop, ∀ g ∈ ball (0 : ℂ) δ,
          scalarPart (gmt20NativeUVWeight P packet7C3UVProfile
            (packet7InitialRadius G) packet7Gaussian g L N) ≠ 0) →
      ∀ (ω : Fin 2 → ℤˣ) (g : ℂ),
        ‖g / (P.discriminant : ℂ)‖ < γ → ‖g‖ < δ / 2 →
      ∀ (Jhat : Fin 2 → (ℝ × ℝ) → ℂ), (∀ i, HasCompactSupport (Jhat i)) →
      let φ p := Jhat 0 (P.chart (-p)) * Jhat 1 (P.chart p)
      Continuous φ → HasCompactSupport φ →
      ∃ v : ℂ, Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
        scalarPart (packet7C3WardZeroStopWeights G g L.val N (ω 0) (ω 1) (Jhat 0)
          (Jhat 1)).1.mixedLog) atTop (𝓝 v) := by
  obtain ⟨γ, hγ, hLimit⟩ := packet7C3WardUVScalar_iteratedPlane_on_interval_of_vacuum_with_analyticRaw (hi := hi) hlo
  refine ⟨γ, hγ, ?_⟩
  intro G s P hWidth δ L₀ hVac ω g hz hg Jhat hJhat φ hφ hc
  obtain ⟨raw, _, hRaw⟩ := hLimit G hWidth hVac ω Jhat hJhat hφ hc
  exact ⟨_, hRaw g hz hg⟩

end TiltedIsing.Impl.Reference

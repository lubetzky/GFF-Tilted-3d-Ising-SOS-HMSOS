-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReserves
import TiltedIsing.Impl.RG.TorusFirstTreesCenteredAssembly

/-! # Fixed activity budget for the ordinary ultraviolet derivative -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers
open scoped ENNReal Topology

/-- The sum of the two centered rates has the source stretched-exponential
bound. This uses the lower bound on the minimum fat size. -/
theorem coefficientRgThinFatRate_le_of_pressure {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (c₀ : ℝ) (hc₀ : 0 < c₀) (hle : c₀ ≤ D.c₀)
    (P : ℝ) (hp : 0 < P) (Kthin Kfat : ℝ)
    (ht : 0 ≤ Kthin) (hf : 0 ≤ Kfat) {β : ℝ} (hβ : β ∈ D.betaRange) (hβ₁ : 1 ≤ β) :
    let c := min c₀ ((3 * P / 32) * c₀)
    0 < c ∧
      Kthin * Real.exp (-c₀ * Real.rpow β (2/5)) +
        Kfat * Real.exp (-(3 * P / 32) * D.fatSize β) ≤
      (Kthin + Kfat) * Real.exp (-c * Real.rpow β (2/5)) := by
  intro c
  let γ := 3 * P / 32
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hc : 0 < c := lt_min hc₀ (mul_pos hγ hc₀)
  refine ⟨hc, ?_⟩
  rw [add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ ht
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg (by linarith) _)
  · apply mul_le_mul_of_nonneg_left _ hf
    apply Real.exp_le_exp.mpr
    have hpow : Real.rpow β (2/5) ≤ Real.sqrt β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
    have hB := (mul_le_mul_of_nonneg_left hpow hc₀.le).trans
      ((mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg β)).trans (D.fatSize_lower β hβ))
    have hm := mul_le_mul_of_nonneg_left hB hγ.le
    have hpow_nonneg : 0 ≤ Real.rpow β (2/5) := Real.rpow_nonneg (zero_le_one.trans hβ₁) _
    have hmin := mul_le_mul_of_nonneg_right
      (show c ≤ γ * c₀ from min_le_right _ _) hpow_nonneg
    have hfinal : c * Real.rpow β (2/5) ≤ γ * D.fatSize β :=
      hmin.trans (by rw [mul_assoc]; exact hm)
    simpa only [neg_mul] using neg_le_neg hfinal

/-- Choose a positive amplified interaction budget and a common source
radius before temperature. The actual thin and fat rates fit the budget
at sufficiently large temperatures, while the planted source contribution
leaves the same fixed denominator reserve (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem coefficientRgMovingTorusOrdinaryReserve_of_pressure
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (P M L G K v η ρmax : ℝ) (hp : 0 < P)
    (hM : 0 < M) (hL : 0 ≤ L) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hv : 0 < v) (hρmax : 0 < ρmax) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρmax ∧ ρ ≤ 1 ∧
      let b := ENNReal.ofReal (v / (16 * (G + 1)))
      let E := (ENNReal.ofReal (Real.exp (2*η)) * ENNReal.ofReal K) *
        ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v))
      4 * (ENNReal.ofReal G * (b + 3*E) / ENNReal.ofReal v) ≤ ENNReal.ofReal (1/2) ∧
      ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ (family.slice β).betaRange,
        let δ := ENNReal.ofReal (M * Real.exp (-family.c₀ * Real.rpow β (2/5))) +
          ENNReal.ofReal (L * Real.exp (-(3 * P / 32) * (family.slice β).fatSize β))
        δ ≠ 0 ∧ δ ≤ b := by
  let c := min family.c₀ ((3 * P / 32) * family.c₀)
  let R := Real.exp (2*η) * K * 2 * Real.exp (2*v)
  let b := v / (16 * (G + 1))
  have hc : 0 < c := lt_min family.c₀_pos (mul_pos (by positivity) family.c₀_pos)
  have hb : 0 < b := by dsimp [b]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let ρ := min ρmax (min 1 (b / (3 * (R + 1))))
  have hρ : 0 < ρ := lt_min hρmax (lt_min zero_lt_one (by positivity))
  have hρb : ρ ≤ b / (3 * (R + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hsource : 3 * (R * ρ) ≤ b := by
    have h := (le_div_iff₀ (show 0 < 3 * (R + 1) by positivity)).mp hρb
    nlinarith [hρ.le]
  have hrate : Tendsto (fun β : ℝ => (M + L) * Real.exp (-c * Real.rpow β (2/5))) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    simpa [Function.comp_def] using ht.const_mul (M + L)
  have hGv : 4 * (G * (2*b) / v) ≤ 1/2 := by
    have heq : 4 * (G * (2*b) / v) = G / (2 * (G + 1)) := by
      dsimp [b]
      field_simp [ne_of_gt hv, ne_of_gt (show 0 < G + 1 by positivity)]
      ring
    rw [heq, div_le_iff₀ (by positivity : 0 < 2 * (G + 1))]
    linarith
  refine ⟨ρ, hρ, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
  · have hall : 4 * (G * (b + 3 * (R * ρ)) / v) ≤ 1/2 := by
      refine le_trans ?_ hGv
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hG) hv.le) (by norm_num)
    have hE : (ENNReal.ofReal (Real.exp (2*η)) * ENNReal.ofReal K) *
        ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v)) = ENNReal.ofReal (R * ρ) := by
      rw [show R * ρ = ((Real.exp (2*η) * K) * (2*ρ)) * Real.exp (2*v) by dsimp [R]; ring]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.exp (2*η) * K) * (2*ρ)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (2*η) * K),
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    have h := ENNReal.ofReal_le_ofReal hall
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hv,
      ENNReal.ofReal_mul hG, ENNReal.ofReal_add hb.le (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)] at h
    simpa only [hE, ENNReal.ofReal_ofNat] using h

  · filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.1 hrate).2 b hb] with β hβone hrateβ
    intro hβ δ
    let thin := M * Real.exp (-family.c₀ * Real.rpow β (2/5))
    let fat := L * Real.exp (-(3 * P / 32) * (family.slice β).fatSize β)
    have hthin : 0 ≤ thin := by dsimp [thin]; positivity
    have hfat : 0 ≤ fat := by dsimp [fat]; positivity
    have hδ : thin + fat ≤ b :=
      ((coefficientRgThinFatRate_le_of_pressure (family.slice β) family.c₀ family.c₀_pos
        (family.c₀_bound β hβ) P hp M L hM.le hL hβ hβone).2).trans hrateβ.le
    have hthinPos : 0 < thin := mul_pos hM (Real.exp_pos _)
    change ENNReal.ofReal thin + ENNReal.ofReal fat ≠ 0 ∧
      ENNReal.ofReal thin + ENNReal.ofReal fat ≤ ENNReal.ofReal b
    refine ⟨(lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hthinPos) le_self_add).ne', ?_⟩
    rw [← ENNReal.ofReal_add hthin hfat]
    exact ENNReal.ofReal_le_ofReal hδ

/-- Choose a positive amplified interaction budget and a common source
radius before temperature. The actual thin and fat rates fit the budget
at sufficiently large temperatures, while the planted source contribution
leaves the same fixed denominator reserve (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingOrdinaryReserve_of_rates
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (w : LiquidHoneycombWeights) (M L G K v η ρmax : ℝ)
    (hM : 0 < M) (hL : 0 ≤ L) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hv : 0 < v) (hρmax : 0 < ρmax) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρmax ∧ ρ ≤ 1 ∧
      let b := ENNReal.ofReal (v / (16 * (G + 1)))
      let E := (ENNReal.ofReal (Real.exp (2*η)) * ENNReal.ofReal K) *
        ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v))
      4 * (ENNReal.ofReal G * (b + 3*E) / ENNReal.ofReal v) ≤ ENNReal.ofReal (1/2) ∧
      ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ (family.slice β).betaRange,
        let δ := ENNReal.ofReal (M * Real.exp (-family.c₀ * Real.rpow β (2/5))) +
          ENNReal.ofReal (L * Real.exp (-(3 * freeDimerPressure w / 32) * (family.slice β).fatSize β))
        δ ≠ 0 ∧ δ ≤ b :=
  coefficientRgMovingTorusOrdinaryReserve_of_pressure family (freeDimerPressure w)
    M L G K v η ρmax (fatPatternPositivePressure w).2 hM hL hG hK hv hρmax

end TiltedIsing.Impl.RG

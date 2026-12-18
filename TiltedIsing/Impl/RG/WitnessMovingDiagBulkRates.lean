-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepRates
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import Mathlib.Tactic

/-! # Rooted input sums on the diagonal slices (port of `BulkFirstStepRates.lean`)

Diagonal versions of `firstThinRootedActivity_rate`, `firstFatRootedActivity_sqrt_rate` and
`firstTreeInputSupportActivity_rate` for a temperature-indexed family `F`: the slice at temperature
`β` is `F.slice β`, the rate constants are the family constants `F.c₀`, `F.C₀`, and the smallness
conditions come from `F.epsilon_tendsto_zero`. The proofs are those of the single-slice theorems with
the pointwise inputs `(F.slice β).C₀ ≤ F.C₀` and `F.c₀ ≤ (F.slice β).c₀` on `β ∈ (F.slice β).betaRange`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Filter
open scoped Topology ENNReal BigOperators
open Lozenge TiltedIsing.Impl.RG

noncomputable section

/-- The thin rate of a slice at the diagonal temperature is dominated by the family rate. -/
theorem rgFermionThinRate_slice_le {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) (β : ℝ) (hβ : β ∈ (F.slice β).betaRange) :
    rgFermionThinRate (F.slice β) β ≤ Real.exp (-F.c₀ * Real.rpow β (2 / 5) / 2) := by
  unfold rgFermionThinRate
  apply Real.exp_le_exp.mpr
  have hβ0 : 0 ≤ Real.rpow β (2 / 5) := Real.rpow_nonneg (((F.slice β).beta_positive β hβ).le) _
  have := F.c₀_bound β hβ
  nlinarith

/-- The family thin rate tends to zero. -/
theorem familyThinRate_tendsto_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun β : ℝ => Real.exp (-c * Real.rpow β (2 / 5) / 2)) atTop (nhds 0) := by
  have hrpow : Tendsto (fun β : ℝ => Real.rpow β (2 / 5)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hconst : -c / 2 < 0 := by linarith
  have hscale : Tendsto (fun β : ℝ => (-c / 2) * Real.rpow β (2 / 5)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (l := atTop) hconst).2 hrpow
  have hfunc : (fun β : ℝ => Real.exp (-c * Real.rpow β (2 / 5) / 2)) =
      fun β => Real.exp ((-c / 2) * Real.rpow β (2 / 5)) := by
    funext β
    congr 1
    ring
  rw [hfunc]
  exact Real.tendsto_exp_atBot.comp hscale

/-- Diagonal version of `firstThinRootedActivity_rate`. -/
theorem firstThinRootedActivity_rate_diag {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) (K v : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.slice β).betaRange, ∀ ξ : Ξ, ξ ∈ (F.slice β).parameterRange →
      ∀ root : HexVertex,
      Summable (firstRootedPatternWeight root (fun _ => True)
        ((K * rgFermionThinRate (F.slice β) β) ^ 2 * Real.exp (2 * v))) ∧
      firstThinRootedActivity (F.slice β) β K v root ≤
        C * Real.exp (-F.c₀ * Real.rpow β (2 / 5)) := by
  let Cf := max F.C₀ 1
  have hCf : 0 < Cf := lt_of_lt_of_le one_pos (le_max_right _ _)
  let q' := fun β : ℝ => (K * Real.exp (-F.c₀ * Real.rpow β (2 / 5) / 2)) ^ 2 * Real.exp (2 * v)
  have hq' : Tendsto q' atTop (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ => (K * x) ^ 2 * Real.exp (2 * v)) 0 := by fun_prop
    simpa [Function.comp_def, q'] using
      hc.tendsto.comp (familyThinRate_tendsto_zero F.c₀ F.c₀_pos)
  have hsmall : ∀ᶠ β : ℝ in atTop, q' β < 1 / (2 * (Cf + Real.exp 1 + 1)) :=
    (tendsto_order.1 hq').2 _ (by positivity)
  have heps : ∀ᶠ β : ℝ in atTop, (F.slice β).epsilon β < 1 :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ zero_lt_one
  let C := 2 * (Cf + Real.exp 1) * K ^ 2 * Real.exp (2 * v) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsmall, heps] with β hsmall heps
  intro hβ ξ hξ root
  let D := F.slice β
  let q := (K * rgFermionThinRate D β) ^ 2 * Real.exp (2 * v)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hrate := rgFermionThinRate_slice_le F β hβ
  have hrate0 : 0 ≤ rgFermionThinRate D β := (Real.exp_pos _).le
  have hqq : q ≤ q' β := by
    dsimp only [q, q']
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [mul_pow, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
    exact pow_le_pow_left₀ hrate0 hrate 2
  have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * (Cf + Real.exp 1 + 1))).mp (hqq.trans_lt hsmall)
  have hexp : Real.exp (D.epsilon β) ≤ Real.exp 1 := Real.exp_le_exp.mpr heps.le
  have hC₀ : D.C₀ ≤ Cf := (F.C₀_bound β hβ).trans (le_max_left _ _)
  have hD₀ := D.C₀_pos
  have hexp1 := Real.exp_pos 1
  have ht : D.C₀ * q ≤ 1 / 2 := by nlinarith
  have hf : Real.exp (D.epsilon β) * q ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hexp hq₀
    nlinarith
  obtain ⟨hs, hbound⟩ := firstRootedAllPatternActivity_le D β hβ ξ hξ root q hq₀
    (by linarith) (by linarith)
  refine ⟨hs, ?_⟩
  have hgeom {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1 / 2) : r / (1 - r) ≤ 2 * r := by
    rw [← firstThinSizeSeries_eq (by rw [Real.norm_eq_abs, abs_of_nonneg hr]; linarith)]
    exact firstThinSizeSeries_le_twice hr hh
  have heq : q = K ^ 2 * Real.exp (2 * v) * Real.exp (-D.c₀ * Real.rpow β (2 / 5)) := by
    have hex : (rgFermionThinRate D β) ^ 2 = Real.exp (-D.c₀ * Real.rpow β (2 / 5)) := by
      unfold rgFermionThinRate
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    dsimp only [q]
    rw [mul_pow, hex]
    ring
  have hβ0 : 0 ≤ Real.rpow β (2 / 5) := Real.rpow_nonneg (D.beta_positive β hβ).le _
  have hrateD : Real.exp (-D.c₀ * Real.rpow β (2 / 5)) ≤ Real.exp (-F.c₀ * Real.rpow β (2 / 5)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (F.c₀_bound β hβ)) hβ0)
  change firstRootedPatternActivity root (fun _ => True) q ≤ _
  calc
    _ ≤ (D.C₀ * q) / (1 - D.C₀ * q) +
        (Real.exp (D.epsilon β) * q) / (1 - Real.exp (D.epsilon β) * q) := hbound
    _ ≤ 2 * (D.C₀ * q) + 2 * (Real.exp (D.epsilon β) * q) :=
      add_le_add (hgeom (mul_nonneg D.C₀_pos.le hq₀) ht)
        (hgeom (mul_nonneg (Real.exp_pos _).le hq₀) hf)
    _ ≤ 2 * (Cf + Real.exp 1) * q := by nlinarith
    _ ≤ C * Real.exp (-F.c₀ * Real.rpow β (2 / 5)) := by
      rw [heq]
      dsimp only [C]
      have := Real.exp_pos (-F.c₀ * Real.rpow β (2 / 5))
      have hK := mul_nonneg (sq_nonneg K) (Real.exp_pos (2 * v)).le
      have hCfe : 0 ≤ 2 * (Cf + Real.exp 1) := by positivity
      calc 2 * (Cf + Real.exp 1) * (K ^ 2 * Real.exp (2 * v) * Real.exp (-D.c₀ * Real.rpow β (2 / 5)))
          ≤ 2 * (Cf + Real.exp 1) * (K ^ 2 * Real.exp (2 * v) *
              Real.exp (-F.c₀ * Real.rpow β (2 / 5))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrateD hK) hCfe
        _ ≤ _ := by nlinarith

/-- Diagonal version of `firstFatRootedActivity_sqrt_rate`. -/
theorem firstFatRootedActivity_sqrt_rate_diag {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) (P : ℝ) (hP : 0 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.slice β).betaRange, ∀ ξ : Ξ, ξ ∈ (F.slice β).parameterRange →
      ∀ root : HexVertex,
      Summable (firstRootedPatternWeight root ((F.slice β).planarFat β ξ)
        (Real.exp (-P / 2 + 2 * (P / 16)))) ∧
      firstFatRootedActivity (F.slice β) β ξ P (P / 16) root ≤
        C * Real.exp (-(P * F.c₀ / 4) * Real.sqrt β) := by
  have hc₀ : 0 < F.c₀ := F.c₀_pos
  let C := (1 - Real.exp (-(P / 4)))⁻¹
  have hden : 0 < 1 - Real.exp (-(P / 4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨C, inv_pos.mpr hden, ?_⟩
  have heps : ∀ᶠ β : ℝ in atTop, (F.slice β).epsilon β < P / 8 :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (by positivity)
  filter_upwards [heps] with β heps
  intro hβ ξ hξ root
  let D := F.slice β
  let N := ⌈D.c₀ * Real.sqrt β⌉₊
  let rate := P / 2 - 2 * (P / 16) - D.epsilon β
  have hrate : P / 4 ≤ rate := by dsimp [rate]; linarith
  have hratepos : 0 < rate := (by positivity : 0 < P / 4).trans_le hrate
  have heq : Real.exp (D.epsilon β) * Real.exp (-P / 2 + 2 * (P / 16)) = Real.exp (-rate) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [rate]
    ring
  have hsize (Q : RGPlanarPattern) (hQ : D.planarFat β ξ Q) : N ≤ rgPlanarPatternSize Q := by
    apply Nat.ceil_le.mpr
    exact (D.fatSize_lower β hβ).trans (D.planar_fat_size β hβ ξ hξ Q hQ)
  obtain ⟨hs, hbound⟩ := firstRootedPatternActivity_le_of_counts root (D.planarFat β ξ) N
    (Real.exp (D.epsilon β)) (Real.exp (-P / 2 + 2 * (P / 16)))
    (Real.exp_pos _).le (Real.exp_pos _).le
    (by rw [heq, Real.exp_lt_one_iff]; linarith) hsize
    (fun m => by simpa only [← Real.exp_nat_mul, mul_comm] using
      D.planar_fat_root_count β hβ ξ hξ root m)
  refine ⟨hs, ?_⟩
  change firstRootedPatternActivity root (D.planarFat β ξ) _ ≤ _
  calc
    _ ≤ firstFatSizeSeries rate N := by
      apply hbound.trans_eq
      rw [heq, ← Real.exp_nat_mul, firstFatSizeSeries_eq rate hratepos N]
      congr 2
      ring
    _ ≤ Real.exp (-(P / 4) * N) / (1 - Real.exp (-(P / 4))) :=
      firstFatSizeSeries_le_uniform (by positivity) hrate N
    _ ≤ C * Real.exp (-(P * F.c₀ / 4) * Real.sqrt β) := by
      rw [div_eq_mul_inv, mul_comm _ C]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hden).le
      apply Real.exp_le_exp.mpr
      have hN : D.c₀ * Real.sqrt β ≤ (N : ℝ) := Nat.le_ceil _
      have hcF : F.c₀ ≤ D.c₀ := F.c₀_bound β hβ
      have hsq : 0 ≤ Real.sqrt β := Real.sqrt_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hcF hsq]

/-- Diagonal version of `firstTreeInputSupportActivity_rate`. -/
theorem firstTreeInputSupportActivity_rate_diag {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) (K pressure : ℝ) (hP : 0 < pressure) :
    ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.slice β).betaRange, ∀ ξ : Ξ, ξ ∈ (F.slice β).parameterRange →
      ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeInputSupportActivity (F.slice β) β K ξ pressure S.val *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure / 16)) S.val) ≤
        ENNReal.ofReal (C * Real.exp (-c₁ * Real.rpow β (2 / 5))) := by
  have hc₀ : 0 < F.c₀ := F.c₀_pos
  obtain ⟨Ct, hCt, ht⟩ := firstThinRootedActivity_rate_diag F K (pressure / 16)
  obtain ⟨Cf, hCf, hf⟩ := firstFatRootedActivity_sqrt_rate_diag F pressure hP
  let c₁ := min F.c₀ (pressure * F.c₀ / 4)
  have hc₁ : 0 < c₁ := lt_min F.c₀_pos (by positivity)
  refine ⟨Ct + Cf, c₁, by positivity, hc₁, ?_⟩
  filter_upwards [ht, hf, eventually_ge_atTop (1 : ℝ)] with β ht hf hβ₁
  intro hβ ξ hξ root
  obtain ⟨hst, hbt⟩ := ht hβ ξ hξ root
  obtain ⟨hsf, hbf⟩ := hf hβ ξ hξ root
  have hpow : Real.rpow β (2 / 5) ≤ Real.sqrt β := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
  have hrt : Real.exp (-F.c₀ * Real.rpow β (2 / 5)) ≤
      Real.exp (-c₁ * Real.rpow β (2 / 5)) := by
    apply Real.exp_le_exp.mpr
    have hc := min_le_left F.c₀ (pressure * F.c₀ / 4)
    change c₁ ≤ F.c₀ at hc
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc)
      (Real.rpow_nonneg (by linarith : 0 ≤ β) (2 / 5 : ℝ))
  have hrf : Real.exp (-(pressure * F.c₀ / 4) * Real.sqrt β) ≤
      Real.exp (-c₁ * Real.rpow β (2 / 5)) := by
    apply Real.exp_le_exp.mpr
    have hc := min_le_right F.c₀ (pressure * F.c₀ / 4)
    change c₁ ≤ pressure * F.c₀ / 4 at hc
    calc
      -(pressure * F.c₀ / 4) * Real.sqrt β ≤ -(pressure * F.c₀ / 4) * Real.rpow β (2 / 5) :=
        mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr (by positivity))
      _ ≤ -c₁ * Real.rpow β (2 / 5) := mul_le_mul_of_nonneg_right (neg_le_neg hc)
        (Real.rpow_nonneg (by linarith : 0 ≤ β) (2 / 5 : ℝ))
  unfold firstTreeInputSupportActivity
  simp_rw [add_mul, ENNReal.tsum_add]
  rw [firstTreeThinSupportActivity_rooted_sum (F.slice β) β K (pressure / 16) (by positivity) root hst,
    firstTreeFatSupportActivity_rooted_sum (F.slice β) β ξ pressure (pressure / 16) (by positivity) root hsf,
    ← ENNReal.ofReal_add]
  · apply ENNReal.ofReal_le_ofReal
    have ht' := hbt.trans (mul_le_mul_of_nonneg_left hrt hCt.le)
    have hf' := hbf.trans (mul_le_mul_of_nonneg_left hrf hCf.le)
    nlinarith
  · exact tsum_nonneg (firstRootedPatternWeight_nonneg root _ _ (by positivity))
  · exact tsum_nonneg (firstRootedPatternWeight_nonneg root _ _ (Real.exp_pos _).le)

end

end TiltedIsing.Impl.RG.Weak51


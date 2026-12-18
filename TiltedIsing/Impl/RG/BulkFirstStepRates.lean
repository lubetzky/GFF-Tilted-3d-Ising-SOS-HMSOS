-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCriterion
import Mathlib.Tactic

/-! # Quantitative rooted input sums for the bulk first integration

The estimates of the proof of Theorem 5.13 [`thm:bulk-first-step`], before the connected-tree comparison.
Both conclusions include summability of the actual rooted pattern weights.
In particular, none of the real infinite sums below uses an unsummable
series' default value. Constants precede the temperature, parameter and root.
-/

@[expose] public section
open Classical Filter
open scoped Topology ENNReal BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The stretched-exponential budget used in the bulk theorem vanishes. -/
theorem firstBulkRate_tendsto_zero (C c₁ : ℝ) (hc₁ : 0 < c₁) :
    Tendsto (fun β : ℝ => C*Real.exp (-c₁*Real.rpow β (2/5))) atTop (nhds 0) := by
  have hr : Tendsto (fun β : ℝ => Real.rpow β (2/5)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have he : Tendsto (fun β : ℝ => Real.exp (-c₁*Real.rpow β (2/5))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc₁)).2 hr)
  simpa using he.const_mul C

/-- A nonnegative geometric ratio at most one half has sum at most twice
its first term. This is the numerical thin-node estimate in the proof of Theorem 5.13 [`thm:bulk-first-step`]. -/
theorem firstThinSizeSeries_le_twice {r : ℝ} (hr : 0 ≤ r) (hhalf : r ≤ 1/2) :
    firstThinSizeSeries r ≤ 2*r := by
  rw [firstThinSizeSeries_eq (by rw [Real.norm_eq_abs,abs_of_nonneg hr]; linarith)]
  apply (div_le_iff₀ (by linarith : 0 < 1-r)).mpr
  nlinarith

/-- A positive lower bound on the decay exponent gives an explicit fat
tail bound, including its dependence on the minimum number of pairs. -/
theorem firstFatSizeSeries_le_uniform {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (N : ℕ) :
    firstFatSizeSeries q N ≤ Real.exp (-p*N)/(1-Real.exp (-p)) := by
  rw [firstFatSizeSeries_eq q (hp.trans_le hpq)]
  apply div_le_div₀ (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  · exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _

/-- The exact thin rooted sum has a stretched-exponential rate, uniformly
over all roots and allowed auxiliary parameters (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem firstThinRootedActivity_rate {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K v : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
      Summable (firstRootedPatternWeight root (fun _ => True)
        ((K*rgFermionThinRate F β)^2*Real.exp (2*v))) ∧
      firstThinRootedActivity F β K v root ≤
        C*Real.exp (-F.c₀*Real.rpow β (2/5)) := by
  have hbase : 0 < F.C₀ := F.C₀_pos
  let q := fun β => (K*rgFermionThinRate F β)^2*Real.exp (2*v)
  have hq : Tendsto q atTop (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ => (K*x)^2*Real.exp (2*v)) 0 := by fun_prop
    simpa [Function.comp_def] using hc.tendsto.comp (rgFermionThinRate_tendsto_zero F)
  have hsmall : ∀ᶠ β : ℝ in atTop, q β < 1/(2*(F.C₀+Real.exp 1+1)) :=
    (tendsto_order.1 hq).2 _ (by positivity)
  have heps : ∀ᶠ β : ℝ in atTop, F.epsilon β < 1 :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ zero_lt_one
  let C := 2*(F.C₀+Real.exp 1)*K^2*Real.exp (2*v)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hsmall,heps] with β hsmall heps
  intro hβ ξ hξ root
  have hq₀ : 0 ≤ q β := by dsimp [q]; positivity
  have hmul := (lt_div_iff₀ (by positivity : 0 < 2*(F.C₀+Real.exp 1+1))).mp hsmall
  have hexp : Real.exp (F.epsilon β) ≤ Real.exp 1 := Real.exp_le_exp.mpr heps.le
  have ht : F.C₀*q β ≤ 1/2 := by
    have := F.C₀_pos
    have := Real.exp_pos 1
    nlinarith
  have hf : Real.exp (F.epsilon β)*q β ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_right hexp hq₀
    have := F.C₀_pos
    nlinarith
  obtain ⟨hs,hbound⟩ := firstRootedAllPatternActivity_le F β hβ ξ hξ root (q β) hq₀
    (by linarith) (by linarith)
  refine ⟨hs,?_⟩
  have hgeom {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1/2) : r/(1-r) ≤ 2*r := by
    rw [← firstThinSizeSeries_eq (by rw [Real.norm_eq_abs,abs_of_nonneg hr]; linarith)]
    exact firstThinSizeSeries_le_twice hr hh
  have heq : q β = K^2*Real.exp (2*v)*Real.exp (-F.c₀*Real.rpow β (2/5)) := by
    have hex : (rgFermionThinRate F β)^2 = Real.exp (-F.c₀*Real.rpow β (2/5)) := by
      unfold rgFermionThinRate
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    dsimp only [q]
    rw [mul_pow,hex]
    ring
  change firstRootedPatternActivity root (fun _ => True) (q β) ≤ _
  calc
    _ ≤ (F.C₀*q β)/(1-F.C₀*q β)+
        (Real.exp (F.epsilon β)*q β)/(1-Real.exp (F.epsilon β)*q β) := hbound
    _ ≤ 2*(F.C₀*q β)+2*(Real.exp (F.epsilon β)*q β) :=
      add_le_add (hgeom (mul_nonneg F.C₀_pos.le hq₀) ht)
        (hgeom (mul_nonneg (Real.exp_pos _).le hq₀) hf)
    _ ≤ 2*(F.C₀+Real.exp 1)*q β := by nlinarith
    _ ≤ C*Real.exp (-F.c₀*Real.rpow β (2/5)) := by
      rw [heq]
      dsimp only [C]
      nlinarith [Real.exp_pos (-F.c₀*Real.rpow β (2/5))]

/-- The actual fat rooted sum decays exponentially in the square-root
lower bound for its minimum size (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem firstFatRootedActivity_sqrt_rate {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (P : ℝ) (hP : 0 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
      Summable (firstRootedPatternWeight root (F.planarFat β ξ)
        (Real.exp (-P/2+2*(P/16)))) ∧
      firstFatRootedActivity F β ξ P (P/16) root ≤
        C*Real.exp (-(P*F.c₀/4)*Real.sqrt β) := by
  have hc₀ : 0 < F.c₀ := F.c₀_pos
  let C := (1-Real.exp (-(P/4)))⁻¹
  have hden : 0 < 1-Real.exp (-(P/4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨C,inv_pos.mpr hden,?_⟩
  have heps : ∀ᶠ β : ℝ in atTop, F.epsilon β < P/8 :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (by positivity)
  filter_upwards [heps] with β heps
  intro hβ ξ hξ root
  let N := ⌈F.c₀*Real.sqrt β⌉₊
  let rate := P/2-2*(P/16)-F.epsilon β
  have hrate : P/4 ≤ rate := by dsimp [rate]; linarith
  have hratepos : 0 < rate := (by positivity : 0 < P/4).trans_le hrate
  have heq : Real.exp (F.epsilon β)*Real.exp (-P/2+2*(P/16)) = Real.exp (-rate) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [rate]
    ring
  have hsize (Q : RGPlanarPattern) (hQ : F.planarFat β ξ Q) : N ≤ rgPlanarPatternSize Q := by
    apply Nat.ceil_le.mpr
    exact (F.fatSize_lower β hβ).trans (F.planar_fat_size β hβ ξ hξ Q hQ)
  obtain ⟨hs,hbound⟩ := firstRootedPatternActivity_le_of_counts root (F.planarFat β ξ) N
    (Real.exp (F.epsilon β)) (Real.exp (-P/2+2*(P/16)))
    (Real.exp_pos _).le (Real.exp_pos _).le
    (by rw [heq,Real.exp_lt_one_iff]; linarith) hsize
    (fun m => by simpa only [← Real.exp_nat_mul,mul_comm] using
      F.planar_fat_root_count β hβ ξ hξ root m)
  refine ⟨hs,?_⟩
  change firstRootedPatternActivity root (F.planarFat β ξ) _ ≤ _
  calc
    _ ≤ firstFatSizeSeries rate N := by
      apply hbound.trans_eq
      rw [heq,← Real.exp_nat_mul,firstFatSizeSeries_eq rate hratepos N]
      congr 2
      ring
    _ ≤ Real.exp (-(P/4)*N)/(1-Real.exp (-(P/4))) :=
      firstFatSizeSeries_le_uniform (by positivity) hrate N
    _ ≤ C*Real.exp (-(P*F.c₀/4)*Real.sqrt β) := by
      rw [div_eq_mul_inv,mul_comm _ C]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hden).le
      apply Real.exp_le_exp.mpr
      have hN : F.c₀*Real.sqrt β ≤ (N : ℝ) := Nat.le_ceil _
      nlinarith

/-- The fixed geometric reserve is compatible with an explicit common
stretched-exponential budget for both actual support activities. This
is the input estimate, before summing connected cumulants, in the proof of Theorem 5.13 [`thm:bulk-first-step`]. -/
theorem firstTreeInputSupportActivity_rate {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure) :
    ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop,
      ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeInputSupportActivity F β K ξ pressure S.val *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16)) S.val) ≤
        ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5))) := by
  have hc₀ : 0 < F.c₀ := F.c₀_pos
  obtain ⟨Ct,hCt,ht⟩ := firstThinRootedActivity_rate F K (pressure/16)
  obtain ⟨Cf,hCf,hf⟩ := firstFatRootedActivity_sqrt_rate F pressure hP
  let c₁ := min F.c₀ (pressure*F.c₀/4)
  have hc₁ : 0 < c₁ := lt_min F.c₀_pos (by positivity)
  refine ⟨Ct+Cf,c₁,by positivity,hc₁,?_⟩
  filter_upwards [ht,hf,eventually_ge_atTop (1 : ℝ)] with β ht hf hβ₁
  intro hβ ξ hξ root
  obtain ⟨hst,hbt⟩ := ht hβ ξ hξ root
  obtain ⟨hsf,hbf⟩ := hf hβ ξ hξ root
  have hpow : Real.rpow β (2/5) ≤ Real.sqrt β := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
  have hrt : Real.exp (-F.c₀*Real.rpow β (2/5)) ≤
      Real.exp (-c₁*Real.rpow β (2/5)) := by
    apply Real.exp_le_exp.mpr
    have hc := min_le_left F.c₀ (pressure*F.c₀/4)
    change c₁ ≤ F.c₀ at hc
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc)
      (Real.rpow_nonneg (by linarith : 0 ≤ β) (2/5 : ℝ))
  have hrf : Real.exp (-(pressure*F.c₀/4)*Real.sqrt β) ≤
      Real.exp (-c₁*Real.rpow β (2/5)) := by
    apply Real.exp_le_exp.mpr
    have hc := min_le_right F.c₀ (pressure*F.c₀/4)
    change c₁ ≤ pressure*F.c₀/4 at hc
    calc
      -(pressure*F.c₀/4)*Real.sqrt β ≤ -(pressure*F.c₀/4)*Real.rpow β (2/5) :=
        mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr (by positivity))
      _ ≤ -c₁*Real.rpow β (2/5) := mul_le_mul_of_nonneg_right (neg_le_neg hc)
        (Real.rpow_nonneg (by linarith : 0 ≤ β) (2/5 : ℝ))
  unfold firstTreeInputSupportActivity
  simp_rw [add_mul,ENNReal.tsum_add]
  rw [firstTreeThinSupportActivity_rooted_sum F β K (pressure/16) (by positivity) root hst,
    firstTreeFatSupportActivity_rooted_sum F β ξ pressure (pressure/16) (by positivity) root hsf,
    ← ENNReal.ofReal_add]
  · apply ENNReal.ofReal_le_ofReal
    have ht' := hbt.trans (mul_le_mul_of_nonneg_left hrt hCt.le)
    have hf' := hbf.trans (mul_le_mul_of_nonneg_left hrf hCf.le)
    nlinarith
  · exact tsum_nonneg (firstRootedPatternWeight_nonneg root _ _ (by positivity))
  · exact tsum_nonneg (firstRootedPatternWeight_nonneg root _ _ (Real.exp_pos _).le)

end TiltedIsing.Impl.RG

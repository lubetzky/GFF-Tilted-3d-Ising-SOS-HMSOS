-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstParameters
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Size-series estimates in the first parameter choice

Numerical infrastructure for Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]. Empty supports are
excluded in the thin series; the fat series starts at the minimum size.
-/

@[expose] public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- Rooted thin-node size majorant, with the rooted-count constant and
the fixed exponential size weight already absorbed in `r`. -/
noncomputable def firstThinSizeSeries (r : ℝ) : ℝ := ∑' s : ℕ, r^(s+1)

theorem firstThinSizeSeries_eq {r : ℝ} (hr : ‖r‖ < 1) :
    firstThinSizeSeries r = r/(1-r) := by
  have h := (hasSum_geometric_of_norm_lt_one hr).mul_left r
  simpa only [firstThinSizeSeries, pow_succ, mul_comm, div_eq_mul_inv] using h.tsum_eq

/-- The thin geometric sum tends to zero as its ratio tends to zero. -/
theorem firstThinSizeSeries_tendsto_zero {α : Type*} {l : Filter α} (r : α → ℝ)
    (hr : Tendsto r l (nhds 0)) : Tendsto (fun β => firstThinSizeSeries (r β)) l (nhds 0) := by
  have hratio : Tendsto (fun β => r β/(1-r β)) l (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ => x/(1-x)) 0 := by fun_prop (disch := norm_num)
    simpa only [Function.comp_def,sub_zero,zero_div] using hc.tendsto.comp hr
  have hsmall : ∀ᶠ β in l, ‖r β‖ < 1 := by
    have h := hr.norm.eventually (eventually_lt_nhds (by norm_num : ‖(0 : ℝ)‖ < 1))
    exact h
  apply hratio.congr'
  filter_upwards [hsmall] with β hβ
  exact (firstThinSizeSeries_eq hβ).symm

/-- Fat size tail, with the exponential decay rate `q` after paying the
rooted pattern count and the fixed factor `exp(v*s)`. -/
noncomputable def firstFatSizeSeries (q : ℝ) (N : ℕ) : ℝ :=
  ∑' s : ℕ, Real.exp (-q*((N+s : ℕ) : ℝ))

theorem firstFatSizeSeries_eq (q : ℝ) (hq : 0 < q) (N : ℕ) :
    firstFatSizeSeries q N = Real.exp (-q*N)/(1-Real.exp (-q)) := by
  have hr : ‖Real.exp (-q)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have h := (hasSum_geometric_of_norm_lt_one hr).mul_left (Real.exp (-q)^N)
  have heq (s : ℕ) : Real.exp (-q*((N+s : ℕ) : ℝ)) =
      Real.exp (-q)^N*Real.exp (-q)^s := by
    rw [← pow_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold firstFatSizeSeries
  simp_rw [heq]
  simpa only [div_eq_mul_inv, ← Real.exp_nat_mul, mul_comm] using h.tsum_eq

/-- A uniform positive decay rate makes the fat tail vanish when its
minimum size grows. No rate of growth is required. -/
theorem firstFatSizeSeries_tendsto_zero {α : Type*} {l : Filter α}
    (p : ℝ) (hp : 0 < p) (q : α → ℝ) (N : α → ℕ)
    (hq : ∀ᶠ β in l, p ≤ q β) (hN : Tendsto N l atTop) :
    Tendsto (fun β => firstFatSizeSeries (q β) (N β)) l (nhds 0) := by
  have hr₀ : 0 ≤ Real.exp (-p) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-p) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : Tendsto (fun β => Real.exp (-p*(N β : ℝ))) l (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).comp hN
    simpa only [Function.comp_def, ← Real.exp_nat_mul, mul_comm] using h
  have hbound : Tendsto (fun β => Real.exp (-p*(N β : ℝ))/(1-Real.exp (-p))) l (nhds 0) := by
    simpa using hpow.div_const (1-Real.exp (-p))
  apply squeeze_zero' (Eventually.of_forall fun β => tsum_nonneg fun s => (Real.exp_pos _).le) _ hbound
  filter_upwards [hq] with β hβ
  change firstFatSizeSeries (q β) (N β) ≤ _
  rw [firstFatSizeSeries_eq _ (hp.trans_le hβ)]
  apply div_le_div₀
  · exact (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    nlinarith [show (0 : ℝ) ≤ (N β : ℝ) from Nat.cast_nonneg _]
  · exact sub_pos.mpr hr₁
  · apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (by linarith)

end TiltedIsing.Impl.RG

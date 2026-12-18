-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Summing the finite-size forcing across dyadic scales -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem dyadicFiniteSize_summable (β a : ℝ) (hβ : 0 ≤ β) (ha : 0 < a) :
    Summable (fun n : ℕ => β^n * Real.exp (-a * (Real.sqrt 2)^n)) := by
  let b := Real.sqrt (2 : ℝ)
  have hb : 1 < b := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have ht : Tendsto (fun n : ℕ => β * Real.exp (-(a*(b-1)*b^n))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => a*(b-1)*b^n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop (by positivity)
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow).const_mul β
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with n hn
  have he : -a * b^(n+1) = -(a*(b-1)*b^n) + -a*b^n := by rw [pow_succ]; ring
  change ‖β^(n+1) * Real.exp (-a*b^(n+1))‖ ≤ 1/2 * ‖β^n * Real.exp (-a*b^n)‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    he, Real.exp_add, pow_succ]
  calc
    _ = (β * Real.exp (-(a*(b-1)*b^n))) * (β^n * Real.exp (-a*b^n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (by positivity)

/-- A fixed amplification at each scale preserves stretched exponential
decay in the stopping variable. The estimate is uniform in the upper
cutoff because each successive scale doubles that variable. -/
theorem referencePlanar_p115_finiteSizeMemory_of_recurrence
    (β c cstar : ℝ) (hβ : 0 ≤ β) (hc : 0 < c) (hcstar : 0 < cstar) :
    ∃ C > 0, ∀ (x A : ℝ), cstar ≤ x → 0 ≤ A → ∀ (N : ℕ) (D : ℕ → ℝ),
      D N ≤ 0 →
      (∀ k < N, D k ≤ β * D (k+1) + A * Real.exp (-c * √(2^k*x))) →
      D 0 ≤ A * C * Real.exp (-(c/2) * √x) := by
  let a := (c/2)*√cstar
  have ha : 0 < a := mul_pos (by positivity) (Real.sqrt_pos.2 hcstar)
  let b := Real.sqrt (2 : ℝ)
  let G (n : ℕ) := β^n * Real.exp (-a*b^n)
  have hG : Summable G := dyadicFiniteSize_summable β a hβ ha
  have hG₀ (n : ℕ) : 0 ≤ G n := mul_nonneg (pow_nonneg hβ _) (Real.exp_nonneg _)
  let C := 1 + ∑' n, G n
  have hC : 0 < C := by
    dsimp only [C]
    have hsum : 0 ≤ ∑' n, G n := tsum_nonneg hG₀
    linarith
  refine ⟨C, hC, ?_⟩
  intro x A hx hA N D hN hrec
  let F (k : ℕ) := A * Real.exp (-c * √((2 : ℝ)^k*x))
  have hp (k : ℕ) : √((2 : ℝ)^k) = b^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hpoint (k : ℕ) : β^k * F k ≤ A * Real.exp (-(c/2)*√x) * G k := by
    have hb : 1 ≤ b := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have hbk : 1 ≤ b^k := one_le_pow₀ hb
    have hA' : a ≤ c/2*√x :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (by positivity)
    have hsplit : -(c/2)*√x + -a*b^k ≥ -c*(b^k*√x) := by
      calc
        -c*(b^k*√x) = -(c/2)*(b^k*√x) - (c/2*√x)*b^k := by ring
        _ ≤ -(c/2)*√x + -a*b^k := by
          have h₁ := mul_le_mul_of_nonneg_right hbk (show 0 ≤ √x by positivity)
          have h₂ := mul_le_mul_of_nonneg_right hA' (show 0 ≤ b^k by positivity)
          linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ c/2 by positivity)]
    have hsqrt : √((2 : ℝ)^k*x) = b^k*√x := by
      rw [Real.sqrt_mul (by positivity), hp k]
    calc
      _ = (A * β^k) * Real.exp (-c*(b^k*√x)) := by
        unfold F
        rw [hsqrt]
        ring
      _ ≤ (A * β^k) * Real.exp (-(c/2)*√x + -a*b^k) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsplit) (mul_nonneg hA (pow_nonneg hβ _))
      _ = _ := by rw [Real.exp_add]; unfold G; ring
  have hs (k : ℕ) (hk : k ≤ N) :
      D 0 ≤ β^k * D k + ∑ i ∈ Finset.range k, β^i * F i := by
    induction k with
    | zero => simp
    | succ k ih =>
        refine (ih (by omega)).trans ?_
        rw [Finset.sum_range_succ, pow_succ]
        have H := mul_le_mul_of_nonneg_left (hrec k (by omega)) (pow_nonneg hβ k)
        change β^k*D k ≤ β^k*(β*D (k+1)+F k) at H
        rw [mul_add, ← mul_assoc] at H
        linarith
  calc
    _ ≤ ∑ i ∈ Finset.range N, β^i * F i := by
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ N) hN
      linarith [hs N le_rfl]
    _ ≤ ∑ i ∈ Finset.range N, A * Real.exp (-(c/2)*√x) * G i :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = (A * Real.exp (-(c/2)*√x)) * ∑ i ∈ Finset.range N, G i := by
      rw [Finset.mul_sum]
    _ ≤ (A * Real.exp (-(c/2)*√x)) * C := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (hG.sum_le_tsum _ fun n _ => hG₀ n).trans (le_add_of_nonneg_left zero_le_one)
    _ = _ := by ring

/-- A uniform geometric ultraviolet error and a finite-cutoff estimate
with fixed per-scale amplification give stretched exponential decay.
The cutoff is chosen proportionally to the square root of the side. -/
theorem referencePlanar_p115_finiteSizeLimit_of_cutoffBounds
    (β θ c : ℝ) (hβ : 1 ≤ β) (hθ : 0 < θ) (hθ₁ : θ < 1) (hc : 0 < c) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (x A B D : ℝ), 0 ≤ x → 0 ≤ A → 0 ≤ B →
        (∀ N : ℕ, D ≤ A*θ^N + B*β^N*Real.exp (-c*√x)) →
        D ≤ C*(A+B)*Real.exp (-d*√x) := by
  let ℓ := Real.log (β+1)
  have hℓ : 0 < ℓ := Real.log_pos (by linarith)
  let rate : ℝ := c / (2*ℓ)
  have hrate : 0 < rate := div_pos hc (by positivity)
  let d := min (c/2) (-Real.log θ * rate)
  have hd : 0 < d := lt_min (by positivity)
    (mul_pos (neg_pos.mpr (Real.log_neg hθ hθ₁)) hrate)
  refine ⟨θ⁻¹ + 1, d, by positivity, hd, ?_⟩
  intro x A B D hx hA hB H
  let N := ⌊rate * √x⌋₊
  have hN₁ : (N : ℝ) ≤ rate * √x := Nat.floor_le (by positivity)
  have hN₂ : rate * √x - 1 ≤ (N : ℝ) := by
    have hh := Nat.lt_floor_add_one (rate * √x)
    dsimp only [N]
    linarith
  have hβ' : 0 < β+1 := by linarith
  have hβexp : (β+1)^N = Real.exp (ℓ * (N : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul]
    simp only [ℓ, Real.exp_log hβ']
  have hcap : ℓ * (rate * √x) = (c/2)*√x := by
    dsimp only [rate]
    field_simp [hℓ.ne']
  have hβN : β^N * Real.exp (-c*√x) ≤ Real.exp (-d*√x) := by
    calc
      _ ≤ (β+1)^N * Real.exp (-c*√x) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
      _ = Real.exp (ℓ*(N : ℝ) + -c*√x) := by rw [hβexp, Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h₁ := mul_le_mul_of_nonneg_left hN₁ hℓ.le
        rw [hcap] at h₁
        have h₂ := mul_le_mul_of_nonneg_right (min_le_left (c/2) (-Real.log θ * rate)) (Real.sqrt_nonneg x)
        linarith
  have hθexp : θ^N = Real.exp (Real.log θ * (N : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hθ]
  have hθN : θ^N ≤ θ⁻¹ * Real.exp (-d * √x) := by
    have hθinv : θ⁻¹ = Real.exp (-Real.log θ) := by
      rw [Real.exp_neg, Real.exp_log hθ]
    rw [hθexp, hθinv, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonpos_left hN₂ (Real.log_neg hθ hθ₁).le
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right (c/2) (-Real.log θ * rate)) (Real.sqrt_nonneg x)
    calc
      _ ≤ Real.log θ * (rate * √x - 1) := h₁
      _ = -Real.log θ - (-Real.log θ * rate) * √x := by ring
      _ ≤ _ := by linarith
  calc
    D ≤ A*θ^N + B*(β^N*Real.exp (-c*√x)) := by simpa only [mul_assoc] using H N
    _ ≤ A*(θ⁻¹*Real.exp (-d*√x)) + B*Real.exp (-d*√x) :=
      add_le_add (mul_le_mul_of_nonneg_left hθN hA) (mul_le_mul_of_nonneg_left hβN hB)
    _ ≤ _ := by
      have hnonneg : 0 ≤ (A + B*θ⁻¹)*Real.exp (-d*√x) := by positivity
      nlinarith

end TiltedIsing.Impl.RG

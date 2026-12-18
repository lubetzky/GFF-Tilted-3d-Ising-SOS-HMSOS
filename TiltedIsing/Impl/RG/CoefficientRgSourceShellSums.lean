-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic

/-!
# The scale sums of the proof of `lem:source-shell-summability`

The elementary analytic steps of the proof of `lem:source-shell-summability`
(the proof of Lemma 5.33 [`lem:source-shell-summability`]) and of the spatial part of the proof of
`thm:bulk-source-functional` (the proof of Theorem 5.34 [`thm:bulk-source-functional`]), with `ρ = 2^{-θ}`:

* `exp_neg_le_two_div_sq`: `e^{-y} ≤ 2/y²` for `y > 0`.
* `dyadicSourceSum_le`: **eq. (5.37) [`eq:dyadic-source-sum`]** (the proof of Lemma 5.33 [`lem:source-shell-summability`]),
  `Σ_{k≥0} 2^{-θk} e^{-c√(2^{-k}R)} ≤ C(1+R)^{-θ}` for `R ≥ 0`, for every
  `0 < θ < 1` and `c > 0`, by the source's split at the first `k` with
  `2^{-k}R ≤ 1`.
* `sqrt_mul_le_sum_sqrt_mul` and `exp_neg_sum_sqrt_le`: **the path bound**
  (the proof of Lemma 5.33 [`lem:source-shell-summability`]), `Σ_i √(s_{k_i} t_i) ≥ √(s_j Σ_i t_i) ≥ √(s_j D)` when every
  `s_{k_i} ≥ s_j` and `Σ t_i ≥ D`, hence the reserved weights supply
  `e^{-c√(s_j D)}`.
* `twoSourceScaleSum_le`: **the two-source scale sum** (the proof of Lemma 5.33 [`lem:source-shell-summability`]),
  `Σ_{k=0}^{j} 2^{-θ(j-k)} 2^{-2θk} e^{-c√(s_k D)} ≤ C 2^{-θj} (1+s_0 D)^{-θ}
  e^{-(c/2)√(s_j D)}` with `s_k = s_0 2^{-k}` (half the exponential reserved at
  scale `j`, then eq. (5.37) [`eq:dyadic-source-sum`]).
* `prunedScaleSum_le`: **the branching-scale summation** of
  eq. (5.36) [`eq:pruned-source-bound`] (the proof of Lemma 5.33 [`lem:source-shell-summability`]): for branching numbers `s_v ≥ 2`,
  dropping the ordering constraints, `Σ_{k : V → ℕ} ∏_v 2^{-θ(s_v-1)k_v} ≤
  (1-2^{-θ})^{-|V|}`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

noncomputable section

/-! ## Elementary bounds -/

/-- `e^{-y} ≤ 2/y²` for `y > 0` (from `y²/2 ≤ e^y`). -/
theorem exp_neg_le_two_div_sq {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 2
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  linarith

/-- `(2^{-θ})^K = (2^K)^{-θ}`. -/
theorem two_rpow_neg_pow (θ : ℝ) (K : ℕ) :
    ((2 : ℝ) ^ (-θ)) ^ K = ((2 : ℝ) ^ K) ^ (-θ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_mul two_pos.le, mul_comm]

/-- `2 · 2^{-θ} = 2^{1-θ}`. -/
theorem two_mul_two_rpow_neg (θ : ℝ) : 2 * (2 : ℝ) ^ (-θ) = (2 : ℝ) ^ (1 - θ) := by
  rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]

/-- `(2^{1-θ})^K = (2^K)^{1-θ}`. -/
theorem two_rpow_one_sub_pow (θ : ℝ) (K : ℕ) :
    ((2 : ℝ) ^ (1 - θ)) ^ K = ((2 : ℝ) ^ K) ^ (1 - θ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_mul two_pos.le, mul_comm]

/-- The ratio `2^{-θ}` lies in `(0, 1)` for `θ > 0`. -/
theorem two_rpow_neg_pos (θ : ℝ) : 0 < (2 : ℝ) ^ (-θ) := Real.rpow_pos_of_pos two_pos _

theorem two_rpow_neg_lt_one {θ : ℝ} (hθ : 0 < θ) : (2 : ℝ) ^ (-θ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

/-- `R^{-θ} ≤ 2^θ (1+R)^{-θ}` for `R ≥ 1` and `θ ≥ 0`. -/
theorem rpow_neg_le_two_rpow_mul_one_add {θ R : ℝ} (hθ : 0 ≤ θ) (hR : 1 ≤ R) :
    R ^ (-θ) ≤ (2 : ℝ) ^ θ * (1 + R) ^ (-θ) := by
  have hR0 : 0 < R := by linarith
  have h1 : (2 * R) ^ (-θ) ≤ (1 + R) ^ (-θ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have h2 : (2 * R) ^ (-θ) = (2 : ℝ) ^ (-θ) * R ^ (-θ) := Real.mul_rpow two_pos.le hR0.le
  have h3 : (2 : ℝ) ^ θ * (2 : ℝ) ^ (-θ) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  calc R ^ (-θ) = (2 : ℝ) ^ θ * ((2 : ℝ) ^ (-θ) * R ^ (-θ)) := by rw [← mul_assoc, h3, one_mul]
    _ = (2 : ℝ) ^ θ * (2 * R) ^ (-θ) := by rw [h2]
    _ ≤ (2 : ℝ) ^ θ * (1 + R) ^ (-θ) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg two_pos.le _)

/-! ## Eq. (5.37) [`eq:dyadic-source-sum`] -/

/-- The terms of the dyadic source sum are nonnegative and at most `ρ^k`. -/
theorem dyadicSourceTerm_le {θ c R : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    0 ≤ ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ∧
      ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤ ((2 : ℝ) ^ (-θ)) ^ k := by
  have hρ := two_rpow_neg_pos θ
  refine ⟨by positivity, ?_⟩
  have h1 : Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (R / 2 ^ k)])
  calc ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k))
      ≤ ((2 : ℝ) ^ (-θ)) ^ k * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((2 : ℝ) ^ (-θ)) ^ k := mul_one _

theorem dyadicSourceSum_summable {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) (R : ℝ) :
    Summable fun k : ℕ => ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) :=
  Summable.of_nonneg_of_le (fun k => (dyadicSourceTerm_le hc k).1)
    (fun k => (dyadicSourceTerm_le hc k).2)
    (summable_geometric_of_lt_one (two_rpow_neg_pos θ).le (two_rpow_neg_lt_one hθ))

/-- The head of the dyadic sum for `R > 1`: the indices `k < K`, where
`2^{K-1} < R ≤ 2^K`, contribute at most `(2q/(c²(q-1))) R^{-θ}`, `q = 2^{1-θ}`. -/
theorem dyadicSourceSum_head_le {θ c R : ℝ} (hθ1 : θ < 1) (hc : 0 < c) (hR : 0 < R)
    (K : ℕ) (hK : (2 : ℝ) ^ K ≤ 2 * R) :
    ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤
      (2 * (2 : ℝ) ^ (1 - θ) / (c ^ 2 * ((2 : ℝ) ^ (1 - θ) - 1))) * R ^ (-θ) := by
  set q : ℝ := (2 : ℝ) ^ (1 - θ) with hq_def
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two (by linarith)
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤
      (2 / (c ^ 2 * R)) * q ^ k := by
    intro k
    have hRk : 0 < R / 2 ^ k := by positivity
    have hy : 0 < c * Real.sqrt (R / 2 ^ k) := mul_pos hc (Real.sqrt_pos.mpr hRk)
    have he := exp_neg_le_two_div_sq hy
    rw [mul_pow, Real.sq_sqrt hRk.le] at he
    have he' : Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤ 2 * 2 ^ k / (c ^ 2 * R) := by
      rw [neg_mul]
      refine he.trans_eq ?_
      field_simp
    calc ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k))
        ≤ ((2 : ℝ) ^ (-θ)) ^ k * (2 * 2 ^ k / (c ^ 2 * R)) :=
          mul_le_mul_of_nonneg_left he' (pow_nonneg (two_rpow_neg_pos θ).le k)
      _ = (2 / (c ^ 2 * R)) * (2 * (2 : ℝ) ^ (-θ)) ^ k := by rw [mul_pow]; ring
      _ = (2 / (c ^ 2 * R)) * q ^ k := by rw [two_mul_two_rpow_neg]
  have hgeom : ∑ k ∈ Finset.range K, q ^ k ≤ q ^ K / (q - 1) := by
    rw [geom_sum_eq hq1.ne', div_le_div_iff_of_pos_right (by linarith)]
    linarith
  have hqK : q ^ K ≤ (2 * R) ^ (1 - θ) := by
    rw [hq_def, two_rpow_one_sub_pow]
    exact Real.rpow_le_rpow (by positivity) hK (by linarith)
  have h2R : (2 * R) ^ (1 - θ) = q * R * R ^ (-θ) := by
    rw [Real.mul_rpow two_pos.le hR.le, sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one,
      ← sub_eq_add_neg]
    ring
  have hc2 : 0 < c ^ 2 * R := by positivity
  calc ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k))
      ≤ ∑ k ∈ Finset.range K, (2 / (c ^ 2 * R)) * q ^ k := Finset.sum_le_sum fun k _ => hterm k
    _ = (2 / (c ^ 2 * R)) * ∑ k ∈ Finset.range K, q ^ k := by rw [Finset.mul_sum]
    _ ≤ (2 / (c ^ 2 * R)) * (q ^ K / (q - 1)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (2 / (c ^ 2 * R)) * ((2 * R) ^ (1 - θ) / (q - 1)) := by
        gcongr
    _ = (2 * q / (c ^ 2 * (q - 1))) * R ^ (-θ) := by
        rw [h2R]
        field_simp

/-- **eq. (5.37) [`eq:dyadic-source-sum`]** (the proof of Lemma 5.33 [`lem:source-shell-summability`]): for `0 < θ < 1` and `c > 0`
there is `C` with `Σ_{k≥0} 2^{-θk} e^{-c√(2^{-k}R)} ≤ C(1+R)^{-θ}` for every
`R ≥ 0`. The proof is the source's: for `R ≤ 1` the geometric sum; for `R > 1`
the split at the first `K` with `2^{-K}R ≤ 1`, a geometric tail of order
`R^{-θ}` and a head bounded with `e^{-y} ≤ 2/y²`. -/
theorem dyadicSourceSum_le {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
      ∑' k : ℕ, ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤
        C * (1 + R) ^ (-θ) := by
  set ρ : ℝ := (2 : ℝ) ^ (-θ) with hρ_def
  have hρ0 : 0 < ρ := two_rpow_neg_pos θ
  have hρ1 : ρ < 1 := two_rpow_neg_lt_one hθ0
  set q : ℝ := (2 : ℝ) ^ (1 - θ) with hq_def
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two (by linarith)
  set C₁ : ℝ := (1 - ρ)⁻¹ + 2 * q / (c ^ 2 * (q - 1)) with hC₁
  have hC₁0 : 0 < C₁ := by
    have : 0 < (1 - ρ)⁻¹ := inv_pos.mpr (by linarith)
    have : 0 < 2 * q / (c ^ 2 * (q - 1)) := by
      apply div_pos (by linarith); exact mul_pos (by positivity) (by linarith)
    linarith
  refine ⟨max ((1 - ρ)⁻¹ / ρ) ((2 : ℝ) ^ θ * C₁),
    lt_max_of_lt_left (div_pos (inv_pos.mpr (by linarith)) hρ0), fun R hR => ?_⟩
  have hsum := dyadicSourceSum_summable hθ0 hc.le R
  have hgeo : HasSum (fun k : ℕ => ρ ^ k) (1 - ρ)⁻¹ := hasSum_geometric_of_lt_one hρ0.le hρ1
  have hpos : 0 ≤ (1 + R) ^ (-θ) := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt R 1 with hR1 | hR1
  · -- `R ≤ 1`: the geometric sum.
    have hle : ∑' k : ℕ, ρ ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤ (1 - ρ)⁻¹ :=
      hgeo.tsum_eq ▸ hsum.tsum_le_tsum (fun k => (dyadicSourceTerm_le hc.le k).2) hgeo.summable
    have hρle : ρ ≤ (1 + R) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    calc ∑' k : ℕ, ρ ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k))
        ≤ (1 - ρ)⁻¹ := hle
      _ = ((1 - ρ)⁻¹ / ρ) * ρ := by field_simp
      _ ≤ ((1 - ρ)⁻¹ / ρ) * (1 + R) ^ (-θ) :=
          mul_le_mul_of_nonneg_left hρle (div_pos (inv_pos.mpr (by linarith)) hρ0).le
      _ ≤ max ((1 - ρ)⁻¹ / ρ) ((2 : ℝ) ^ θ * C₁) * (1 + R) ^ (-θ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · -- `R > 1`: split at the first `K` with `R ≤ 2^K`.
    have hR0 : 0 < R := by linarith
    have hex : ∃ n : ℕ, R ≤ (2 : ℝ) ^ n :=
      (pow_unbounded_of_one_lt R one_lt_two).imp fun _ h => h.le
    set K := Nat.find hex with hK_def
    have hRK : R ≤ (2 : ℝ) ^ K := Nat.find_spec hex
    have hK0 : K ≠ 0 := by
      intro h
      rw [h, pow_zero] at hRK
      linarith
    have hKlt : (2 : ℝ) ^ (K - 1) < R := by
      have := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hK0) one_pos)
      exact lt_of_not_ge this
    have hK2 : (2 : ℝ) ^ K ≤ 2 * R := by
      have : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [this]
      linarith
    have hsplit := hsum.sum_add_tsum_nat_add K
    have hhead := dyadicSourceSum_head_le hθ1 hc hR0 K hK2
    have htail : ∑' i : ℕ, ρ ^ (i + K) * Real.exp (-c * Real.sqrt (R / 2 ^ (i + K))) ≤
        (1 - ρ)⁻¹ * R ^ (-θ) := by
      have hg : HasSum (fun i : ℕ => ρ ^ K * ρ ^ i) (ρ ^ K * (1 - ρ)⁻¹) := hgeo.mul_left _
      have hle := ((summable_nat_add_iff K).mpr hsum).tsum_le_tsum
        (fun i => (dyadicSourceTerm_le (θ := θ) (R := R) hc.le (i + K)).2.trans_eq
          (by rw [pow_add, mul_comm])) hg.summable
      rw [hg.tsum_eq] at hle
      have hρK : ρ ^ K ≤ R ^ (-θ) := by
        rw [hρ_def, two_rpow_neg_pow]
        exact Real.rpow_le_rpow_of_nonpos hR0 hRK (by linarith)
      calc _ ≤ ρ ^ K * (1 - ρ)⁻¹ := hle
        _ ≤ R ^ (-θ) * (1 - ρ)⁻¹ :=
            mul_le_mul_of_nonneg_right hρK (inv_pos.mpr (by linarith)).le
        _ = (1 - ρ)⁻¹ * R ^ (-θ) := mul_comm _ _
    have htot : ∑' k : ℕ, ρ ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤ C₁ * R ^ (-θ) := by
      rw [← hsplit, hC₁, add_mul]
      linarith
    calc ∑' k : ℕ, ρ ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k))
        ≤ C₁ * R ^ (-θ) := htot
      _ ≤ C₁ * ((2 : ℝ) ^ θ * (1 + R) ^ (-θ)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_two_rpow_mul_one_add hθ0.le hR1.le) hC₁0.le
      _ = ((2 : ℝ) ^ θ * C₁) * (1 + R) ^ (-θ) := by ring
      _ ≤ max ((1 - ρ)⁻¹ / ρ) ((2 : ℝ) ^ θ * C₁) * (1 + R) ^ (-θ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpos

/-- The `k = 0` term of eq:dyadic-source-sum: `e^{-c√R} ≤ C(1+R)^{-θ}`, the bound
used for the ultraviolet kernels ("The ultraviolet
scalar kernels have the scale-zero exponential directly from `eq:source-marked-norm`",
the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem exp_neg_sqrt_le_of_dyadic {θ c C : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c)
    (hC : ∀ R : ℝ, 0 ≤ R →
      ∑' k : ℕ, ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤
        C * (1 + R) ^ (-θ)) {R : ℝ} (hR : 0 ≤ R) :
    Real.exp (-c * Real.sqrt R) ≤ C * (1 + R) ^ (-θ) := by
  have h0 := (dyadicSourceSum_summable hθ hc R).le_tsum 0
    (fun k _ => (dyadicSourceTerm_le hc k).1)
  simp only [pow_zero, one_mul, div_one] at h0
  exact h0.trans (hC R hR)

/-! ## The path bound -/

/-- `√(a+b) ≤ √a + √b` for `a, b ≥ 0`. -/
theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt a + Real.sqrt b :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))

/-- `√(Σ aᵢ) ≤ Σ √aᵢ` for nonnegative `aᵢ`. -/
theorem sqrt_sum_le_sum_sqrt {ι : Type*} (P : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ P, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ P, a i) ≤ ∑ i ∈ P, Real.sqrt (a i) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert i P hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hP : ∀ k ∈ P, 0 ≤ a k := fun k hk => ha k (Finset.mem_insert_of_mem hk)
    calc Real.sqrt (a i + ∑ k ∈ P, a k)
        ≤ Real.sqrt (a i) + Real.sqrt (∑ k ∈ P, a k) :=
          sqrt_add_le_add_sqrt (ha i (Finset.mem_insert_self i P))
            (Finset.sum_nonneg hP)
      _ ≤ Real.sqrt (a i) + ∑ k ∈ P, Real.sqrt (a k) := by linarith [ih hP]

/-- **The path bound** (the proof of Lemma 5.33 [`lem:source-shell-summability`]): along a path whose segments have
lengths `tᵢ ≥ 0` and scales `s_{kᵢ} ≥ s_j ≥ 0`, with total length at least `D`,
`√(s_j D) ≤ √(s_j Σ tᵢ) ≤ Σ √(s_{kᵢ} tᵢ)`. -/
theorem sqrt_mul_le_sum_sqrt_mul {ι : Type*} (P : Finset ι) (s t : ι → ℝ) {sj D : ℝ}
    (hsj : 0 ≤ sj) (hs : ∀ i ∈ P, sj ≤ s i) (ht : ∀ i ∈ P, 0 ≤ t i)
    (hD : D ≤ ∑ i ∈ P, t i) :
    Real.sqrt (sj * D) ≤ ∑ i ∈ P, Real.sqrt (s i * t i) := by
  calc Real.sqrt (sj * D) ≤ Real.sqrt (∑ i ∈ P, sj * t i) := by
        rw [← Finset.mul_sum]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD hsj)
    _ ≤ ∑ i ∈ P, Real.sqrt (sj * t i) :=
        sqrt_sum_le_sum_sqrt P _ fun i hi => mul_nonneg hsj (ht i hi)
    _ ≤ ∑ i ∈ P, Real.sqrt (s i * t i) :=
        Finset.sum_le_sum fun i hi =>
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hs i hi) (ht i hi))

/-- **The reserved weights supply `e^{-c√(s_j D)}`** (the proof of Lemma 5.33 [`lem:source-shell-summability`]): the
product of the reserved stretched-exponential weights `e^{-c√(s_{kᵢ} tᵢ)}` along a
path joining two sources at distance `D` is at most `e^{-c√(s_j D)}`. -/
theorem prod_exp_neg_sqrt_le {ι : Type*} (P : Finset ι) (s t : ι → ℝ) {sj D c : ℝ}
    (hc : 0 ≤ c) (hsj : 0 ≤ sj) (hs : ∀ i ∈ P, sj ≤ s i) (ht : ∀ i ∈ P, 0 ≤ t i)
    (hD : D ≤ ∑ i ∈ P, t i) :
    ∏ i ∈ P, Real.exp (-c * Real.sqrt (s i * t i)) ≤ Real.exp (-c * Real.sqrt (sj * D)) := by
  rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
  have := sqrt_mul_le_sum_sqrt_mul P s t hsj hs ht hD
  nlinarith

/-! ## The two-source scale sum -/

/-- `√(R/2^j) ≤ √(R/2^k)` for `k ≤ j` and `R ≥ 0`. -/
theorem sqrt_div_two_pow_antitone {R : ℝ} (hR : 0 ≤ R) {k j : ℕ} (hkj : k ≤ j) :
    Real.sqrt (R / 2 ^ j) ≤ Real.sqrt (R / 2 ^ k) :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hR (by positivity)
    (pow_le_pow_right₀ one_le_two hkj))

/-- **The two-source scale sum** (the proof of Lemma 5.33 [`lem:source-shell-summability`]): for `0 < θ < 1` and
`c > 0` there is `C` with
`Σ_{k=0}^{j} 2^{-θ(j-k)} 2^{-2θk} e^{-c√(R/2^k)} ≤
  C 2^{-θj} (1+R)^{-θ} e^{-(c/2)√(R/2^j)}`
for every `R ≥ 0` and `j`. With `R = s_0 D` and `s_k = s_0 2^{-k}` this turns the
displayed two-source sum of the proof into eq. (5.35) [`eq:two-source-shell-pointwise`]
("Reserve half the exponential at scale `j` and apply eq. (5.37) [`eq:dyadic-source-sum`]"). -/
theorem twoSourceScaleSum_le {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R → ∀ j : ℕ,
      ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-θ)) ^ (j - k) * ((2 : ℝ) ^ (-θ)) ^ (2 * k) *
          Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤
        C * ((2 : ℝ) ^ (-θ)) ^ j * (1 + R) ^ (-θ) *
          Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ j)) := by
  obtain ⟨C, hC, hdy⟩ := dyadicSourceSum_le hθ0 hθ1 (half_pos hc)
  refine ⟨C, hC, fun R hR j => ?_⟩
  set ρ : ℝ := (2 : ℝ) ^ (-θ)
  have hρ0 : 0 < ρ := two_rpow_neg_pos θ
  set E : ℝ := Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ j))
  have hterm : ∀ k ∈ Finset.range (j + 1),
      ρ ^ (j - k) * ρ ^ (2 * k) * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤
        ρ ^ j * E * (ρ ^ k * Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ k))) := by
    intro k hk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : ρ ^ (j - k) * ρ ^ (2 * k) = ρ ^ j * ρ ^ k := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hexp : Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤
        E * Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ k)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := sqrt_div_two_pow_antitone hR hkj
      nlinarith
    rw [hpow]
    calc ρ ^ j * ρ ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k))
        ≤ ρ ^ j * ρ ^ k * (E * Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ k))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ρ ^ j * E * (ρ ^ k * Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ k))) := by ring
  have hpart : ∑ k ∈ Finset.range (j + 1), ρ ^ k * Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ k)) ≤
      C * (1 + R) ^ (-θ) :=
    ((dyadicSourceSum_summable hθ0 (half_pos hc).le R).sum_le_tsum _
      (fun k _ => (dyadicSourceTerm_le (half_pos hc).le k).1)).trans (hdy R hR)
  calc ∑ k ∈ Finset.range (j + 1), ρ ^ (j - k) * ρ ^ (2 * k) *
        Real.exp (-c * Real.sqrt (R / 2 ^ k))
      ≤ ∑ k ∈ Finset.range (j + 1),
          ρ ^ j * E * (ρ ^ k * Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ k))) :=
        Finset.sum_le_sum hterm
    _ = ρ ^ j * E * ∑ k ∈ Finset.range (j + 1),
          ρ ^ k * Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ k)) := by rw [Finset.mul_sum]
    _ ≤ ρ ^ j * E * (C * (1 + R) ^ (-θ)) :=
        mul_le_mul_of_nonneg_left hpart (by positivity)
    _ = C * ρ ^ j * (1 + R) ^ (-θ) * E := by ring

/-! ## The branching-scale summation -/

/-- One branching vertex with `s ≥ 2` surviving children: `Σ_{k≥0} 2^{-θ(s-1)k} ≤
(1-2^{-θ})^{-1}`. -/
theorem branchingScaleSum_le {θ : ℝ} (hθ : 0 < θ) {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun k : ℕ => (((2 : ℝ) ^ (-θ)) ^ (s - 1)) ^ k) ∧
      ∑' k : ℕ, (((2 : ℝ) ^ (-θ)) ^ (s - 1)) ^ k ≤ (1 - (2 : ℝ) ^ (-θ))⁻¹ := by
  set ρ : ℝ := (2 : ℝ) ^ (-θ)
  have hρ0 : 0 < ρ := two_rpow_neg_pos θ
  have hρ1 : ρ < 1 := two_rpow_neg_lt_one hθ
  have hle : ρ ^ (s - 1) ≤ ρ := by
    calc ρ ^ (s - 1) ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
      _ = ρ := pow_one ρ
  have hlt : ρ ^ (s - 1) < 1 := hle.trans_lt hρ1
  have h0 : 0 ≤ ρ ^ (s - 1) := pow_nonneg hρ0.le _
  refine ⟨summable_geometric_of_lt_one h0 hlt, ?_⟩
  rw [tsum_geometric_of_lt_one h0 hlt]
  exact inv_anti₀ (by linarith) (by linarith)

/-- **The branching-scale summation of eq. (5.36) [`eq:pruned-source-bound`]** (the proof of Lemma 5.33 [`lem:source-shell-summability`]): for a finite set `V` of branching vertices with surviving-children
numbers `s_v ≥ 2`, dropping the ordering constraints on the scales and summing
each from zero to infinity,
`Σ_{k : V → ℕ} ∏_v 2^{-θ(s_v-1)k_v} = ∏_v Σ_{k≥0} 2^{-θ(s_v-1)k} ≤ (1-2^{-θ})^{-|V|}`.
The finite partial sums over scale assignments bounded by `N` are bounded by the
same constant, which is the form used for a finite tree sum. -/
theorem prunedScaleSum_le {θ : ℝ} (hθ : 0 < θ) {V : Type*} [Fintype V] [DecidableEq V]
    (s : V → ℕ) (hs : ∀ v, 2 ≤ s v) (N : ℕ) :
    ∑ k ∈ Fintype.piFinset (fun _ : V => Finset.range N),
        ∏ v, (((2 : ℝ) ^ (-θ)) ^ (s v - 1)) ^ k v ≤
      ((1 - (2 : ℝ) ^ (-θ))⁻¹) ^ Fintype.card V := by
  rw [Finset.prod_univ_sum (fun _ : V => Finset.range N)
    (fun v k => (((2 : ℝ) ^ (-θ)) ^ (s v - 1)) ^ k) |>.symm]
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun k _ =>
    pow_nonneg (pow_nonneg (two_rpow_neg_pos θ).le _) _) fun v _ => ?_
  obtain ⟨hsum, hle⟩ := branchingScaleSum_le hθ (hs v)
  exact (hsum.sum_le_tsum _ fun k _ =>
    pow_nonneg (pow_nonneg (two_rpow_neg_pos θ).le _) _).trans hle

end

end TiltedIsing.Impl.RG

/-!
## `dyadicSourceSum_le` (PROVEN)

```lean
theorem dyadicSourceSum_le {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
      ∑' k : ℕ, ((2 : ℝ) ^ (-θ)) ^ k * Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤
        C * (1 + R) ^ (-θ)
```

* Source: eq. (5.37) [`eq:dyadic-source-sum`], the proof of Lemma 5.33 [`lem:source-shell-summability`] (`ϑ = 3/4` there; here every
  `θ ∈ (0,1)`). `C` depends only on `θ, c`. The series is summable
  (`dyadicSourceSum_summable`).
* Proof: the source's split. `R ≤ 1`: geometric sum. `R > 1`: `K` minimal with
  `R ≤ 2^K`; tail `≤ 2^{-θK}/(1−2^{-θ}) ≤ R^{-θ}/(1−2^{-θ})`; head with
  `e^{-y} ≤ 2/y²` and `Σ_{k<K} 2^{(1−θ)k} ≤ 2^{(1−θ)K}/(2^{1−θ}−1)`, `2^K < 2R`.
  The source bounds the head by `Σ_l 2^{θl} e^{-c'2^{l/2}}`; the bound used here
  is the same estimate with `e^{-y} ≤ 2/y²` in place of the stretched exponential.

## `sqrt_mul_le_sum_sqrt_mul`, `prod_exp_neg_sqrt_le` (PROVEN)

```lean
theorem prod_exp_neg_sqrt_le {ι : Type*} (P : Finset ι) (s t : ι → ℝ) {sj D c : ℝ}
    (hc : 0 ≤ c) (hsj : 0 ≤ sj) (hs : ∀ i ∈ P, sj ≤ s i) (ht : ∀ i ∈ P, 0 ≤ t i)
    (hD : D ≤ ∑ i ∈ P, t i) :
    ∏ i ∈ P, Real.exp (-c * Real.sqrt (s i * t i)) ≤ Real.exp (-c * Real.sqrt (sj * D))
```

* Source: the path bound, the proof of Lemma 5.33 [`lem:source-shell-summability`] ("Retain a fraction of the connecting weight along a path between two sources at distance `D`. Its segment lengths `t_i` and scales
  `k_i ≤ j` satisfy `Σ_i √(s_{k_i} t_i) ≥ √(s_j D)`, giving `eq:source-shell-pointwise`").

## `twoSourceScaleSum_le` (PROVEN)

```lean
theorem twoSourceScaleSum_le {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R → ∀ j : ℕ,
      ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-θ)) ^ (j - k) * ((2 : ℝ) ^ (-θ)) ^ (2 * k) *
          Real.exp (-c * Real.sqrt (R / 2 ^ k)) ≤
        C * ((2 : ℝ) ^ (-θ)) ^ j * (1 + R) ^ (-θ) *
          Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ j))
```

* Source: the proof of Lemma 5.33 [`lem:source-shell-summability`]. With `R = s₀D` and `s_k = s₀2^{-k}` the left side is
  the displayed two-source sum `C Σ_{k=0}^j 2^{-ϑ(j−k)} 2^{-2ϑk} e^{-c√(s_k D)}` and
  the right side is eq. (5.35) [`eq:two-source-shell-pointwise`] with `c/2` ("Reserve half the
  exponential at scale `j` and apply eq. (5.37) [`eq:dyadic-source-sum`]").

## `prunedScaleSum_le` (PROVEN)

```lean
theorem prunedScaleSum_le {θ : ℝ} (hθ : 0 < θ) {V : Type*} [Fintype V] [DecidableEq V]
    (s : V → ℕ) (hs : ∀ v, 2 ≤ s v) (N : ℕ) :
    ∑ k ∈ Fintype.piFinset (fun _ : V => Finset.range N),
        ∏ v, (((2 : ℝ) ^ (-θ)) ^ (s v - 1)) ^ k v ≤
      ((1 - (2 : ℝ) ^ (-θ))⁻¹) ^ Fintype.card V
```

* Source: the proof of Lemma 5.33 [`lem:source-shell-summability`] ("Each branching-scale sum is then geometric"). Each geometric sum is at most
  `(1−2^{-ϑ})^{-1}`. `V` is the set of branching vertices of one pruned tree
  shape, `s_v` its surviving-children numbers; the root factor `2^{-ϑj}` is
  outside the sum. NOT included: the count `C^m` of plane tree shapes with `m`
  leaves and no one-child vertices, and the bound `|V| ≤ m − 1`.
-/

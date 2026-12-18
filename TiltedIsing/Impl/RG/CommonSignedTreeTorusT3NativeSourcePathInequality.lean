-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # The finite-size path inequality and `eq:winding-pays-relevance`

Two elementary inequalities of the finite-size comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).

* Path inequality (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]): for path pieces of lengths `tᵢ ≥ 0` at
  scales `kᵢ ≤ j`,
  `∑ᵢ √(s_{kᵢ} tᵢ) ≥ √(s_j ∑ᵢ tᵢ) ≥ c √(N s_j)` when `∑ᵢ tᵢ ≥ c² N`
  (`sqrt_mul_sum_le_sum_sqrt`, `infraredScale_path_inequality`,
  `infraredScale_path_inequality_length`).
* `eq:winding-pays-relevance` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]): for `N s_j ≥ lo > 0` and
  `0 ≤ c' < c`,
  `∑_{k=0}^{j} 2^{b(j−k)} e^{−c√(N s_k)} ≤ C_b e^{−c'√(N s_j)}`, with `C_b`
  depending only on `b, c, c', lo` (`winding_pays_relevance`, abstract in the
  sequence `x_k ≥ 2^{j−k} x_j`; `infraredScale_winding_pays_relevance` with
  `x_k = N s_k`). Explicitly `C_b = 2 (2b+2)! / ((c − c')√lo)^{2b+2}`. The same
  inequality, indexed by `l = j − k` with an implicit constant, is
  `eq_winding_pays_relevance` (`Elementary.lean`); here it is in the indexing of
  the marked-propagation consumer, with the dyadic scales.
-/

public section

namespace TiltedIsing.Impl.RG

open Finset

/-- **Path inequality**, abstract scales: if `s_j ≤ s_{kᵢ}` and `tᵢ ≥ 0`, then
`√(s_j ∑ tᵢ) ≤ ∑ √(s_{kᵢ} tᵢ)`. -/
theorem sqrt_mul_sum_le_sum_sqrt {ι : Type*} (I : Finset ι) (k : ι → ℕ) (s : ℕ → ℝ)
    (t : ι → ℝ) (j : ℕ) (hs0 : 0 ≤ s j) (hs : ∀ i ∈ I, s j ≤ s (k i))
    (ht : ∀ i ∈ I, 0 ≤ t i) :
    Real.sqrt (s j * ∑ i ∈ I, t i) ≤ ∑ i ∈ I, Real.sqrt (s (k i) * t i) := by
  have hsum : 0 ≤ ∑ i ∈ I, Real.sqrt (s j * t i) := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  calc Real.sqrt (s j * ∑ i ∈ I, t i)
      ≤ ∑ i ∈ I, Real.sqrt (s j * t i) := by
        rw [Real.sqrt_le_left hsum]
        calc s j * ∑ i ∈ I, t i = ∑ i ∈ I, Real.sqrt (s j * t i) ^ 2 := by
              rw [mul_sum]
              exact sum_congr rfl fun i hi =>
                (Real.sq_sqrt (mul_nonneg hs0 (ht i hi))).symm
          _ ≤ (∑ i ∈ I, Real.sqrt (s j * t i)) ^ 2 :=
              sum_sq_le_sq_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _
    _ ≤ ∑ i ∈ I, Real.sqrt (s (k i) * t i) :=
        sum_le_sum fun i hi =>
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hs i hi) (ht i hi))

/-- `s_k = 2^{j−k} s_j` for `k ≤ j`. -/
theorem infraredScale_eq_pow_mul (D : InfraredShellData) {k j : ℕ} (hkj : k ≤ j) :
    infraredScale D k = (2 : ℝ) ^ (j - k) * infraredScale D j := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkj
  rw [Nat.add_sub_cancel_left, infraredScale, infraredScale, pow_add]
  field_simp

theorem infraredScale_nonneg (D : InfraredShellData) (j : ℕ) : 0 ≤ infraredScale D j :=
  div_nonneg D.dStar.property.le (by positivity)

/-- **Path inequality (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])**, first half, on the dyadic scales:
`√(s_j ∑ tᵢ) ≤ ∑ √(s_{kᵢ} tᵢ)` for `kᵢ ≤ j`, `tᵢ ≥ 0`. -/
theorem infraredScale_path_inequality (D : InfraredShellData) {ι : Type*} (I : Finset ι)
    (k : ι → ℕ) (t : ι → ℝ) (j : ℕ) (hk : ∀ i ∈ I, k i ≤ j) (ht : ∀ i ∈ I, 0 ≤ t i) :
    Real.sqrt (infraredScale D j * ∑ i ∈ I, t i) ≤
      ∑ i ∈ I, Real.sqrt (infraredScale D (k i) * t i) := by
  refine sqrt_mul_sum_le_sum_sqrt I k (infraredScale D) t j (infraredScale_nonneg D j)
    (fun i hi => ?_) ht
  rw [infraredScale_eq_pow_mul D (hk i hi)]
  exact le_mul_of_one_le_left (infraredScale_nonneg D j) (one_le_pow₀ (by norm_num))

/-- **Path inequality (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])**, both halves: a path of total length
`∑ tᵢ ≥ c² N` through scales `kᵢ ≤ j` pays `c √(N s_j) ≤ ∑ √(s_{kᵢ} tᵢ)`. -/
theorem infraredScale_path_inequality_length (D : InfraredShellData) {ι : Type*}
    (I : Finset ι) (k : ι → ℕ) (t : ι → ℝ) (j : ℕ) (hk : ∀ i ∈ I, k i ≤ j)
    (ht : ∀ i ∈ I, 0 ≤ t i) {c N : ℝ} (hc : 0 ≤ c) (hlen : c ^ 2 * N ≤ ∑ i ∈ I, t i) :
    c * Real.sqrt (N * infraredScale D j) ≤
      ∑ i ∈ I, Real.sqrt (infraredScale D (k i) * t i) := by
  refine le_trans ?_ (infraredScale_path_inequality D I k t j hk ht)
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  apply Real.sqrt_le_sqrt
  have := mul_le_mul_of_nonneg_left hlen (infraredScale_nonneg D j)
  nlinarith [this]

/-- One term of `eq:winding-pays-relevance`: with `δ = (c − c')√lo`, a scale
`l` above `j` contributes at most `(2b+2)!/δ^{2b+2} · 2^{−l} e^{−c'√x_j}`. -/
private theorem winding_term_le (b l : ℕ) {c c' lo xj xk : ℝ} (hc' : 0 ≤ c') (hcc : c' < c)
    (hlo : 0 < lo) (hxj : lo ≤ xj) (hxk : (2 : ℝ) ^ l * xj ≤ xk) :
    (2 : ℝ) ^ (b * l) * Real.exp (-(c * Real.sqrt xk)) ≤
      ((2 * b + 2).factorial / ((c - c') * Real.sqrt lo) ^ (2 * b + 2)) *
        (1 / 2) ^ l * Real.exp (-(c' * Real.sqrt xj)) := by
  set m := 2 * b + 2
  set δ := (c - c') * Real.sqrt lo
  set r := Real.sqrt ((2 : ℝ) ^ l)
  set σ := Real.sqrt xj
  have hδ : 0 < δ := mul_pos (by linarith) (Real.sqrt_pos.mpr hlo)
  have hr1 : 1 ≤ r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  have hσ : Real.sqrt lo ≤ σ := Real.sqrt_le_sqrt hxj
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hxj0 : 0 ≤ xj := hlo.le.trans hxj
  -- √x_k ≥ r σ
  have hk : r * σ ≤ Real.sqrt xk := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hxk
  -- c √x_k ≥ c' σ + δ r
  have hexp : c' * σ + δ * r ≤ c * Real.sqrt xk := by
    have h1 : δ * r ≤ (c - c') * r * σ := by
      have : (c - c') * r * Real.sqrt lo ≤ (c - c') * r * σ :=
        mul_le_mul_of_nonneg_left hσ (mul_nonneg (by linarith) (by linarith))
      simpa [δ, mul_comm, mul_left_comm, mul_assoc] using this
    have h2 : c' * σ ≤ c' * r * σ := by
      have := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hc' hσ0)
      nlinarith [this]
    have h3 : c * (r * σ) ≤ c * Real.sqrt xk :=
      mul_le_mul_of_nonneg_left hk (by linarith)
    nlinarith [h1, h2, h3]
  -- exp(δ r) ≥ δ^m 2^{l(b+1)} / m!
  have hrm : r ^ m = (2 : ℝ) ^ (l * (b + 1)) := by
    rw [show m = 2 * (b + 1) by omega, pow_mul, Real.sq_sqrt (by positivity), ← pow_mul]
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  have hbig : δ ^ m * (2 : ℝ) ^ (l * (b + 1)) / m.factorial ≤ Real.exp (δ * r) := by
    have := Real.pow_div_factorial_le_exp (δ * r) (mul_nonneg hδ.le (by linarith)) m
    rwa [mul_pow, hrm] at this
  have hpos : 0 < δ ^ m * (2 : ℝ) ^ (l * (b + 1)) / m.factorial := by positivity
  have hinv : Real.exp (-(δ * r)) ≤ m.factorial / (δ ^ m * (2 : ℝ) ^ (l * (b + 1))) := by
    have := one_div_le_one_div_of_le hpos hbig
    rwa [one_div_div, one_div, ← Real.exp_neg] at this
  calc (2 : ℝ) ^ (b * l) * Real.exp (-(c * Real.sqrt xk))
      ≤ (2 : ℝ) ^ (b * l) * (Real.exp (-(c' * σ)) * Real.exp (-(δ * r))) := by
        rw [← Real.exp_add]
        gcongr
        linarith
    _ ≤ (2 : ℝ) ^ (b * l) * (Real.exp (-(c' * σ)) *
          (m.factorial / (δ ^ m * (2 : ℝ) ^ (l * (b + 1))))) := by gcongr
    _ = (m.factorial / δ ^ m) * (1 / 2) ^ l * Real.exp (-(c' * σ)) := by
        rw [show l * (b + 1) = b * l + l by ring, pow_add]
        field_simp
        rw [pow_add, one_div_pow, mul_assoc, mul_one_div_cancel (by positivity), mul_one]

/-- **`eq:winding-pays-relevance`** (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]), abstract form. Fix `b`,
`0 ≤ c' < c` and `lo > 0`. There is `C_b ≥ 0` such that for every `j` and every
sequence with `x_j ≥ lo` and `x_k ≥ 2^{j−k} x_j` (`k ≤ j`),
`∑_{k=0}^{j} 2^{b(j−k)} e^{−c√x_k} ≤ C_b e^{−c'√x_j}`. -/
theorem winding_pays_relevance (b : ℕ) {c c' lo : ℝ} (hc' : 0 ≤ c') (hcc : c' < c)
    (hlo : 0 < lo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x : ℕ → ℝ), lo ≤ x j →
      (∀ k ≤ j, (2 : ℝ) ^ (j - k) * x j ≤ x k) →
      ∑ k ∈ range (j + 1), (2 : ℝ) ^ (b * (j - k)) * Real.exp (-(c * Real.sqrt (x k))) ≤
        C * Real.exp (-(c' * Real.sqrt (x j))) := by
  set A : ℝ := (2 * b + 2).factorial / ((c - c') * Real.sqrt lo) ^ (2 * b + 2)
  have hA : 0 ≤ A := by
    have : 0 < (c - c') * Real.sqrt lo := mul_pos (by linarith) (Real.sqrt_pos.mpr hlo)
    positivity
  refine ⟨2 * A, by positivity, fun j x hxj hx => ?_⟩
  calc ∑ k ∈ range (j + 1), (2 : ℝ) ^ (b * (j - k)) * Real.exp (-(c * Real.sqrt (x k)))
      ≤ ∑ k ∈ range (j + 1), A * (1 / 2) ^ (j - k) * Real.exp (-(c' * Real.sqrt (x j))) :=
        sum_le_sum fun k hk =>
          winding_term_le b (j - k) hc' hcc hlo hxj (hx k (by simpa [Nat.lt_succ_iff] using hk))
    _ = A * Real.exp (-(c' * Real.sqrt (x j))) * ∑ l ∈ range (j + 1), (1 / 2 : ℝ) ^ l := by
        rw [mul_sum, ← sum_range_reflect]
        refine sum_congr rfl fun k hk => ?_
        have hkj := mem_range.mp hk
        rw [show j + 1 - 1 - k = j - k by omega, show j - (j - k) = k by omega]
        ring
    _ ≤ A * Real.exp (-(c' * Real.sqrt (x j))) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 * A * Real.exp (-(c' * Real.sqrt (x j))) := by ring

/-- **`eq:winding-pays-relevance`** (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) on the dyadic scales: fix
`b`, `0 ≤ c' < c` and `lo > 0`; there is `C_b ≥ 0` such that for every `N ≥ 0`
and every `j` with `N s_j ≥ lo`,
`∑_{k=0}^{j} 2^{b(j−k)} e^{−c√(N s_k)} ≤ C_b e^{−c'√(N s_j)}`. -/
theorem infraredScale_winding_pays_relevance (D : InfraredShellData) (b : ℕ) {c c' lo : ℝ}
    (hc' : 0 ≤ c') (hcc : c' < c) (hlo : 0 < lo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ), 0 ≤ N → ∀ j : ℕ, lo ≤ N * infraredScale D j →
      ∑ k ∈ range (j + 1), (2 : ℝ) ^ (b * (j - k)) *
          Real.exp (-(c * Real.sqrt (N * infraredScale D k))) ≤
        C * Real.exp (-(c' * Real.sqrt (N * infraredScale D j))) := by
  obtain ⟨C, hC, h⟩ := winding_pays_relevance b hc' hcc hlo
  refine ⟨C, hC, fun N _ j hj => h j (fun k => N * infraredScale D k) hj fun k hk => ?_⟩
  rw [infraredScale_eq_pow_mul D hk]
  exact le_of_eq (by ring)

end TiltedIsing.Impl.RG


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWPiStrip
public import TiltedIsing.Impl.KSW.KSWSliceInt
public import TiltedIsing.Impl.KSW.KSWLocalizeCellMean

/-! # KSW Lemma 6.5: sums over the half-open strip

For a `1`-periodic `g` and the half-open strip `S = h(ψ+ℤ) ∩ [−1/2,1/2)`, `h = 1/n`:
`∑_{s∈S} Simp₁ g (s) = ∑_{s∈S} g(s)` and `∑_{s∈S} avg¹ g (s) = n ∫_{−1/2}^{1/2} g`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set MeasureTheory
open scoped Classical Matrix

noncomputable section

/-- The strip is `n` consecutive points of the lattice `h(ψ+ℤ)`. -/
theorem ksw_strip_struct {n : ℕ} (hn : 0 < n) {ψ : ℝ} {S : Finset ℝ}
    (hS : ∀ s, s ∈ S ↔ (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2) :
    ∃ j0 : ℤ, ∀ F : ℝ → ℝ, ∑ s ∈ S, F s =
      ∑ k ∈ Finset.range n, F (1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set σ : ℤ → ℝ := fun m => 1 / (n : ℝ) * ((m : ℝ) + ψ) with hσ
  set j0 : ℤ := ⌈-((n : ℝ) / 2) - ψ⌉ with hj0
  have hmem : ∀ j : ℤ, (-(1 / 2) ≤ σ j ∧ σ j < 1 / 2) ↔ (j0 ≤ j ∧ j < j0 + n) := by
    intro j
    have e1 : -(1 / 2) ≤ σ j ↔ -((n : ℝ) / 2) - ψ ≤ j := by
      simp only [hσ]
      rw [← mul_le_mul_iff_of_pos_left hn0]
      constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
    have e2 : σ j < 1 / 2 ↔ (j : ℝ) - n < -((n : ℝ) / 2) - ψ := by
      simp only [hσ]
      constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
    rw [e1, e2, hj0, Int.ceil_le]
    have : j < ⌈-((n : ℝ) / 2) - ψ⌉ + n ↔ j - n < ⌈-((n : ℝ) / 2) - ψ⌉ := by omega
    rw [this, Int.lt_ceil]
    push_cast; rfl
  have hinj : Function.Injective σ := by
    intro a b hab
    simp only [hσ] at hab
    have := mul_left_cancel₀ (by positivity : (1 / (n : ℝ)) ≠ 0) hab
    exact_mod_cast (by linarith : (a : ℝ) = b)
  have hSeq : S = (Finset.range n).image (fun k : ℕ => σ (j0 + k)) := by
    ext s
    rw [hS, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, rfl⟩, h1, h2⟩
      obtain ⟨a, b⟩ := (hmem j).1 ⟨h1, h2⟩
      refine ⟨(j - j0).toNat, Finset.mem_range.2 (by omega), ?_⟩
      congr 1
      have : ((j - j0).toNat : ℤ) = j - j0 := Int.toNat_of_nonneg (by omega)
      rw [this]; ring_nf
    · rintro ⟨k, hk, rfl⟩
      have hk' := Finset.mem_range.1 hk
      refine ⟨⟨j0 + k, rfl⟩, ?_⟩
      exact (hmem _).2 ⟨by omega, by omega⟩
  refine ⟨j0, fun F => ?_⟩
  rw [hSeq, Finset.sum_image]
  intro a _ b _ hab
  have := hinj hab
  exact_mod_cast (by omega : (a : ℤ) = b)

/-- Sum of an `n`-periodic function over `n` consecutive integers is shift invariant. -/
theorem ksw_sum_range_shift {n : ℕ} (G : ℤ → ℝ) (hG : ∀ m, G (m + n) = G m) (j0 : ℤ) :
    ∑ k ∈ Finset.range n, G (j0 + k + 1) = ∑ k ∈ Finset.range n, G (j0 + k) := by
  have h1 := Finset.sum_range_succ (fun k : ℕ => G (j0 + k)) n
  have h2 := Finset.sum_range_succ' (fun k : ℕ => G (j0 + k)) n
  have e : G (j0 + (n : ℕ)) = G j0 := by simpa [add_comm] using hG j0
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at h1 h2 
  have e2 : ∀ k : ℕ, G (j0 + ((k : ℤ) + 1)) = G (j0 + k + 1) := fun k => by ring_nf
  simp only [e2] at h2
  linarith

theorem ksw_sum_range_shift' {n : ℕ} (G : ℤ → ℝ) (hG : ∀ m, G (m + n) = G m) (j0 : ℤ) :
    ∑ k ∈ Finset.range n, G (j0 + k - 1) = ∑ k ∈ Finset.range n, G (j0 + k) := by
  have h := ksw_sum_range_shift G hG (j0 - 1)
  have e1 : ∑ k ∈ Finset.range n, G (j0 - 1 + k + 1) = ∑ k ∈ Finset.range n, G (j0 + k) :=
    Finset.sum_congr rfl (fun k _ => by congr 1; ring)
  have e2 : ∑ k ∈ Finset.range n, G (j0 - 1 + k) = ∑ k ∈ Finset.range n, G (j0 + k - 1) :=
    Finset.sum_congr rfl (fun k _ => by congr 1; ring)
  rw [e1, e2] at h
  exact h.symm

/-- `∑_{s∈S} Simp₁ g (s) = ∑_{s∈S} g(s)` for `1`-periodic `g`. -/
theorem ksw_strip_simp {n : ℕ} (hn : 0 < n) {ψ : ℝ} {S : Finset ℝ}
    (hS : ∀ s, s ∈ S ↔ (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2)
    {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    ∑ s ∈ S, kswSimp1 g s (1 / (n : ℝ)) = ∑ s ∈ S, g s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨j0, hj⟩ := ksw_strip_struct hn hS
  set σ : ℤ → ℝ := fun m => 1 / (n : ℝ) * ((m : ℝ) + ψ) with hσ
  set G : ℤ → ℝ := fun m => g (σ m) with hG
  have hper : ∀ m, G (m + n) = G m := by
    intro m
    have : σ (m + n) = σ m + 1 := by simp only [hσ]; push_cast; field_simp; ring
    simp only [hG, this]; exact hg _
  have hp : ∀ m : ℤ, σ m + 1 / (n : ℝ) = σ (m + 1) := by intro m; simp only [hσ]; push_cast; ring
  have hm : ∀ m : ℤ, σ m - 1 / (n : ℝ) = σ (m - 1) := by intro m; simp only [hσ]; push_cast; ring
  rw [hj, hj]
  unfold kswSimp1
  have e : ∀ k : ℕ, (g (1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ) - 1 / (n : ℝ)) +
      4 * g (1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ)) +
      g (1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ) + 1 / (n : ℝ))) / 6 =
      (G (j0 + k - 1) + 4 * G (j0 + k) + G (j0 + k + 1)) / 6 := by
    intro k
    have h1 := hm (j0 + k); have h2 := hp (j0 + k)
    simp only [hG]
    rw [show 1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ) = σ (j0 + k) from rfl, h1, h2]
  simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ksw_sum_range_shift' G hper, ksw_sum_range_shift G hper]
  simp only [hG, hσ]
  ring

/-- `∑_{s∈S} (2h)⁻¹ ∫_{s−h}^{s+h} g = n ∫_{−1/2}^{1/2} g` for `1`-periodic locally integrable `g`. -/
theorem ksw_strip_avg {n : ℕ} (hn : 0 < n) {ψ : ℝ} {S : Finset ℝ}
    (hS : ∀ s, s ∈ S ↔ (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2)
    {g : ℝ → ℝ} (hg : Function.Periodic g 1) (hint : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    ∑ s ∈ S, kswCellAvg1 g s (1 / (n : ℝ)) = n * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), g x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨j0, hj⟩ := ksw_strip_struct hn hS
  set σ : ℤ → ℝ := fun m => 1 / (n : ℝ) * ((m : ℝ) + ψ) with hσ
  set I : ℤ → ℝ := fun m => ∫ x in σ m..σ (m + 1), g x with hI
  have hper : ∀ m, I (m + n) = I m := by
    intro m
    have h1 : σ (m + n) = σ m + 1 := by simp only [hσ]; push_cast; field_simp; ring
    have h2 : σ (m + n + 1) = σ (m + 1) + 1 := by simp only [hσ]; push_cast; field_simp; ring
    simp only [hI, h1, h2]
    rw [← intervalIntegral.integral_comp_add_right g (a := σ m) (b := σ (m + 1)) (1 : ℝ)]
    exact intervalIntegral.integral_congr (fun x _ => hg x)
  have hsplit : ∀ m : ℤ, ∫ x in σ (m - 1)..σ (m + 1), g x = I (m - 1) + I m := by
    intro m
    simp only [hI, sub_add_cancel]
    exact (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hsum : ∑ k ∈ Finset.range n, I (j0 + k) = ∫ x in (-(1 / 2) : ℝ)..(1 / 2), g x := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun k : ℕ => σ (j0 + k)) (n := n) (fun k _ => hint _ _)
    have e : ∀ k : ℕ, I (j0 + k) = ∫ x in σ (j0 + k)..σ (j0 + ((k + 1 : ℕ) : ℤ)), g x := by
      intro k; simp only [hI]; rw [show j0 + ((k + 1 : ℕ) : ℤ) = j0 + k + 1 by push_cast; ring]
    simp only [e]
    rw [h1]
    have h2 : σ (j0 + (n : ℕ)) = σ (j0 + ((0 : ℕ) : ℤ)) + 1 := by
      simp only [hσ]; push_cast; field_simp; ring
    rw [h2]
    have h3 := hg.intervalIntegral_add_eq (σ (j0 + ((0 : ℕ) : ℤ))) (-(1 / 2))
    rw [h3]; norm_num
  rw [hj]
  have e : ∀ k : ℕ, kswCellAvg1 g (1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ)) (1 / (n : ℝ)) =
      (n / 2) * (I (j0 + k - 1) + I (j0 + k)) := by
    intro k
    unfold kswCellAvg1
    have h1 : σ (j0 + k - 1) = 1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ) - 1 / (n : ℝ) := by
      simp only [hσ]; push_cast; ring
    have h2 : σ (j0 + k + 1) = 1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ) + 1 / (n : ℝ) := by
      simp only [hσ]; push_cast; ring
    rw [← h1, ← h2, hsplit]
    field_simp
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [ksw_sum_range_shift' I hper, hsum]
  ring

/-- Every column `s ↦ log|P̃(e^{2πir}, e^{2πis})|` is locally integrable. -/
theorem ksw_prect_col_integrable {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) (r : ℝ)
    (α β : ℝ) : IntervalIntegrable (fun s => kswPrect A r s) volume α β := by
  obtain ⟨h0, h1⟩ := ksw_pd_diag hA
  have hdet := ksw_det_pos hc hA
  have hq : 0 < A.det / (A 0 0 + A 1 1) := div_pos hdet (by linarith)
  have hs := hA.1
  set φ : ℝ → ℝ := fun s => ‖kswModelSymbol A (kswCirc (2 * Real.pi * r)) (kswCirc (2 * Real.pi * s))‖
    with hφ
  have hlow : ∀ s, 4 * (A.det / (A 0 0 + A 1 1)) *
      (Real.sin (2 * Real.pi * r / 2) ^ 2 + Real.sin (2 * Real.pi * s / 2) ^ 2) ≤ φ s :=
    fun s => ksw_norm_symbol_lower hs (by linarith) (by linarith) hdet.le _ _
  have hc' : Continuous φ := by
    have hφ' : φ = fun s => |kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * r) (2 * Real.pi * s)| := by
      funext s
      simp only [hφ]
      rw [ksw_symbol_real, Complex.norm_real, Real.norm_eq_abs]
      rfl
    rw [hφ']
    simp only [kswR]
    fun_prop
  have hfun : (fun s => kswPrect A r s) = fun s => Real.log (φ s) := rfl
  rw [hfun]
  refine ksw_log_intervalIntegrable_1d hc' (fun t => norm_nonneg _) (B0 := 4 * (|A 0 0| + |A 1 1| + 2 * |A 0 1|)) ?_ ?_ α β
  · intro t
    simp only [hφ]
    rw [ksw_symbol_real, Complex.norm_real, Real.norm_eq_abs]
    have hdet' : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := by
      have := hdet; rw [Matrix.det_fin_two, ← hs] at this; nlinarith
    have hn := ksw_realForm_lower (A := A) (by linarith) (by linarith) hdet' (2 * Real.pi * r)
      (2 * Real.pi * t)
    have hnn : 0 ≤ kswRealForm A (2 * Real.pi * r) (2 * Real.pi * t) :=
      le_trans (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hdet' (by linarith))) (by positivity)) hn
    rw [abs_of_nonneg hnn]
    exact ksw_kswR_le _ _ _ _ _
  · intro t ht
    have h2 : Real.sin (2 * Real.pi * t / 2) ^ 2 = 0 := by
      have := hlow t
      rw [ht] at this
      have hh : 0 ≤ Real.sin (2 * Real.pi * r / 2) ^ 2 := sq_nonneg _
      have hh2 : 0 ≤ Real.sin (2 * Real.pi * t / 2) ^ 2 := sq_nonneg _
      nlinarith
    have hsin : Real.sin (Real.pi * t) = 0 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      rwa [show 2 * Real.pi * t / 2 = Real.pi * t by ring] at this
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
    refine ⟨4 * (A.det / (A 0 0 + A 1 1)) * (4 / 9), by positivity, 1 / 2, by norm_num, fun u hu => ?_⟩
    refine le_trans ?_ (hlow (t + u))
    have e : Real.sin (2 * Real.pi * (t + u) / 2) ^ 2 = Real.sin (Real.pi * u) ^ 2 := by
      have : 2 * Real.pi * (t + u) / 2 = Real.pi * u + m * Real.pi := by linarith
      rw [this, Real.sin_add_int_mul_pi, mul_pow]
      rcases Int.even_or_odd m with h | h <;> simp [h.neg_one_zpow]
    have := ksw_sin_pi_sq_lower (x := u) (by linarith [hu])
    rw [e]
    nlinarith [sq_nonneg (Real.sin (2 * Real.pi * r / 2)), mul_pos hq (by norm_num : (0:ℝ) < 4)]

/-- `β(e^{2πir}) ≠ 0` for `|r| ≤ r₁`. -/
theorem ksw_beta_ne {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {r : ℝ}
    (hr : |r| ≤ kswR1 c B) : kswBeta A (kswCirc (2 * Real.pi * r)) ≠ 0 := by
  intro h0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hA.2.1 0 0)
  have hr1 := ksw_kswR1_pos hc hB0
  have hr1le := ksw_R1_le hc hA
  have h11 := (ksw_pd_diag hA).2
  rw [ksw_beta_circ] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.zero_re] at hre
  norm_num at hre
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * r)
  have hcos1 := Real.cos_le_one (2 * Real.pi * r)
  have hA01 : |A 0 1| ≤ B := hA.2.1 0 1
  have hpi : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
  have hpi0 := Real.pi_pos
  have hrr : r ^ 2 ≤ kswR1 c B ^ 2 := by
    have := abs_le.1 hr
    nlinarith
  have e : kswR1 c B * (40 * (B + 1)) = c := by unfold kswR1; field_simp
  -- `A 1 1 = A 0 1 (1 - cos θ) ≤ B (2π² r²)`
  have h1 : A 1 1 ≤ B * (2 * Real.pi ^ 2 * r ^ 2) := by
    have h2 : A 1 1 = A 0 1 * (1 - Real.cos (2 * Real.pi * r)) := by linarith
    rw [h2]
    calc A 0 1 * (1 - Real.cos (2 * Real.pi * r)) ≤ |A 0 1| * (1 - Real.cos (2 * Real.pi * r)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ B * ((2 * Real.pi * r) ^ 2 / 2) :=
          mul_le_mul hA01 (by linarith) (by linarith) hB0
      _ = B * (2 * Real.pi ^ 2 * r ^ 2) := by ring
  have h3 : B * (2 * Real.pi ^ 2 * r ^ 2) ≤ B * (2 * 10.24 * kswR1 c B ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hB0
    have : Real.pi ^ 2 ≤ 10.24 := by nlinarith
    nlinarith [sq_nonneg r]
  have h4 : B * (2 * 10.24 * kswR1 c B ^ 2) < c := by
    have : B * kswR1 c B ≤ kswR1 c B * (B + 1) := by nlinarith
    have h5 : kswR1 c B * (B + 1) = c / 40 := by linarith [e]
    nlinarith [mul_pos hr1 hr1]
  linarith

end

end TiltedIsing.KSWDraft


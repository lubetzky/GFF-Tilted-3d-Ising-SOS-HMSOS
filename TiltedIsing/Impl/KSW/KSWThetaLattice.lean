-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWSimpson

/-! # KSW Lemma 6.5, part 6: lattice bookkeeping

Pure real-analysis lemmas: telescoping of the three-point Simpson weights over an integer interval,
and the comparison of a finite two-sided sum with the sum of two series. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Finset
open scoped Classical

noncomputable section

theorem ksw_sum_Icc_top (f : ℤ → ℝ) {a b : ℤ} (h : a ≤ b + 1) :
    ∑ m ∈ Icc a (b + 1), f m = ∑ m ∈ Icc a b, f m + f (b + 1) := by
  have : Icc a (b + 1) = insert (b + 1) (Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [this, Finset.sum_insert (by simp)]; ring

/-- Second differences telescope. -/
theorem ksw_simp_telescope (G : ℤ → ℝ) {m0 m1 : ℤ} (h : m0 ≤ m1) :
    ∑ m ∈ Icc m0 m1, (G (m - 1) + 4 * G m + G (m + 1)) / 6 =
      ∑ m ∈ Icc m0 m1, G m + (G (m1 + 1) - G m1 - G m0 + G (m0 - 1)) / 6 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m1 = m0 + d := ⟨(m1 - m0).toNat, by omega⟩
  induction d with
  | zero => simp; ring
  | succ k ih =>
    have hk : m0 ≤ m0 + k := by omega
    rw [show m0 + ((k + 1 : ℕ) : ℤ) = (m0 + k) + 1 by push_cast; ring]
    rw [ksw_sum_Icc_top _ (by omega), ksw_sum_Icc_top _ (by omega), ih hk]
    have : m0 + k + 1 - 1 = m0 + k := by ring
    simp only [this]
    ring

/-- Splitting the interval `Icc m0 m1` (with `m0 ≤ -1`, `0 ≤ m1`) into the two series. -/
theorem ksw_split_sum (F : ℤ → ℝ) {m0 m1 : ℤ} (h0 : m0 ≤ -1) (h1 : 0 ≤ m1) :
    ∑ m ∈ Icc m0 m1, F m =
      ∑ k ∈ range (m1 + 1).toNat, F k + ∑ k ∈ range (-m0).toNat, F (-(k : ℤ) - 1) := by
  have hdisj : Disjoint ((range (m1 + 1).toNat).image (fun k : ℕ => (k : ℤ)))
      ((range (-m0).toNat).image (fun k : ℕ => -(k : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_range] at hx hx'
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, hb⟩ := hx'
    omega
  have hset : Icc m0 m1 = (range (m1 + 1).toNat).image (fun k : ℕ => (k : ℤ)) ∪
      (range (-m0).toNat).image (fun k : ℕ => -(k : ℤ) - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      by_cases hx0 : 0 ≤ x
      · left; exact ⟨x.toNat, by omega, by omega⟩
      · right; exact ⟨(-x - 1).toNat, by omega, by omega⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> omega
  rw [hset, Finset.sum_union hdisj, Finset.sum_image (by intro a _ b _ h; simpa using h),
    Finset.sum_image (by intro a _ b _ h; simp only at h; omega)]

/-- Two-sided model function from two series. -/
def kswTwoSided (a b : ℕ → ℝ) (m : ℤ) : ℝ := if 0 ≤ m then a m.toNat else b (-m - 1).toNat

theorem ksw_lattice {n : ℕ} (hn : 0 < n) {T e₀ ε₁ ε₂ φ₀ : ℝ} (hT : 1 ≤ T) (h0 : 0 < φ₀) (h1 : φ₀ ≤ 1)
    {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) {g : ℝ → ℝ}
    (H1 : ∀ m : ℤ, |φ₀ + m| ≤ T + 1 →
      |g ((φ₀ + m) / n) - kswTwoSided a b m| ≤ e₀)
    (H2 : ∀ m : ℤ, T - 1 ≤ |φ₀ + m| → |φ₀ + m| ≤ T + 1 → |kswTwoSided a b m| ≤ ε₁)
    (H3a : ∀ K : ℕ, T - 1 ≤ K → |∑' k, a (K + k)| ≤ ε₂)
    (H3b : ∀ K : ℕ, T - 1 ≤ K → |∑' k, b (K + k)| ≤ ε₂)
    {R : Finset ℝ} (hR : ∀ r, r ∈ R ↔ (∃ m : ℤ, r = (φ₀ + m) / n) ∧ |r| ≤ T / n) :
    |∑ r ∈ R, kswSimp1 g r (1 / (n : ℝ)) - (∑' k, a k + ∑' k, b k)| ≤
      (2 * T + 2) * e₀ + 2 / 3 * (e₀ + ε₁) + 2 * ε₂ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set m0 : ℤ := ⌈-T - φ₀⌉ with hm0
  set m1 : ℤ := ⌊T - φ₀⌋ with hm1
  have hmem : ∀ m : ℤ, m ∈ Icc m0 m1 ↔ |φ₀ + m| ≤ T := by
    intro m
    rw [Finset.mem_Icc, hm0, hm1, Int.ceil_le, Int.le_floor, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hm0' : m0 ≤ -1 := by
    rw [hm0, Int.ceil_le]; push_cast; linarith
  have hm1' : 0 ≤ m1 := by
    rw [hm1, Int.le_floor]; push_cast; linarith
  have hRimg : R = (Icc m0 m1).image (fun m : ℤ => (φ₀ + m) / n) := by
    ext r
    rw [hR r, Finset.mem_image]
    constructor
    · rintro ⟨⟨m, rfl⟩, hr⟩
      refine ⟨m, (hmem m).2 ?_, rfl⟩
      rw [abs_div, abs_of_pos hn0, div_le_div_iff_of_pos_right hn0] at hr
      exact hr
    · rintro ⟨m, hm, rfl⟩
      refine ⟨⟨m, rfl⟩, ?_⟩
      rw [abs_div, abs_of_pos hn0, div_le_div_iff_of_pos_right hn0]
      exact (hmem m).1 hm
  have hinj : Set.InjOn (fun m : ℤ => (φ₀ + m) / (n : ℝ)) (Icc m0 m1 : Set ℤ) := by
    intro x _ y _ h
    simp only at h
    have : (φ₀ + x) = (φ₀ + y) := by
      field_simp at h; exact h
    exact_mod_cast (by linarith : (x : ℝ) = y)
  have hm1r : (0 : ℝ) ≤ m1 := by exact_mod_cast hm1'
  have hm0r : (m0 : ℝ) ≤ -1 := by exact_mod_cast hm0'
  set G : ℤ → ℝ := fun m => g ((φ₀ + m) / n) with hG
  have hsum1 : ∑ r ∈ R, kswSimp1 g r (1 / (n : ℝ)) =
      ∑ m ∈ Icc m0 m1, (G (m - 1) + 4 * G m + G (m + 1)) / 6 := by
    rw [hRimg, Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [kswSimp1, hG]
    congr 3 <;> push_cast <;> field_simp <;> ring
  rw [hsum1, ksw_simp_telescope G (by omega)]
  set F : ℤ → ℝ := kswTwoSided a b with hF
  -- comparison of G and F on the interval
  have hGF : ∀ m : ℤ, |φ₀ + m| ≤ T + 1 → |G m - F m| ≤ e₀ := fun m hm => H1 m hm
  have hrange : ∀ m ∈ Icc m0 m1, |φ₀ + m| ≤ T + 1 := fun m hm => by
    have := (hmem m).1 hm; linarith
  have hcard : ((Icc m0 m1).card : ℝ) ≤ 2 * T + 2 := by
    rw [Int.card_Icc]
    have h1' : (m1 : ℝ) ≤ T - φ₀ := by rw [hm1]; exact Int.floor_le _
    have h2' : -T - φ₀ ≤ (m0 : ℝ) := by rw [hm0]; exact Int.le_ceil _
    have h3' : (m0 : ℝ) < -T - φ₀ + 1 := by rw [hm0]; exact Int.ceil_lt_add_one _
    have : ((m1 + 1 - m0).toNat : ℝ) = (m1 : ℝ) + 1 - m0 := by
      have h0' : (0 : ℤ) ≤ m1 + 1 - m0 := by omega
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0']; push_cast; ring
    rw [this]; linarith
  have hsumGF : |∑ m ∈ Icc m0 m1, G m - ∑ m ∈ Icc m0 m1, F m| ≤ (2 * T + 2) * e₀ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Icc m0 m1, |G m - F m| ≤ ∑ m ∈ Icc m0 m1, e₀ :=
          Finset.sum_le_sum (fun m hm => hGF m (hrange m hm))
      _ = (Icc m0 m1).card * e₀ := by simp
      _ ≤ (2 * T + 2) * e₀ := by
          have : 0 ≤ e₀ := (abs_nonneg _).trans (H1 (-1) (by rw [abs_le]; constructor <;> push_cast <;> linarith))
          nlinarith
  -- boundary terms
  have hbd : ∀ m : ℤ, T - 1 ≤ |φ₀ + m| → |φ₀ + m| ≤ T + 1 → |G m| ≤ e₀ + ε₁ := by
    intro m h1 h2
    have := hGF m h2
    have := H2 m h1 h2
    calc |G m| = |(G m - F m) + F m| := by ring_nf
      _ ≤ |G m - F m| + |F m| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hb1 := hbd (m1 + 1) (by
    have : T - φ₀ < (m1 : ℝ) + 1 := by rw [hm1]; exact Int.lt_floor_add_one _
    have h2 : (m1 : ℝ) ≤ T - φ₀ := by rw [hm1]; exact Int.floor_le _
    rw [abs_of_pos (by push_cast; linarith)]; push_cast; linarith) (by
    have h2 : (m1 : ℝ) ≤ T - φ₀ := by rw [hm1]; exact Int.floor_le _
    rw [abs_le]; constructor <;> push_cast <;> linarith)
  have hb2 := hbd m1 (by
    have : T - φ₀ < (m1 : ℝ) + 1 := by rw [hm1]; exact Int.lt_floor_add_one _
    rw [abs_of_pos (by have h2 : (m1 : ℝ) ≥ 0 := by exact_mod_cast hm1'
                       linarith)]; linarith) (by
    have h2 : (m1 : ℝ) ≤ T - φ₀ := by rw [hm1]; exact Int.floor_le _
    rw [abs_le]; constructor <;> (have h3 : (m1 : ℝ) ≥ 0 := by exact_mod_cast hm1'); all_goals linarith)
  have hb3 := hbd m0 (by
    have h2 : -T - φ₀ ≤ (m0 : ℝ) := by rw [hm0]; exact Int.le_ceil _
    have h3 : (m0 : ℝ) < -T - φ₀ + 1 := by rw [hm0]; exact Int.ceil_lt_add_one _
    rw [abs_of_neg (by linarith)]; linarith) (by
    have h2 : -T - φ₀ ≤ (m0 : ℝ) := by rw [hm0]; exact Int.le_ceil _
    rw [abs_le]; constructor <;> linarith)
  have hb4 := hbd (m0 - 1) (by
    have h3 : (m0 : ℝ) < -T - φ₀ + 1 := by rw [hm0]; exact Int.ceil_lt_add_one _
    have h2 : -T - φ₀ ≤ (m0 : ℝ) := by rw [hm0]; exact Int.le_ceil _
    rw [abs_of_neg (by push_cast; linarith)]; push_cast; linarith) (by
    have h2 : -T - φ₀ ≤ (m0 : ℝ) := by rw [hm0]; exact Int.le_ceil _
    have h3 : (m0 : ℝ) < -T - φ₀ + 1 := by rw [hm0]; exact Int.ceil_lt_add_one _
    rw [abs_le]; constructor <;> push_cast <;> linarith)
  have hbdry : |(G (m1 + 1) - G m1 - G m0 + G (m0 - 1)) / 6| ≤ 2 / 3 * (e₀ + ε₁) := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6), div_le_iff₀ (by norm_num)]
    have := abs_add_le (G (m1 + 1) - G m1 - G m0) (G (m0 - 1))
    have := abs_sub (G (m1 + 1) - G m1) (G m0)
    have := abs_sub (G (m1 + 1)) (G m1)
    linarith
  -- series part
  rw [hF] at *
  have hsplit := ksw_split_sum (kswTwoSided a b) hm0' hm1'
  have hFa : ∀ k : ℕ, kswTwoSided a b (k : ℤ) = a k := by
    intro k; simp [kswTwoSided]
  have hFb : ∀ k : ℕ, kswTwoSided a b (-(k : ℤ) - 1) = b k := by
    intro k
    have : ¬ (0 ≤ -(k : ℤ) - 1) := by omega
    simp only [kswTwoSided, this, if_false]
    congr 1; omega
  simp only [hFa, hFb] at hsplit
  set K₁ : ℕ := (m1 + 1).toNat with hK₁
  set K₂ : ℕ := (-m0).toNat with hK₂
  have hK₁r : T - 1 ≤ (K₁ : ℝ) := by
    have : ((K₁ : ℤ)) = m1 + 1 := by rw [hK₁]; exact Int.toNat_of_nonneg (by omega)
    have h3 : T - φ₀ < (m1 : ℝ) + 1 := by rw [hm1]; exact Int.lt_floor_add_one _
    have : (K₁ : ℝ) = (m1 : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hK₂r : T - 1 ≤ (K₂ : ℝ) := by
    have : ((K₂ : ℤ)) = -m0 := by rw [hK₂]; exact Int.toNat_of_nonneg (by omega)
    have h2 : -T - φ₀ ≤ (m0 : ℝ) := by rw [hm0]; exact Int.le_ceil _
    have h3 : (m0 : ℝ) < -T - φ₀ + 1 := by rw [hm0]; exact Int.ceil_lt_add_one _
    have : (K₂ : ℝ) = -(m0 : ℝ) := by exact_mod_cast this
    linarith
  have hta : |∑' k, a k - ∑ k ∈ range K₁, a k| ≤ ε₂ := by
    have := (ha.sum_add_tsum_nat_add K₁).symm
    have h : ∑' k, a k - ∑ k ∈ range K₁, a k = ∑' k, a (k + K₁) := by linarith
    rw [h]
    simp only [add_comm _ K₁]
    exact H3a K₁ hK₁r
  have htb : |∑' k, b k - ∑ k ∈ range K₂, b k| ≤ ε₂ := by
    have := (hb.sum_add_tsum_nat_add K₂).symm
    have h : ∑' k, b k - ∑ k ∈ range K₂, b k = ∑' k, b (k + K₂) := by linarith
    rw [h]
    simp only [add_comm _ K₂]
    exact H3b K₂ hK₂r
  have hFsum : |∑ m ∈ Icc m0 m1, kswTwoSided a b m - (∑' k, a k + ∑' k, b k)| ≤ 2 * ε₂ := by
    rw [hsplit]
    have := abs_add_le (∑' k, a k - ∑ k ∈ range K₁, a k) (∑' k, b k - ∑ k ∈ range K₂, b k)
    have e : ∑ k ∈ range K₁, a k + ∑ k ∈ range K₂, b k - (∑' k, a k + ∑' k, b k) =
        -((∑' k, a k - ∑ k ∈ range K₁, a k) + (∑' k, b k - ∑ k ∈ range K₂, b k)) := by ring
    rw [e, abs_neg]; linarith
  calc _ = |(∑ m ∈ Icc m0 m1, G m - ∑ m ∈ Icc m0 m1, kswTwoSided a b m) +
        (∑ m ∈ Icc m0 m1, kswTwoSided a b m - (∑' k, a k + ∑' k, b k)) +
        (G (m1 + 1) - G m1 - G m0 + G (m0 - 1)) / 6| := by congr 1; ring
    _ ≤ |∑ m ∈ Icc m0 m1, G m - ∑ m ∈ Icc m0 m1, kswTwoSided a b m| +
        |∑ m ∈ Icc m0 m1, kswTwoSided a b m - (∑' k, a k + ∑' k, b k)| +
        |(G (m1 + 1) - G m1 - G m0 + G (m0 - 1)) / 6| := by
          refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

end

end TiltedIsing.KSWDraft

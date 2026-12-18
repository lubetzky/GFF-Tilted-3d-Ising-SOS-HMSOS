-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

/-! # KSW grid sum of inverse quartics

For the rectilinear grid `h(ℤ+φ) × h(ℤ+ψ)` and `0 < h ≤ μ`, every finite set `S` of grid points with
sup-norm `t ≥ μ` satisfies `∑_S t⁻⁴ ≤ 18 h⁻² μ⁻²` (KSW, proof of Lemma 6.1, `∑ t⁻⁴ ≲ n² μ⁻²`
with `n = h⁻¹`).  Proof: rows of the max-norm region, a one-dimensional tail bound for
`(x₀+k)⁻³`, and the count `#{j : |j+ψ| ≤ a} ≤ 2a+1`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

noncomputable section

/-- Telescoping step: `(y+1)⁻³ ≤ ½ (y⁻² - (y+1)⁻²)` for `y > 0`. -/
theorem ksw_inv_cube_telescope {y : ℝ} (hy : 0 < y) :
    ((y + 1) ^ 3)⁻¹ ≤ (1 / 2) * ((y ^ 2)⁻¹ - ((y + 1) ^ 2)⁻¹) := by
  have h : (y ^ 2)⁻¹ - ((y + 1) ^ 2)⁻¹ - 2 * ((y + 1) ^ 3)⁻¹
      = (3 * y + 1) / (y ^ 2 * (y + 1) ^ 3) := by
    field_simp
    ring
  have : 0 ≤ (3 * y + 1) / (y ^ 2 * (y + 1) ^ 3) := by positivity
  linarith

/-- Arithmetic-progression tail: `∑_{k < N} (x₀+k)⁻³ ≤ (3/2) x₀⁻²` for `x₀ ≥ 1`. -/
theorem ksw_ap_tail_cube {x0 : ℝ} (hx : 1 ≤ x0) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((x0 + k) ^ 3)⁻¹ ≤ (3 / 2) * (x0 ^ 2)⁻¹ := by
  have hx0 : 0 < x0 := by linarith
  have key : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), ((x0 + k) ^ 3)⁻¹
      ≤ (3 / 2) * (x0 ^ 2)⁻¹ - (1 / 2) * ((x0 + N) ^ 2)⁻¹ := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, zero_add]
      have h3 : (x0 ^ 3)⁻¹ ≤ (x0 ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        nlinarith [sq_nonneg x0]
      linarith
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hy : 0 < x0 + N := by positivity
      have := ksw_inv_cube_telescope hy
      have e : x0 + ((N + 1 : ℕ) : ℝ) = x0 + N + 1 := by push_cast; ring
      rw [e]
      linarith
  rcases N with _ | N
  · simp; positivity
  · have := key N
    have : 0 ≤ ((x0 + N) ^ 2)⁻¹ := by positivity
    linarith

/-- One-sided tail over a finite set of integers: if `i + φ ≥ ν ≥ 1` on `T`, then
`∑_T (i+φ)⁻³ ≤ (3/2) ν⁻²`. -/
theorem ksw_int_tail_cube (T : Finset ℤ) (φ ν : ℝ) (hν : 1 ≤ ν)
    (hT : ∀ i ∈ T, ν ≤ (i : ℝ) + φ) :
    ∑ i ∈ T, (((i : ℝ) + φ) ^ 3)⁻¹ ≤ (3 / 2) * (ν ^ 2)⁻¹ := by
  by_cases hne : T.Nonempty
  · set i0 : ℤ := T.min' hne with hi0
    have hi0T : i0 ∈ T := Finset.min'_mem T hne
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i ∈ T, i ≤ i0 + M := by
      refine ⟨(T.max' hne - i0).toNat, fun i hi => ?_⟩
      have h1 := Finset.le_max' T i hi
      have h2 : T.max' hne - i0 ≤ ((T.max' hne - i0).toNat : ℤ) := Int.self_le_toNat _
      omega
    have hsub : T ⊆ (Finset.range (M + 1)).image (fun k : ℕ => i0 + (k : ℤ)) := by
      intro i hi
      have h1 : i0 ≤ i := Finset.min'_le T i hi
      have h2 := hM i hi
      rw [Finset.mem_image]
      exact ⟨(i - i0).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    have hpos : ∀ i ∈ T, 0 ≤ (((i : ℝ) + φ) ^ 3)⁻¹ := fun i hi => by
      have := hT i hi
      have : 0 < (i : ℝ) + φ := by linarith
      positivity
    calc ∑ i ∈ T, (((i : ℝ) + φ) ^ 3)⁻¹
        ≤ ∑ i ∈ (Finset.range (M + 1)).image (fun k : ℕ => i0 + (k : ℤ)),
            (((i : ℝ) + φ) ^ 3)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i hi _
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
          have h0 := hT i0 hi0T
          have : 0 < (i0 : ℝ) + φ := by linarith
          have : (0 : ℝ) < ((i0 : ℝ) + k) + φ := by
            have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            linarith
          push_cast
          have : 0 < (i0 : ℝ) + k + φ := by linarith
          positivity
      _ = ∑ k ∈ Finset.range (M + 1), ((((i0 + (k : ℤ) : ℤ) : ℝ) + φ) ^ 3)⁻¹ := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          have : (a : ℤ) = b := by simpa using hab
          exact_mod_cast this
      _ = ∑ k ∈ Finset.range (M + 1), ((((i0 : ℝ) + φ) + k) ^ 3)⁻¹ := by
          apply Finset.sum_congr rfl
          intro k _
          push_cast
          ring_nf
      _ ≤ (3 / 2) * ((((i0 : ℝ) + φ)) ^ 2)⁻¹ :=
          ksw_ap_tail_cube (by linarith [hT i0 hi0T]) _
      _ ≤ (3 / 2) * (ν ^ 2)⁻¹ := by
          have h0 := hT i0 hi0T
          have : ν ^ 2 ≤ ((i0 : ℝ) + φ) ^ 2 := by nlinarith
          have := inv_anti₀ (by positivity) this
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp; positivity

/-- Two-sided tail: `|i+φ| ≥ ν ≥ 1` on `T` gives `∑_T |i+φ|⁻³ ≤ 3 ν⁻²`. -/
theorem ksw_int_tail_cube_abs (T : Finset ℤ) (φ ν : ℝ) (hν : 1 ≤ ν)
    (hT : ∀ i ∈ T, ν ≤ |(i : ℝ) + φ|) :
    ∑ i ∈ T, (|(i : ℝ) + φ| ^ 3)⁻¹ ≤ 3 * (ν ^ 2)⁻¹ := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun i => 0 ≤ (i : ℝ) + φ)
    (fun i => (|(i : ℝ) + φ| ^ 3)⁻¹)
  rw [← hsplit]
  set Tp := T.filter (fun i : ℤ => 0 ≤ (i : ℝ) + φ) with hTp
  set Tn := T.filter (fun i : ℤ => ¬ 0 ≤ (i : ℝ) + φ) with hTn
  have h1 : ∑ i ∈ Tp, (|(i : ℝ) + φ| ^ 3)⁻¹ ≤ (3 / 2) * (ν ^ 2)⁻¹ := by
    have := ksw_int_tail_cube Tp φ ν hν (fun i hi => by
      obtain ⟨hiT, hi0⟩ := Finset.mem_filter.mp hi
      have := hT i hiT
      rwa [abs_of_nonneg hi0] at this)
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (Finset.mem_filter.mp hi).2]
  have h2 : ∑ i ∈ Tn, (|(i : ℝ) + φ| ^ 3)⁻¹ ≤ (3 / 2) * (ν ^ 2)⁻¹ := by
    have := ksw_int_tail_cube (Tn.image (fun i => -i)) (-φ) ν hν (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hjT, hj0⟩ := Finset.mem_filter.mp hj
      have := hT j hjT
      rw [abs_of_neg (not_le.mp hj0)] at this
      push_cast
      linarith)
    rw [Finset.sum_image (fun a _ b _ h => by simpa using h)] at this
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 := not_le.mp (Finset.mem_filter.mp hi).2
    rw [abs_of_neg hi0]
    push_cast
    congr 2
    ring
  linarith

/-- Number of integers `j` with `|j + ψ| ≤ a` is at most `2a + 1`. -/
theorem ksw_card_abs_le (ψ a : ℝ) (ha : 0 ≤ a) :
    (((Finset.Icc ⌈-a - ψ⌉ ⌊a - ψ⌋).card : ℕ) : ℝ) ≤ 2 * a + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.ceil_lt_add_one (-a - ψ)
  have h2 := Int.floor_le (a - ψ)
  rcases le_or_gt (⌊a - ψ⌋ + 1 - ⌈-a - ψ⌉) 0 with h | h
  · have : (⌊a - ψ⌋ + 1 - ⌈-a - ψ⌉).toNat = 0 := Int.toNat_eq_zero.mpr h
    rw [this]; simp; linarith
  · have : (((⌊a - ψ⌋ + 1 - ⌈-a - ψ⌉).toNat : ℕ) : ℤ) = ⌊a - ψ⌋ + 1 - ⌈-a - ψ⌉ :=
      Int.toNat_of_nonneg h.le
    have h3 : (((⌊a - ψ⌋ + 1 - ⌈-a - ψ⌉).toNat : ℕ) : ℝ) = (⌊a - ψ⌋ : ℝ) + 1 - ⌈-a - ψ⌉ := by
      exact_mod_cast this
    rw [h3]
    have h4 := Int.le_ceil (-a - ψ)
    linarith

/-- Row estimate: the set of `j` with `|j+ψ| ≤ a` for `(i, j) ∈ S` is bounded by `2a+1` points. -/
theorem ksw_fiber_card_le (S : Finset (ℤ × ℤ)) (φ ψ : ℝ) (i : ℤ)
    (hS : ∀ p ∈ S, |(p.2 : ℝ) + ψ| ≤ |(p.1 : ℝ) + φ|) :
    (((S.filter (fun p => p.1 = i)).card : ℕ) : ℝ) ≤ 2 * |(i : ℝ) + φ| + 1 := by
  classical
  have hsub : (S.filter (fun p => p.1 = i)).image (fun p => p.2)
      ⊆ Finset.Icc ⌈-|(i : ℝ) + φ| - ψ⌉ ⌊|(i : ℝ) + φ| - ψ⌋ := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hpS, hpi⟩ := Finset.mem_filter.mp hp
    have h := hS p hpS
    rw [hpi] at h
    rw [Finset.mem_Icc]
    have h2 := abs_le.mp h
    constructor
    · apply Int.ceil_le.mpr; linarith [h2.1]
    · apply Int.le_floor.mpr; linarith [h2.2]
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2) (S.filter (fun p => p.1 = i) : Set (ℤ × ℤ)) := by
    intro p hp q hq h
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    exact Prod.ext (h1.trans h2.symm) h
  have hc : (S.filter (fun p => p.1 = i)).card ≤ (Finset.Icc ⌈-|(i : ℝ) + φ| - ψ⌉
      ⌊|(i : ℝ) + φ| - ψ⌋).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  exact le_trans (by exact_mod_cast hc) (ksw_card_abs_le ψ _ (abs_nonneg _))

/-- Core estimate on the shifted integer lattice: `∑_S max(|i+φ|,|j+ψ|)⁻⁴ ≤ 18 ν⁻²` when
`max ≥ ν ≥ 1` on `S`. -/
theorem ksw_grid_inv_quartic_int (S : Finset (ℤ × ℤ)) (φ ψ ν : ℝ) (hν : 1 ≤ ν)
    (hS : ∀ p ∈ S, ν ≤ max |(p.1 : ℝ) + φ| |(p.2 : ℝ) + ψ|) :
    ∑ p ∈ S, ((max |(p.1 : ℝ) + φ| |(p.2 : ℝ) + ψ|) ^ 4)⁻¹ ≤ 18 * (ν ^ 2)⁻¹ := by
  classical
  -- region 1 : |j+ψ| ≤ |i+φ|
  have region : ∀ (φ ψ : ℝ) (S : Finset (ℤ × ℤ)),
      (∀ p ∈ S, ν ≤ |(p.1 : ℝ) + φ|) → (∀ p ∈ S, |(p.2 : ℝ) + ψ| ≤ |(p.1 : ℝ) + φ|) →
      ∑ p ∈ S, ((|(p.1 : ℝ) + φ|) ^ 4)⁻¹ ≤ 9 * (ν ^ 2)⁻¹ := by
    intro φ ψ S h1 h2
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image Prod.fst)
      (g := Prod.fst) (fun p hp => Finset.mem_image_of_mem _ hp)
      (fun p => ((|(p.1 : ℝ) + φ|) ^ 4)⁻¹)
    rw [← hfib]
    have hrow : ∀ i ∈ S.image Prod.fst,
        ∑ p ∈ S.filter (fun p => p.1 = i), ((|(p.1 : ℝ) + φ|) ^ 4)⁻¹
          ≤ 3 * (|(i : ℝ) + φ| ^ 3)⁻¹ := by
      intro i hi
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hi
      have hν0 := h1 p0 hp0
      have hpos : 1 ≤ |(p0.1 : ℝ) + φ| := le_trans hν hν0
      have hc := ksw_fiber_card_le S φ ψ p0.1 h2
      rw [Finset.sum_congr rfl (g := fun _ => ((|(p0.1 : ℝ) + φ|) ^ 4)⁻¹)
        (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
      rw [Finset.sum_const, nsmul_eq_mul]
      set a := |(p0.1 : ℝ) + φ| with ha
      have ha0 : 0 < a := by linarith
      calc (((S.filter (fun p => p.1 = p0.1)).card : ℕ) : ℝ) * (a ^ 4)⁻¹
          ≤ (2 * a + 1) * (a ^ 4)⁻¹ := by
            apply mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ (3 * a) * (a ^ 4)⁻¹ := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 3 * (a ^ 3)⁻¹ := by field_simp
    calc ∑ i ∈ S.image Prod.fst, ∑ p ∈ S.filter (fun p => p.1 = i), ((|(p.1 : ℝ) + φ|) ^ 4)⁻¹
        ≤ ∑ i ∈ S.image Prod.fst, 3 * (|(i : ℝ) + φ| ^ 3)⁻¹ := Finset.sum_le_sum hrow
      _ = 3 * ∑ i ∈ S.image Prod.fst, (|(i : ℝ) + φ| ^ 3)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 3 * (3 * (ν ^ 2)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply ksw_int_tail_cube_abs _ φ ν hν
          intro i hi
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
          exact h1 p hp
      _ = 9 * (ν ^ 2)⁻¹ := by ring
  set S1 := S.filter (fun p => |(p.2 : ℝ) + ψ| ≤ |(p.1 : ℝ) + φ|)
  set S2 := S.filter (fun p => ¬ |(p.2 : ℝ) + ψ| ≤ |(p.1 : ℝ) + φ|)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => |(p.2 : ℝ) + ψ| ≤ |(p.1 : ℝ) + φ|)]
  have e1 : ∑ p ∈ S1, ((max |(p.1 : ℝ) + φ| |(p.2 : ℝ) + ψ|) ^ 4)⁻¹
      = ∑ p ∈ S1, ((|(p.1 : ℝ) + φ|) ^ 4)⁻¹ := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [max_eq_left (Finset.mem_filter.mp hp).2]
  have e2 : ∑ p ∈ S2.image Prod.swap, ((|(p.1 : ℝ) + ψ|) ^ 4)⁻¹
      = ∑ p ∈ S2, ((max |(p.1 : ℝ) + φ| |(p.2 : ℝ) + ψ|) ^ 4)⁻¹ := by
    rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
    apply Finset.sum_congr rfl
    intro p hp
    have := not_le.mp (Finset.mem_filter.mp hp).2
    rw [max_eq_right this.le]
    simp
  have r1 := region φ ψ S1 (fun p hp => by
      obtain ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp
      have := hS p hpS
      rwa [max_eq_left hp1] at this)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have r2 := region ψ φ (S2.image Prod.swap) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hqS, hq1⟩ := Finset.mem_filter.mp hq
      have := hS q hqS
      rw [max_eq_right (not_le.mp hq1).le] at this
      simpa using this)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have := not_le.mp (Finset.mem_filter.mp hq).2
      simpa using this.le)
  rw [← e2] at *
  rw [e1]
  linarith

/-- The grid estimate at spacing `h`: for finitely many points `(h(i+φ), h(j+ψ))` with
sup-norm `t ≥ μ ≥ h > 0`, `∑ t⁻⁴ ≤ 18 h⁻² μ⁻²` (`ℤ`-indexed form). -/
theorem ksw_grid_inv_quartic (S : Finset (ℤ × ℤ)) (h φ ψ μ : ℝ) (hh : 0 < h) (hμ : h ≤ μ)
    (hS : ∀ p ∈ S, μ ≤ max |h * ((p.1 : ℝ) + φ)| |h * ((p.2 : ℝ) + ψ)|) :
    ∑ p ∈ S, ((max |h * ((p.1 : ℝ) + φ)| |h * ((p.2 : ℝ) + ψ)|) ^ 4)⁻¹
      ≤ 18 * (h ^ 2)⁻¹ * (μ ^ 2)⁻¹ := by
  have hν : 1 ≤ μ / h := by rw [le_div_iff₀ hh]; linarith
  have hS' : ∀ p ∈ S, μ / h ≤ max |(p.1 : ℝ) + φ| |(p.2 : ℝ) + ψ| := by
    intro p hp
    have := hS p hp
    rw [div_le_iff₀ hh]
    rw [abs_mul, abs_mul, abs_of_pos hh, ← mul_max_of_nonneg _ _ hh.le] at this
    linarith
  have key := ksw_grid_inv_quartic_int S φ ψ (μ / h) hν hS'
  have e : ∀ p ∈ S, ((max |h * ((p.1 : ℝ) + φ)| |h * ((p.2 : ℝ) + ψ)|) ^ 4)⁻¹
      = (h ^ 4)⁻¹ * ((max |(p.1 : ℝ) + φ| |(p.2 : ℝ) + ψ|) ^ 4)⁻¹ := by
    intro p _
    rw [abs_mul, abs_mul, abs_of_pos hh, ← mul_max_of_nonneg _ _ hh.le, mul_pow, mul_inv]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  calc (h ^ 4)⁻¹ * ∑ p ∈ S, ((max |(p.1 : ℝ) + φ| |(p.2 : ℝ) + ψ|) ^ 4)⁻¹
      ≤ (h ^ 4)⁻¹ * (18 * ((μ / h) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 18 * (h ^ 2)⁻¹ * (μ ^ 2)⁻¹ := by
        have : 0 < μ := lt_of_lt_of_le hh hμ
        field_simp

/-- Point-set form: `S` any finite set of points of `ℝ × ℝ` of the form `(h(i+φ), h(j+ψ))`,
`i, j ∈ ℤ`, with sup-norm at least `μ ≥ h > 0`. -/
theorem ksw_grid_inv_quartic_points (S : Finset (ℝ × ℝ)) (h φ ψ μ : ℝ) (hh : 0 < h) (hμ : h ≤ μ)
    (hgrid : ∀ p ∈ S, ∃ i j : ℤ, p = (h * ((i : ℝ) + φ), h * ((j : ℝ) + ψ)))
    (hS : ∀ p ∈ S, μ ≤ max |p.1| |p.2|) :
    ∑ p ∈ S, ((max |p.1| |p.2|) ^ 4)⁻¹ ≤ 18 * (h ^ 2)⁻¹ * (μ ^ 2)⁻¹ := by
  classical
  choose! I J hIJ using hgrid
  have hinj : Set.InjOn (fun p : ℝ × ℝ => (I p, J p)) (S : Set (ℝ × ℝ)) := by
    intro p hp q hq hpq
    have h1 := hIJ p hp
    have h2 := hIJ q hq
    have := Prod.mk.inj hpq
    rw [h1, h2, this.1, this.2]
  have := ksw_grid_inv_quartic (S.image (fun p => (I p, J p))) h φ ψ μ hh hμ (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have := hS p hp
    rw [hIJ p hp] at this
    simpa using this)
  rw [Finset.sum_image hinj] at this
  refine le_trans (le_of_eq ?_) this
  apply Finset.sum_congr rfl
  intro p hp
  conv_lhs => rw [hIJ p hp]

end

end TiltedIsing.KSWDraft


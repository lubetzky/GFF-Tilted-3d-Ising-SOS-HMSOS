-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceModeCount
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourcePowerBound
import Mathlib.Tactic

/-! # Dyadic estimates for constant-source multipliers -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Splitting the fourth-power tail at half the threshold bounds the upper
half by the number of entries exceeding the half-threshold. -/
theorem referenceLattice_fourth_tail_half {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (ε : ℝ) (hε : 0 ≤ ε) :
    (∑ i ∈ s.filter (fun i => f i ≤ ε), f i ^ 4) ≤
      (∑ i ∈ s.filter (fun i => f i ≤ ε / 2), f i ^ 4) +
        (s.filter (fun i => ε / 2 ≤ f i)).card * ε ^ 4 := by
  classical
  let lo := s.filter (fun i => f i ≤ ε / 2)
  let hi := (s.filter (fun i => f i ≤ ε)).filter (fun i => ¬ f i ≤ ε / 2)
  have hsplit : s.filter (fun i => f i ≤ ε) = lo ∪ hi := by
    ext i
    simp only [lo, hi, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hs, he⟩
      by_cases h : f i ≤ ε / 2
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨⟨hs, he⟩, h⟩
    · rintro (⟨hs, h⟩ | ⟨⟨hs, he⟩, h⟩)
      · exact ⟨hs, le_trans h (by linarith)⟩
      · exact ⟨hs, he⟩
  have hd : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hsplit, Finset.sum_union hd]
  gcongr
  calc
    ∑ i ∈ hi, f i ^ 4 ≤ ∑ _i ∈ hi, ε ^ 4 := by
      apply Finset.sum_le_sum
      intro i hi'
      have hh := Finset.mem_filter.mp (Finset.mem_filter.mp hi').1
      exact pow_le_pow_left₀ (hf i hh.1) hh.2 4
    _ = (hi.card : ℝ) * ε ^ 4 := by simp
    _ ≤ ((s.filter (fun i => ε / 2 ≤ f i)).card : ℝ) * ε ^ 4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro i hi'
      have hh := Finset.mem_filter.mp hi'
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh.1).1, le_of_lt (lt_of_not_ge hh.2)⟩

/-- A dyadic step for the small-multiplier fourth-power tail, uniform in
shape and cutoff. -/
theorem referenceLattice_compact_fourth_tail_half
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (ε : ℝ), 0 < ε →
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ ε),
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4) ≤
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ ε / 2),
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4) +
      C * (4 * ε ^ 2 + ε ^ 4) := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_largeMultiplier_count χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK hB N ω ε hε
  let f : ReferenceLatticeRetainedMode χ B hB N → ℝ := fun k =>
    ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖
  have hh := referenceLattice_fourth_tail_half Finset.univ f (by intros; dsimp [f]; positivity) ε hε.le
  have hcount := hc B hBK hB N ω (ε / 2) (by positivity)
  change ((Finset.univ.filter (fun k => ε / 2 ≤ f k)).card : ℝ) ≤ _ at hcount
  have heq : (ε / 2)⁻¹ ^ 2 * ε ^ 4 = 4 * ε ^ 2 := by
    field_simp
    <;> ring
  calc
    _ ≤ _ + ((Finset.univ.filter (fun k => ε / 2 ≤ f k)).card : ℝ) * ε ^ 4 := hh
    _ ≤ _ + (C * ((ε / 2)⁻¹ ^ 2 + 1)) * ε ^ 4 := by
      gcongr
    _ = _ := by
      have ht : C * ((ε / 2)⁻¹ ^ 2 + 1) * ε ^ 4 =
          C * (4 * ε ^ 2 + ε ^ 4) := by
        calc
          _ = C * ((ε / 2)⁻¹ ^ 2 * ε ^ 4 + ε ^ 4) := by ring
          _ = _ := by rw [heq]
      simpa only [f] using congrArg (fun x =>
        (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
          ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ ε / 2),
          ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4) + x) ht

/-- Iterating a dyadic tail recurrence upgrades a linear small-threshold
bound to a quadratic one. -/
theorem referenceLattice_dyadic_tail_bound (F : ℝ → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hnon : ∀ x, 0 ≤ x → 0 ≤ F x)
    (hsmall : ∀ x, 0 ≤ x → F x ≤ A * x)
    (hstep : ∀ x, 0 < x → F x ≤ F (x / 2) + C * (4 * x ^ 2 + x ^ 4))
    (x : ℝ) (hx : 0 < x) : F x ≤ C * (8 * x ^ 2 + 2 * x ^ 4) := by
  let d : ℝ → ℝ := fun y => C * (8 * y ^ 2 + 2 * y ^ 4)
  have hiter (n : ℕ) : ∀ y : ℝ, 0 < y →
      F y ≤ F (y * (1 / 2 : ℝ) ^ n) + d y - d (y * (1 / 2 : ℝ) ^ n) := by
    induction n with
    | zero => intro y hy; simp
    | succ n ih =>
      intro y hy
      have hs := hstep y hy
      have hi := ih (y / 2) (by positivity)
      have hid : (y / 2) * (1 / 2 : ℝ) ^ n = y * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; ring
      rw [hid] at hi
      have hd : C * (4 * y ^ 2 + y ^ 4) ≤ d y - d (y / 2) := by
        dsimp [d]
        have := mul_nonneg hC (sq_nonneg (y ^ 2))
        nlinarith
      linarith
  have ht : Filter.Tendsto (fun n : ℕ => x * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul x
  have hf : Filter.Tendsto (fun n : ℕ => F (x * (1 / 2 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun n => hnon _ (by positivity))
      (fun n => hsmall _ (by positivity))
    simpa using ht.const_mul A
  have hd : Filter.Tendsto (fun n : ℕ => d (x * (1 / 2 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    dsimp [d]
    simpa using ((ht.pow 2).const_mul 8 |>.add ((ht.pow 4).const_mul 2)).const_mul C
  have hlim := (hf.add_const (d x)).sub hd
  have hb : F x ≤ 0 + d x - 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall (fun n => hiter n x hx))
  simpa [d] using hb

/-- The fourth-power trace below a multiplier threshold is uniformly
quadratic in that threshold over a compact family of shapes. -/
theorem referenceLattice_compact_smallMultiplier_fourth_quadratic_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (ε : ℝ), 0 ≤ ε →
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ ε),
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4) ≤ D * ε ^ 2 := by
  obtain ⟨A, hA, ha⟩ := referenceLattice_compact_smallMultiplier_fourth_bound χ K hK hdet
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_fourth_tail_half χ K hK hdet
  obtain ⟨Q, hQ, hq⟩ := referenceLattice_compact_fourth_trace_bound χ K hK hdet
  refine ⟨max (10 * C) Q, by positivity, ?_⟩
  intro B hBK hB N ω ε hε
  let F : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ t),
      ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4
  change F ε ≤ max (10 * C) Q * ε ^ 2
  by_cases he : ε = 0
  · subst ε
    have := ha B hBK hB N ω 0 (by norm_num)
    dsimp [F] at *
    simpa using this
  · have hp : 0 < ε := lt_of_le_of_ne hε (Ne.symm he)
    by_cases hsmall : ε ≤ 1
    · have hb := referenceLattice_dyadic_tail_bound F A C hA hC.le
        (by intro x hx; dsimp [F]; positivity) (ha B hBK hB N ω)
        (hc B hBK hB N ω) ε hp
      have h2 : ε ^ 2 ≤ 1 := by nlinarith
      have hpow : ε ^ 4 ≤ ε ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr h2)]
      have hm : 10 * C ≤ max (10 * C) Q := le_max_left _ _
      nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hpow),
        mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg ε)]
    · have hbig : 1 ≤ ε ^ 2 := by nlinarith
      have hfull : F ε ≤ Q := by
        calc
          _ ≤ ∑ k : ReferenceLatticeRetainedMode χ B hB N,
              ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4 := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                intros; positivity
          _ ≤ Q := hq B hBK hB N ω
      have hm : Q ≤ max (10 * C) Q := le_max_right _ _
      nlinarith [mul_nonneg hQ (sub_nonneg.mpr hbig),
        mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg ε)]

end TiltedIsing.Impl.RG

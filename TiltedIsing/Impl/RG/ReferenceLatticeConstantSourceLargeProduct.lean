-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceRemainder
import Mathlib.Tactic

/-! # Large-multiplier determinant product -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A finite paired product is controlled by the sum of multiplier norms.
This estimate is useful on the large-multiplier subset, where its first-power
sum is finite with a uniform quadratic bound. -/
theorem referenceLattice_pairedProduct_norm_le_exp_sum_norm
    {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∏ i ∈ s, (1 - (a i) ^ 2)‖ ≤
      Real.exp (2 * ∑ i ∈ s, ‖a i‖) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ i ∈ s, (1 + ‖a i‖) ^ 2 := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i hi
      calc
        ‖1 - a i ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖a i ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖a i‖ ^ 2 := by simp [norm_pow]
        _ ≤ (1 + ‖a i‖) ^ 2 := by nlinarith [norm_nonneg (a i)]
    _ = (∏ i ∈ s, (1 + ‖a i‖)) ^ 2 := by rw [Finset.prod_pow]
    _ ≤ (Real.exp (∑ i ∈ s, ‖a i‖)) ^ 2 := by
      gcongr
      exact Real.prod_one_add_le_exp_sum s (fun i => norm_nonneg (a i))
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1

/-- Propagator multipliers on a compact family of shapes have a common
upper bound, independent of the ultraviolet cutoff. -/
theorem referenceLattice_compact_multiplier_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (k : ReferenceLatticeRetainedMode χ B hB N),
      ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ M := by
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_momentum_gap K hK hdet
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro B hBK hB N ω k
  have hraw := referenceLatticeRawPropagatorMultiplier_norm_le_uncut χ B N ω k.1
  have hnorm : ‖referenceLatticeUncutMultiplier B ω k.1‖ =
      (momentumNorm (referenceLatticeModeMomentum B k.1))⁻¹ := by
    rw [referenceLatticeUncutMultiplier, norm_inv, referenceLatticeDiracDispersion_norm,
      referenceLatticeTorusMomentum_eq_physicalModeMomentum, referenceLattice_complexCoordinate_norm]
  change ‖referenceLatticeRawPropagatorMultiplier χ B N ω k.1‖ ≤ _
  exact (hraw.trans_eq hnorm).trans (inv_le_inv₀ (lt_of_lt_of_le hc (hgap B hBK k.1)) hc |>.2 (hgap B hBK k.1))

/-- The multiplier distribution has a uniform weak-square bound at every
positive threshold. The compact momentum gap removes the additive constant in
the low-momentum counting estimate. -/
theorem referenceLattice_compact_largeMultiplier_weakSquare
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (ε : ℝ), 0 < ε →
      ((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ε ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖)).card : ℝ) ≤
          C * ε⁻¹ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_largeMultiplier_count χ K hK hdet
  obtain ⟨M, hM, hm⟩ := referenceLattice_compact_multiplier_bound χ K hK hdet
  refine ⟨C * (1 + M ^ 2), by positivity, ?_⟩
  intro B hBK hB N ω ε hε
  by_cases he : ε ≤ M
  · have he' : 1 ≤ M * ε⁻¹ := by
      apply (le_mul_inv_iff₀ hε).2
      simpa using he
    have he2 : 1 ≤ M ^ 2 * ε⁻¹ ^ 2 := by nlinarith [sq_nonneg (M * ε⁻¹ - 1)]
    have hb := hc B hBK hB N ω ε hε
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr he2)]
  · have hempty : (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ε ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro k _ hk
      exact he (hk.trans (hm B hBK hB N ω k))
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- Split a first-power upper tail at twice its threshold. -/
theorem referenceLattice_first_tail_double {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ i ∈ s.filter (fun i => t ≤ f i), f i) ≤
      (∑ i ∈ s.filter (fun i => 2 * t ≤ f i), f i) +
        (s.filter (fun i => t ≤ f i)).card * (2 * t) := by
  let hi := s.filter (fun i => 2 * t ≤ f i)
  let lo := (s.filter (fun i => t ≤ f i)).filter (fun i => ¬ 2 * t ≤ f i)
  have hsplit : s.filter (fun i => t ≤ f i) = hi ∪ lo := by
    ext i
    simp only [hi, lo, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hs, hf⟩
      by_cases h : 2 * t ≤ f i
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨⟨hs, hf⟩, h⟩
    · rintro (⟨hs, hf⟩ | ⟨⟨hs, hf⟩, _⟩)
      · exact ⟨hs, by linarith⟩
      · exact ⟨hs, hf⟩
  have hd : Disjoint hi lo := by
    apply Finset.disjoint_left.mpr
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  conv_lhs => rw [hsplit, Finset.sum_union hd]
  gcongr
  calc
    ∑ i ∈ lo, f i ≤ ∑ _i ∈ lo, (2 * t) := by
      apply Finset.sum_le_sum
      intro i hi'
      exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi').2)
    _ = (lo.card : ℝ) * (2 * t) := by simp
    _ ≤ ((s.filter (fun i => t ≤ f i)).card : ℝ) * (2 * t) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))

/-- The first-power multiplier tail satisfies a shape-uniform dyadic
recurrence with a summable inverse-threshold error. -/
theorem referenceLattice_compact_first_tail_double
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (t : ℝ), 0 < t →
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        t ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖),
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖) ≤
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        2 * t ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖),
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖) + C * t⁻¹ := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_largeMultiplier_weakSquare χ K hK hdet
  refine ⟨2 * C, by positivity, ?_⟩
  intro B hBK hB N ω t ht
  have hs := referenceLattice_first_tail_double Finset.univ
    (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖) t ht.le
  have hn := hc B hBK hB N ω t ht
  calc
    _ ≤ _ + ((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        t ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖)).card : ℝ) * (2 * t) := hs
    _ ≤ _ + (C * t⁻¹ ^ 2) * (2 * t) := by gcongr
    _ = _ := by field_simp

/-- Iterating an upper-tail recurrence whose error is inverse in the
threshold bounds the full tail, provided it eventually vanishes. -/
theorem referenceLattice_dyadic_first_tail_bound (F : ℝ → ℝ) (C M : ℝ)
    (hC : 0 ≤ C) (hzero : ∀ x, M < x → F x = 0)
    (hstep : ∀ x, 0 < x → F x ≤ F (2 * x) + C * x⁻¹)
    (t : ℝ) (ht : 0 < t) : F t ≤ 2 * C * t⁻¹ := by
  let d : ℝ → ℝ := fun x => 2 * C * x⁻¹
  have hiter (n : ℕ) : ∀ x : ℝ, 0 < x →
      F x ≤ F (x * (2 : ℝ) ^ n) + d x - d (x * (2 : ℝ) ^ n) := by
    induction n with
    | zero => intro x hx; simp
    | succ n ih =>
      intro x hx
      have hs := hstep x hx
      have hi := ih (2 * x) (by positivity)
      have he : (2 * x) * (2 : ℝ) ^ n = x * (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; ring
      rw [he] at hi
      have hd : C * x⁻¹ = d x - d (2 * x) := by
        dsimp [d]
        rw [mul_inv_rev]
        ring
      linarith
  have htend : Filter.Tendsto (fun n : ℕ => t * (2 : ℝ) ^ n)
      Filter.atTop Filter.atTop := by
    simpa [mul_comm] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).atTop_mul_const ht
  obtain ⟨n, hn⟩ := (Filter.eventually_atTop.mp (htend.eventually_gt_atTop M))
  have hz : F (t * (2 : ℝ) ^ n) = 0 := hzero _ (hn n le_rfl)
  have h := hiter n t ht
  rw [hz] at h
  have hnon : 0 ≤ d (t * (2 : ℝ) ^ n) := by dsimp [d]; positivity
  dsimp [d] at h
  dsimp [d] at hnon
  linarith

/-- The first-power sum above a positive multiplier threshold is bounded by
its reciprocal, uniformly in compact shapes and ultraviolet cutoff. -/
theorem referenceLattice_compact_largeMultiplier_first_sum
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (t : ℝ), 0 < t →
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        t ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖),
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖) ≤ C * t⁻¹ := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_first_tail_double χ K hK hdet
  obtain ⟨M, hM, hm⟩ := referenceLattice_compact_multiplier_bound χ K hK hdet
  refine ⟨2 * C, by positivity, ?_⟩
  intro B hBK hB N ω t ht
  let F : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      x ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖),
      ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖
  change F t ≤ 2 * C * t⁻¹
  apply referenceLattice_dyadic_first_tail_bound F C M hC.le _ (hc B hBK hB N ω) t ht
  intro x hx
  dsimp [F]
  have he : (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      x ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro k _ hk
    exact (not_le_of_gt hx) (hk.trans (hm B hBK hB N ω k))
  rw [he]
  simp

/-- The first-power sum over multipliers scaled above one grows at most
quadratically in the source, uniformly over compact shapes. -/
theorem referenceLattice_compact_scaled_largeMultiplier_first_sum
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (z : ℂ),
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        1 ≤ ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖),
        ‖z * referenceLatticePropagatorMultiplier χ B hB N ω k‖) ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_largeMultiplier_first_sum χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK hB N ω z
  by_cases hz : ‖z‖ = 0
  · have hz' : z = 0 := norm_eq_zero.mp hz
    subst z
    simp
  · have hp : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    have he : (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        1 ≤ ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖)) =
        Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
          ‖z‖⁻¹ ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := (div_le_iff₀ hp : 1 / ‖z‖ ≤
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ↔
        1 ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ * ‖z‖)
      simpa only [one_div, mul_comm] using h.symm
    rw [he]
    simp only [norm_mul, ← Finset.mul_sum]
    have hb := hc B hBK hB N ω ‖z‖⁻¹ (inv_pos.mpr hp)
    rw [inv_inv] at hb
    calc
      _ ≤ ‖z‖ * (C * ‖z‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg z)
      _ = _ := by ring

/-- The paired determinant product over scaled multipliers above one has a
quadratic exponential bound uniform in compact shapes and ultraviolet cutoff. -/
theorem referenceLattice_compact_largeMultiplier_product_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (z : ℂ),
      ‖∏ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        1 ≤ ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖),
        (1 - (z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2)‖ ≤
        Real.exp (C * ‖z‖ ^ 2) := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_scaled_largeMultiplier_first_sum χ K hK hdet
  refine ⟨2 * C, by positivity, ?_⟩
  intro B hBK hB N ω z
  apply (referenceLattice_pairedProduct_norm_le_exp_sum_norm _ _).trans
  apply Real.exp_le_exp.mpr
  have h := hc B hBK hB N ω z
  linarith

end TiltedIsing.Impl.RG

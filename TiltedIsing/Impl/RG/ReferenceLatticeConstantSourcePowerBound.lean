-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceFourthBound
import TiltedIsing.Impl.RG.ReferenceDensityZeroTransferTraceLimits

/-! # Uniform higher power traces for constant-source determinants -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Every power strictly above two has a uniform trace bound on compact
families of invertible period matrices. -/
theorem referenceLattice_compact_power_trace_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (p : ℕ) (hp : 2 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool),
      (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ p) ≤ A := by
  have hc : Continuous (fun B : Matrix (Fin 2) (Fin 2) ℝ =>
      referenceLatticeUnitComparison B) := by
    unfold referenceLatticeUnitComparison referenceLatticeEntrySum
    fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.continuousOn
  let E : ℝ := max M 1
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let T : Bool → ℝ := fun ω => ∑' k : ℤ × ℤ,
    ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖⁻¹ ^ p
  have hT (ω : Bool) : 0 ≤ T ω := tsum_nonneg (fun _ => by positivity)
  refine ⟨E ^ p * (T false + T true), by positivity, ?_⟩
  intro B hBK hB N ω
  have hcomp : referenceLatticeUnitComparison B ≤ E :=
    (hM ⟨B, hBK, rfl⟩).trans (le_max_left _ _)
  let f : ℤ × ℤ → ℝ := fun k =>
    ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖⁻¹ ^ p
  have hf : Summable f := referenceDensityUnitTrace_summable ω hp
  have hfnon (k : ℤ × ℤ) : 0 ≤ f k := by dsimp [f]; positivity
  have hpoint (k : ReferenceLatticeRetainedMode χ B hB N) :
      ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ p ≤ E ^ p * f k.1 := by
    have hraw := referenceLatticeRawPropagatorMultiplier_norm_le_uncut χ B N ω k.1
    have hunit := referenceLatticeUncutMultiplier_norm_le_unit B hB ω k.1
    have hb : ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤
        E * ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k.1)‖⁻¹ := by
      change ‖referenceLatticeRawPropagatorMultiplier χ B N ω k.1‖ ≤ _
      exact hraw.trans (hunit.trans (mul_le_mul_of_nonneg_right hcomp (by positivity)))
    have hh := pow_le_pow_left₀ (norm_nonneg _) hb p
    simpa only [mul_pow, f] using hh
  calc
    _ ≤ ∑ k : ReferenceLatticeRetainedMode χ B hB N, E ^ p * f k.1 :=
      Finset.sum_le_sum (fun k _ => hpoint k)
    _ = E ^ p * ∑ k : ReferenceLatticeRetainedMode χ B hB N, f k.1 := by
      rw [Finset.mul_sum]
    _ ≤ E ^ p * T ω := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs : (∑' k : ReferenceLatticeRetainedMode χ B hB N, f k.1) ≤ ∑' k, f k :=
        hf.tsum_subtype_le f (referenceLatticeRetainedModeSet χ B N) hfnon
      simpa only [tsum_fintype, T, f] using hs
    _ ≤ E ^ p * (T false + T true) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      cases ω <;> linarith [hT false, hT true]

/-- The fourth-power contribution of multipliers at most ε is bounded
uniformly by a constant times ε. -/
theorem referenceLattice_compact_smallMultiplier_fourth_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (ε : ℝ), 0 ≤ ε →
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ ε),
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4) ≤ A * ε := by
  obtain ⟨A, hA, hbound⟩ := referenceLattice_compact_power_trace_bound χ K hK hdet 3 (by norm_num)
  refine ⟨A, hA, ?_⟩
  intro B hBK hB N ω ε hε
  let f : ReferenceLatticeRetainedMode χ B hB N → ℝ :=
    fun k => ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖
  let s := Finset.univ.filter (fun k => f k ≤ ε)
  change (∑ k ∈ s, f k ^ 4) ≤ A * ε
  calc
    _ ≤ ∑ k ∈ s, ε * f k ^ 3 := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : f k ≤ ε := (Finset.mem_filter.mp hk).2
      have hn : 0 ≤ f k ^ 3 := by dsimp [f]; positivity
      nlinarith [mul_le_mul_of_nonneg_right hk' hn]
    _ = ε * ∑ k ∈ s, f k ^ 3 := by rw [Finset.mul_sum]
    _ ≤ ε * A := by
      apply mul_le_mul_of_nonneg_left _ hε
      calc
        _ ≤ ∑ k, f k ^ 3 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ s) (by intros; dsimp [f]; positivity)
        _ ≤ A := hbound B hBK hB N ω
    _ = A * ε := mul_comm _ _

end TiltedIsing.Impl.RG

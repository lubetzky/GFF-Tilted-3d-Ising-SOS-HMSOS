-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceCompactTraceBound
public import TiltedIsing.Impl.RG.ReferenceLatticeBubble
import TiltedIsing.Impl.RG.ReferenceDensityZeroTransferTraceLimits
import Mathlib.Tactic

/-! # Uniform fourth-power trace bound on compact shape families -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The fourth power of the cutoff propagator has a shape-uniform trace bound
on every compact family of invertible period matrices. -/
theorem referenceLattice_compact_fourth_trace_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool),
      (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4) ≤ A := by
  have hc : Continuous (fun B : Matrix (Fin 2) (Fin 2) ℝ =>
      referenceLatticeUnitComparison B) := by
    unfold referenceLatticeUnitComparison referenceLatticeEntrySum
    fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.continuousOn
  let E : ℝ := max M 1
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let T : Bool → ℝ := fun ω => ∑' k : ℤ × ℤ,
    ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖⁻¹ ^ 4
  have hT (ω : Bool) : 0 ≤ T ω := tsum_nonneg (fun _ => by positivity)
  refine ⟨E ^ 4 * (T false + T true), by positivity, ?_⟩
  intro B hBK hB N ω
  have hcomp : referenceLatticeUnitComparison B ≤ E :=
    (hM ⟨B, hBK, rfl⟩).trans (le_max_left _ _)
  let f : ℤ × ℤ → ℝ := fun k =>
    ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖⁻¹ ^ 4
  have hf : Summable f := referenceDensityUnitTrace_summable ω (by norm_num)
  have hfnon (k : ℤ × ℤ) : 0 ≤ f k := by dsimp [f]; positivity
  have hpoint (k : ReferenceLatticeRetainedMode χ B hB N) :
      ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4 ≤ E ^ 4 * f k.1 := by
    have hraw := referenceLatticeRawPropagatorMultiplier_norm_le_uncut χ B N ω k.1
    have hunit := referenceLatticeUncutMultiplier_norm_le_unit B hB ω k.1
    have hb : ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤
        E * ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k.1)‖⁻¹ := by
      change ‖referenceLatticeRawPropagatorMultiplier χ B N ω k.1‖ ≤ _
      exact hraw.trans (hunit.trans (mul_le_mul_of_nonneg_right hcomp (by positivity)))
    have hp := pow_le_pow_left₀ (norm_nonneg _) hb 4
    simpa only [mul_pow, f] using hp
  calc
    _ ≤ ∑ k : ReferenceLatticeRetainedMode χ B hB N, E ^ 4 * f k.1 :=
      Finset.sum_le_sum (fun k _ => hpoint k)
    _ = E ^ 4 * ∑ k : ReferenceLatticeRetainedMode χ B hB N, f k.1 := by
      rw [Finset.mul_sum]
    _ ≤ E ^ 4 * T ω := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs : (∑' k : ReferenceLatticeRetainedMode χ B hB N, f k.1) ≤ ∑' k, f k :=
        hf.tsum_subtype_le f (referenceLatticeRetainedModeSet χ B N) hfnon
      simpa only [tsum_fintype, T, f] using hs
    _ ≤ E ^ 4 * (T false + T true) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      cases ω <;> linarith [hT false, hT true]

/-- On each fixed disc, the constant-source factor has a quadratic exponential
bound common to the compact unit-volume shape family and all cutoffs. -/
theorem referenceLatticeConstantSourceFactor_compact_disc_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ),
      ‖z‖ ≤ R →
      ‖referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z‖ ^ 4 ≤
        Real.exp (C * ‖z‖ ^ 2) := by
  obtain ⟨A, hA, hf⟩ := referenceLattice_compact_fourth_trace_bound χ K hK hdet
  exact referenceLatticeConstantSourceFactor_disc_bound_of_fourth χ K hK hdet hvol A hA hf R hR

end TiltedIsing.Impl.RG

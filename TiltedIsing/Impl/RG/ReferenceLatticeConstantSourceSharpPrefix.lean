-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSharpTrace
import Mathlib.Tactic

/-! # Bounds for radial prefixes with arbitrary boundary ties -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A radial prefix may include any subset of the modes on its boundary;
its uncut quadratic trace remains uniformly bounded. -/
theorem referenceLattice_compact_sharp_prefix_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (ω : Bool)
      (R : ℝ), 1 ≤ R → ∀ t : Finset (ℤ × ℤ),
      (∀ k ∈ t, momentumNorm (referenceLatticeModeMomentum B k) ≤ R) →
      (∀ k, momentumNorm (referenceLatticeModeMomentum B k) < R → k ∈ t) →
      ‖∑ k ∈ t, referenceLatticeUncutMultiplier B ω k ^ 2‖ ≤ C := by
  classical
  obtain ⟨A, hA, ha⟩ := referenceLattice_compact_sharp_trace_bound χ K hK hdet hvol
  obtain ⟨D, hD, hd⟩ := referenceLattice_compact_uncut_annulus_bound K hK hdet
  obtain ⟨E, hE, he⟩ := referenceLattice_compact_dilated_shiftedBall_count K hK hdet
  refine ⟨A + D, by positivity, ?_⟩
  intro B hBK hB ω R hR t ht hin
  have hf := (he B hBK 1 (by norm_num) R (by linarith)).1
  simp only [one_smul] at hf
  let d := hf.toFinset
  have hmem (k : ℤ × ℤ) : k ∈ d ↔ momentumNorm (referenceLatticeModeMomentum B k) ≤ R := by
    exact hf.mem_toFinset
  have hsub : t ⊆ d := by
    intro k hk
    exact (hmem k).2 (ht k hk)
  have hann : ∀ k ∈ d \ t, R ≤ momentumNorm (referenceLatticeModeMomentum B k) ∧
      momentumNorm (referenceLatticeModeMomentum B k) ≤ 4 * R := by
    intro k hk
    have hk' := Finset.mem_sdiff.mp hk
    have hn := (hmem k).1 hk'.1
    constructor
    · by_contra h
      exact hk'.2 (hin k (lt_of_not_ge h))
    · linarith
  have hboundary := hd B hBK hB ω R hR (d \ t) hann
  have hsharp := ha B hBK hB ω R hR d hmem
  have hdiff : ‖∑ k ∈ d \ t, referenceLatticeUncutMultiplier B ω k ^ 2‖ ≤ D := by
    apply (norm_sum_le _ _).trans
    simpa only [norm_pow] using hboundary
  have heq : (∑ k ∈ t, referenceLatticeUncutMultiplier B ω k ^ 2) =
      (∑ k ∈ d, referenceLatticeUncutMultiplier B ω k ^ 2) -
        ∑ k ∈ d \ t, referenceLatticeUncutMultiplier B ω k ^ 2 := by
    have h := Finset.sum_sdiff hsub (f := fun k => referenceLatticeUncutMultiplier B ω k ^ 2)
    linear_combination h
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add hsharp hdiff)

/-- The absolute quadratic mass of any subset of the unit momentum disk is
bounded uniformly over a compact lattice family. -/
theorem referenceLattice_compact_unit_disk_absolute_bound
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (ω : Bool) (t : Finset (ℤ × ℤ)),
      (∀ k ∈ t, momentumNorm (referenceLatticeModeMomentum B k) ≤ 1) →
      (∑ k ∈ t, ‖referenceLatticeUncutMultiplier B ω k‖ ^ 2) ≤ C := by
  classical
  obtain ⟨E, hE, he⟩ := referenceLattice_compact_dilated_shiftedBall_count K hK hdet
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_momentum_gap K hK hdet
  refine ⟨2 * E * c⁻¹ ^ 2, by positivity, ?_⟩
  intro B hBK ω t ht
  have hb := he B hBK 1 (by norm_num) 1 (by norm_num)
  simp only [one_smul, one_mul, one_pow] at hb
  have hsub : t ⊆ hb.1.toFinset := by
    intro k hk
    exact hb.1.mem_toFinset.mpr (ht k hk)
  have hcard : (t.card : ℝ) ≤ 2 * E := by
    calc
      _ ≤ (hb.1.toFinset.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (referenceLatticeShiftedBall B 1).ncard := by
        rw [← Set.ncard_eq_toFinset_card _ hb.1]
      _ ≤ _ := by nlinarith [hb.2]
  have hp (k : ℤ × ℤ) : ‖referenceLatticeUncutMultiplier B ω k‖ ^ 2 ≤ c⁻¹ ^ 2 := by
    have hn : ‖referenceLatticeUncutMultiplier B ω k‖ =
        (momentumNorm (referenceLatticeModeMomentum B k))⁻¹ := by
      rw [referenceLatticeUncutMultiplier, norm_inv, referenceLatticeDiracDispersion_norm,
        referenceLatticeTorusMomentum_eq_physicalModeMomentum, referenceLattice_complexCoordinate_norm]
    rw [hn]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (le_trans hc.le (hgap B hBK k)))
      ((inv_le_inv₀ (lt_of_lt_of_le hc (hgap B hBK k)) hc).2 (hgap B hBK k)) 2
  calc
    _ ≤ ∑ _k ∈ t, c⁻¹ ^ 2 := Finset.sum_le_sum (fun k _ => hp k)
    _ = (t.card : ℝ) * c⁻¹ ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

/-- Uniform radial-prefix bound, including radii below one and arbitrary
choices among modes at the boundary. -/
theorem referenceLattice_compact_sharp_prefix_bound_all
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (ω : Bool)
      (R : ℝ) (t : Finset (ℤ × ℤ)),
      (∀ k ∈ t, momentumNorm (referenceLatticeModeMomentum B k) ≤ R) →
      (∀ k, momentumNorm (referenceLatticeModeMomentum B k) < R → k ∈ t) →
      ‖∑ k ∈ t, referenceLatticeUncutMultiplier B ω k ^ 2‖ ≤ C := by
  obtain ⟨A, hA, ha⟩ := referenceLattice_compact_sharp_prefix_bound χ K hK hdet hvol
  obtain ⟨D, hD, hd⟩ := referenceLattice_compact_unit_disk_absolute_bound K hK hdet
  refine ⟨A + D, by positivity, ?_⟩
  intro B hBK hB ω R t ht hin
  by_cases hR : 1 ≤ R
  · exact (ha B hBK hB ω R hR t ht hin).trans (by linarith)
  · have hb := hd B hBK ω t (fun k hk => le_trans (ht k hk) (le_of_lt (lt_of_not_ge hR)))
    exact (norm_sum_le _ _).trans (by simpa only [norm_pow] using hb.trans (by linarith))

end TiltedIsing.Impl.RG

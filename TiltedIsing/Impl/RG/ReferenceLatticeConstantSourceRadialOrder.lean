-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceFilteredAbel
import Mathlib.Tactic

/-! # Radial ordering of cutoff multipliers -/

public section

namespace TiltedIsing.Impl.RG

/-- The radial ultraviolet cutoff decreases with physical momentum radius. -/
theorem referenceLatticeCutoffMultiplier_antitone_radius
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ)
    (k l : ℤ × ℤ)
    (h : momentumNorm (referenceLatticeModeMomentum B k) ≤
      momentumNorm (referenceLatticeModeMomentum B l)) :
    referenceLatticeCutoffMultiplier χ B N l ≤ referenceLatticeCutoffMultiplier χ B N k := by
  have hs : 0 < (referenceDensityPhysicalCutoffScale N)⁻¹ := by
    apply inv_pos.mpr
    dsimp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale]
    positivity
  apply χ.chi_antitone
  change momentumNorm (((referenceDensityPhysicalCutoffScale N)⁻¹ *
      (referenceLatticeModeMomentum B k).1, (referenceDensityPhysicalCutoffScale N)⁻¹ *
      (referenceLatticeModeMomentum B k).2)) ≤
    momentumNorm (((referenceDensityPhysicalCutoffScale N)⁻¹ *
      (referenceLatticeModeMomentum B l).1, (referenceDensityPhysicalCutoffScale N)⁻¹ *
      (referenceLatticeModeMomentum B l).2))
  rw [momentumNorm_scale _ _ hs, momentumNorm_scale _ _ hs]
  exact mul_le_mul_of_nonneg_left h hs.le

/-- The squared cutoff weights decrease with physical momentum radius. -/
theorem referenceLatticeCutoffMultiplier_sq_antitone_radius
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ)
    (k l : ℤ × ℤ)
    (h : momentumNorm (referenceLatticeModeMomentum B k) ≤
      momentumNorm (referenceLatticeModeMomentum B l)) :
    referenceLatticeCutoffMultiplier χ B N l ^ 2 ≤
      referenceLatticeCutoffMultiplier χ B N k ^ 2 := by
  exact pow_le_pow_left₀ (χ.chi_nonneg _)
    (referenceLatticeCutoffMultiplier_antitone_radius χ B N k l h) 2

/-- The retained modes contain every mode of smaller radius. -/
theorem referenceLatticeRetainedModeSet_downward_radius
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ)
    (k l : ℤ × ℤ)
    (h : momentumNorm (referenceLatticeModeMomentum B k) ≤
      momentumNorm (referenceLatticeModeMomentum B l))
    (hl : l ∈ referenceLatticeRetainedModeSet χ B N) :
    k ∈ referenceLatticeRetainedModeSet χ B N := by
  have hm := referenceLatticeCutoffMultiplier_antitone_radius χ B N k l h
  have hn : 0 ≤ referenceLatticeCutoffMultiplier χ B N l := χ.chi_nonneg _
  change referenceLatticeCutoffMultiplier χ B N l ≠ 0 at hl
  change referenceLatticeCutoffMultiplier χ B N k ≠ 0
  have hp : 0 < referenceLatticeCutoffMultiplier χ B N l := lt_of_le_of_ne hn (Ne.symm hl)
  linarith

/-- The retained propagator magnitude decreases with momentum radius. -/
theorem referenceLatticePropagatorMultiplier_antitone_radius
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (k l : ReferenceLatticeRetainedMode χ B hB N)
    (h : momentumNorm (referenceLatticeModeMomentum B k.1) ≤
      momentumNorm (referenceLatticeModeMomentum B l.1)) :
    ‖referenceLatticePropagatorMultiplier χ B hB N ω l‖ ≤
      ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ := by
  obtain ⟨c, hc, hg⟩ := referenceLattice_compact_momentum_gap {B} isCompact_singleton
    (by simpa using hB)
  have hp (j : ℤ × ℤ) : 0 < momentumNorm (referenceLatticeModeMomentum B j) :=
    lt_of_lt_of_le hc (hg B (Set.mem_singleton B) j)
  have hn (j : ReferenceLatticeRetainedMode χ B hB N) :
      ‖referenceLatticePropagatorMultiplier χ B hB N ω j‖ =
        referenceLatticeCutoffMultiplier χ B N j.1 *
          (momentumNorm (referenceLatticeModeMomentum B j.1))⁻¹ := by
    change ‖(referenceLatticeCutoffMultiplier χ B N j.1 : ℂ) /
      referenceDensityDiracDispersion ω (referenceLatticeTorusMomentum B j.1)‖ = _
    have hcut : 0 ≤ referenceLatticeCutoffMultiplier χ B N j.1 := χ.chi_nonneg _
    rw [norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hcut,
      referenceLatticeDiracDispersion_norm, referenceLatticeTorusMomentum_eq_physicalModeMomentum,
      referenceLattice_complexCoordinate_norm, div_eq_mul_inv]
  rw [hn k, hn l]
  exact mul_le_mul
    (referenceLatticeCutoffMultiplier_antitone_radius χ B N k.1 l.1 h)
    ((inv_le_inv₀ (hp l.1) (hp k.1)).2 h)
    (inv_nonneg.mpr (hp l.1).le) (χ.chi_nonneg _)

/-- Modes with small source-weighted propagator form a radial upper set. -/
theorem referenceLattice_smallMultiplier_upward_radius
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ)
    (k l : ReferenceLatticeRetainedMode χ B hB N)
    (h : momentumNorm (referenceLatticeModeMomentum B k.1) ≤
      momentumNorm (referenceLatticeModeMomentum B l.1))
    (hk : ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1) :
    ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω l‖ ≤ 1 :=
  (mul_le_mul_of_nonneg_left
    (referenceLatticePropagatorMultiplier_antitone_radius χ B hB N ω k l h)
    (norm_nonneg z)).trans hk

/-- Every finite set of modes has a duplicate-free enumeration in nondecreasing
momentum radius; modes at the same radius may occur in either order. -/
theorem referenceLattice_modes_exist_radial_enumeration
    (B : Matrix (Fin 2) (Fin 2) ℝ) (s : Finset (ℤ × ℤ)) :
    ∃ l : List (ℤ × ℤ), l.Nodup ∧ l.toFinset = s ∧
      l.Pairwise (fun k j => momentumNorm (referenceLatticeModeMomentum B k) ≤
        momentumNorm (referenceLatticeModeMomentum B j)) := by
  classical
  let r : (ℤ × ℤ) → (ℤ × ℤ) → Bool := fun k j =>
    decide (momentumNorm (referenceLatticeModeMomentum B k) ≤
      momentumNorm (referenceLatticeModeMomentum B j))
  let l := s.toList.mergeSort r
  have hp : List.Perm l s.toList := List.mergeSort_perm _ _
  refine ⟨l, hp.nodup_iff.mpr (Finset.nodup_toList s), ?_, ?_⟩
  · apply Finset.ext
    intro k
    simpa using hp.mem_iff (a := k)
  · have ht : ∀ a b c, r a b → r b c → r a c := by
      intro a b c hab hbc
      simp only [r, decide_eq_true_eq] at *
      exact le_trans hab hbc
    have htotal : ∀ a b, r a b || r b a := by
      intro a b
      simp only [r, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    simpa [l, r] using List.pairwise_mergeSort ht htotal s.toList

end TiltedIsing.Impl.RG

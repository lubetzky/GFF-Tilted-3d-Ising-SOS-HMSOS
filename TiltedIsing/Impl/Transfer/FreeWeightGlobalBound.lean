-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.FreeWeightsLiquid
import Mathlib.Tactic

/-! # Distance to the two prescribed free zeros

The distance here is Euclidean, in the source momentum square. Compact-family uniformity
requires a further argument beyond the fixed-density estimate in this module.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG

/-- Euclidean distance to the two prescribed zeros in the momentum square, as in
the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. -/
noncomputable def freeZeroDistance (ρ : OpenDensitySimplex) (k : ℝ × ℝ) : ℝ :=
  min (momentumNorm (k - freeFermiMomentum ρ))
    (momentumNorm (k - (-freeFermiMomentum ρ)))

theorem freeZeroDistance_nonneg (ρ : OpenDensitySimplex) (k : ℝ × ℝ) :
    0 ≤ freeZeroDistance ρ k :=
  le_min (momentumNorm_nonneg _) (momentumNorm_nonneg _)

theorem continuous_freeZeroDistance (ρ : OpenDensitySimplex) :
    Continuous (freeZeroDistance ρ) := by
  unfold freeZeroDistance momentumNorm
  fun_prop

private theorem continuous_freeDispersion (ρ : OpenDensitySimplex) :
    Continuous (freeDispersion (freeWeights ρ)) := by
  unfold freeDispersion
  fun_prop

private theorem freeZeroDistance_eq_zero_of_zero (ρ : OpenDensitySimplex) (k : ℝ × ℝ)
    (hk : k ∈ momentumSquare) (hz : freeDispersion (freeWeights ρ) k = 0) :
    freeZeroDistance ρ k = 0 := by
  rcases (freeDispersion_zero_iff ρ k hk).mp hz with rfl | rfl
  · simp [freeZeroDistance, momentumNorm, Real.sqrt_nonneg]
  · simp [freeZeroDistance, momentumNorm, Real.sqrt_nonneg]

/-- At each fixed density the free dispersion is globally bounded below by the Euclidean
distance to its two zeros on the momentum square. The local estimate comes from the simple-zero theorem; the complement is compact and has no zeros. This is a helper toward
the compact-density uniform assertion in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. -/
theorem freeDispersion_global_lower_at_density (ρ : OpenDensitySimplex) :
    ∃ c : ℝ, 0 < c ∧ ∀ k ∈ momentumSquare,
      c * freeZeroDistance ρ k ≤ ‖freeDispersion (freeWeights ρ) k‖ := by
  obtain ⟨r, c, hr, hc, hlocal⟩ := freeDispersion_local_lower ρ
  have hcompact : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hnonempty : momentumSquare.Nonempty := ⟨0,
    ⟨⟨by simpa using Real.pi_pos.le, Real.pi_pos.le⟩,
      ⟨by simpa using Real.pi_pos.le, Real.pi_pos.le⟩⟩⟩
  obtain ⟨kmax, hkmax, hmax⟩ := hcompact.exists_isMaxOn hnonempty
    (continuous_freeZeroDistance ρ).continuousOn
  let D := freeZeroDistance ρ kmax
  have hD : 0 < D + 1 := by dsimp [D]; linarith [freeZeroDistance_nonneg ρ kmax]
  let K : Set (ℝ × ℝ) := momentumSquare ∩ {k | r ≤ freeZeroDistance ρ k}
  have hKcompact : IsCompact K := hcompact.inter_right
    (isClosed_le continuous_const (continuous_freeZeroDistance ρ))
  have hnear (k : ℝ × ℝ) (hd : freeZeroDistance ρ k < r) :
      c * freeZeroDistance ρ k ≤ ‖freeDispersion (freeWeights ρ) k‖ := by
    rcases le_total (momentumNorm (k - freeFermiMomentum ρ))
        (momentumNorm (k - (-freeFermiMomentum ρ))) with h | h
    · have heq : freeZeroDistance ρ k = momentumNorm (k - freeFermiMomentum ρ) :=
        min_eq_left h
      rw [heq] at hd ⊢
      have hl := hlocal (freeFermiMomentum ρ) (Or.inl rfl)
        (k - freeFermiMomentum ρ) hd
      simpa using hl
    · have heq : freeZeroDistance ρ k = momentumNorm (k - (-freeFermiMomentum ρ)) :=
        min_eq_right h
      rw [heq] at hd ⊢
      have hl := hlocal (-freeFermiMomentum ρ) (Or.inr rfl)
        (k - (-freeFermiMomentum ρ)) hd
      simpa using hl
  by_cases hK : K.Nonempty
  · obtain ⟨kmin, hkmin, hmin⟩ := hKcompact.exists_isMinOn hK
      (continuous_freeDispersion ρ).norm.continuousOn
    let a := ‖freeDispersion (freeWeights ρ) kmin‖
    have ha : 0 < a := by
      apply norm_pos_iff.mpr
      intro hz
      have hd := freeZeroDistance_eq_zero_of_zero ρ kmin hkmin.1 hz
      have he := hkmin.2
      change r ≤ freeZeroDistance ρ kmin at he
      linarith
    refine ⟨min c (a / (D + 1)), lt_min hc (div_pos ha hD), ?_⟩
    intro k hk
    by_cases hd : freeZeroDistance ρ k < r
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (freeZeroDistance_nonneg ρ k)).trans
        (hnear k hd)
    · have hkK : k ∈ K := ⟨hk, le_of_not_gt hd⟩
      have hmin' : a ≤ ‖freeDispersion (freeWeights ρ) k‖ := hmin hkK
      have hdmax : freeZeroDistance ρ k ≤ D + 1 := by
        have h := hmax hk
        change freeZeroDistance ρ k ≤ D at h
        linarith
      calc
        min c (a / (D + 1)) * freeZeroDistance ρ k ≤
            (a / (D + 1)) * freeZeroDistance ρ k :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (freeZeroDistance_nonneg ρ k)
        _ ≤ (a / (D + 1)) * (D + 1) :=
          mul_le_mul_of_nonneg_left hdmax (div_pos ha hD).le
        _ = a := div_mul_cancel₀ _ (ne_of_gt hD)
        _ ≤ _ := hmin'
  · refine ⟨c, hc, fun k hk => hnear k ?_⟩
    by_contra hd
    exact hK ⟨k, hk, le_of_not_gt hd⟩

end TiltedIsing.Impl.Transfer

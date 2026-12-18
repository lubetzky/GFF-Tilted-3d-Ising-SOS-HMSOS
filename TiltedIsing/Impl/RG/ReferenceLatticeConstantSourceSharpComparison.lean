-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceTraceComparison
import Mathlib.Tactic

/-! # Sharp and smooth radial quadratic traces -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The sharp disk trace and a smooth radial trace at a comparable scale differ
by a uniformly bounded amount over every compact family of lattices. -/
theorem referenceLattice_compact_sharp_smooth_trace_difference
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (ω : Bool)
      (R scale : ℝ), 1 ≤ R → R ≤ scale → scale ≤ 2 * R →
      ∀ s : Finset (ℤ × ℤ),
      ‖(∑ k ∈ s, (if momentumNorm (referenceLatticeModeMomentum B k) ≤ R
          then (1 : ℂ) else 0) * referenceLatticeUncutMultiplier B ω k ^ 2) -
        ∑ k ∈ s, ((χ.chi (scale⁻¹ • referenceLatticeModeMomentum B k)) ^ 2 : ℝ) *
          referenceLatticeUncutMultiplier B ω k ^ 2‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_trace_difference_le K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK hB ω R scale hR hRs hsR s
  have hs : 0 < scale := by linarith
  let t := s.filter (fun k => R ≤ momentumNorm (referenceLatticeModeMomentum B k) ∧
    momentumNorm (referenceLatticeModeMomentum B k) ≤ 4 * R)
  let u : ℤ × ℤ → ℂ := fun k => if momentumNorm (referenceLatticeModeMomentum B k) ≤ R then 1 else 0
  let v : ℤ × ℤ → ℂ := fun k => ((χ.chi (scale⁻¹ • referenceLatticeModeMomentum B k)) ^ 2 : ℝ)
  have hn (k : ℤ × ℤ) : momentumNorm (scale⁻¹ • referenceLatticeModeMomentum B k) =
      scale⁻¹ * momentumNorm (referenceLatticeModeMomentum B k) := by
    change momentumNorm (scale⁻¹ * (referenceLatticeModeMomentum B k).1,
      scale⁻¹ * (referenceLatticeModeMomentum B k).2) = _
    exact momentumNorm_scale (referenceLatticeModeMomentum B k) scale⁻¹ (inv_pos.mpr hs)
  apply hc B hBK hB ω R hR s t u v
  · intro k hk
    exact (Finset.mem_filter.mp hk).2
  · intro k hk hkt
    have hnot : ¬ (R ≤ momentumNorm (referenceLatticeModeMomentum B k) ∧
        momentumNorm (referenceLatticeModeMomentum B k) ≤ 4 * R) := by
      simpa [t, hk] using hkt
    by_cases hlo : momentumNorm (referenceLatticeModeMomentum B k) < R
    · have hsmall : momentumNorm (scale⁻¹ • referenceLatticeModeMomentum B k) ≤ 1 := by
        rw [hn]
        exact (inv_mul_le_iff₀ hs).2 (by linarith)
      simp [u, v, le_of_lt hlo, χ.chi_one _ hsmall]
    · have hlarge : 4 * R < momentumNorm (referenceLatticeModeMomentum B k) := by
        have := le_of_not_gt hlo
        by_contra hh
        exact hnot ⟨this, le_of_not_gt hh⟩
      have hbig : 2 ≤ momentumNorm (scale⁻¹ • referenceLatticeModeMomentum B k) := by
        rw [hn]
        exact (le_inv_mul_iff₀ hs).2 (by nlinarith)
      simp [u, v, not_le_of_gt (by linarith : R < momentumNorm (referenceLatticeModeMomentum B k)), χ.chi_zero _ hbig]
  · intro k hk hkt
    have ha := χ.chi_nonneg (scale⁻¹ • referenceLatticeModeMomentum B k)
    have hb := χ.chi_le_one (scale⁻¹ • referenceLatticeModeMomentum B k)
    have hsq : 0 ≤ χ.chi (scale⁻¹ • referenceLatticeModeMomentum B k) ^ 2 ∧
        χ.chi (scale⁻¹ • referenceLatticeModeMomentum B k) ^ 2 ≤ 1 := by
      constructor <;> nlinarith
    by_cases hkR : momentumNorm (referenceLatticeModeMomentum B k) ≤ R
    · simp only [u, v, if_pos hkR, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith [hsq.2])]
      linarith [hsq.1]
    · simp only [u, v, if_neg hkR, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg hsq.1]
      exact hsq.2

end TiltedIsing.Impl.RG

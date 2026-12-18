-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNorm
import TiltedIsing.Impl.RG.RenormalizedTreeVertexEstimate
import Mathlib.Tactic

/-!
# Scalar weight lemmas for the jet norm

 (W3); the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The scale-moment inequality is
reused as a scalar lemma from the earlier work. It involves no test
functional or projection and does not use the abandoned vertex induction.
-/

public section
namespace TiltedIsing.Impl.RG

/-- W3: the strict dyadic scale gap pays both Taylor moments, uniformly in
the degree, the positions and the scale. -/
theorem jetPositionWeight_scale_moment (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℝ), 0 < s → 0 ≤ t → 2 * t ≤ s →
      ∀ (n : ℕ) (x : Fin n → ℤ × ℤ) (r : ℕ), r ≤ 2 →
      (t * jetPositionDiameter x) ^ r * jetPositionWeight κ t x ≤
        C * jetPositionWeight κ s x := by
  obtain ⟨C, hC, hb⟩ := renormalizedStretchedWeight_scale_moment κ hκ
  refine ⟨C, hC, ?_⟩
  intro s t hs ht hts n x r hr
  have hh := hb s t (jetPositionDiameter x) hs ht hts (NNReal.coe_nonneg _) r hr
  have hp : (t / s) ^ r ≤ 1 := pow_le_one₀ (div_nonneg ht hs.le)
    ((div_le_one hs).mpr (by linarith))
  change (t * (jetPositionDiameter x : ℝ)) ^ r *
    renormalizedStretchedWeight κ t (jetPositionDiameter x) ≤
      C * renormalizedStretchedWeight κ s (jetPositionDiameter x)
  exact hh.trans (by
    have he : 0 < renormalizedStretchedWeight κ s (jetPositionDiameter x) := Real.exp_pos _
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) he.le)

/-- The weight of a sum of nonnegative lengths is bounded by the product
of the weights. This is the scalar step used after a tree-path diameter bound. -/
theorem jetStretchedWeight_add (κ s l m : ℝ)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    Real.exp (κ * Real.sqrt (s * (l + m))) ≤
      Real.exp (κ * Real.sqrt (s * l)) * Real.exp (κ * Real.sqrt (s * m)) :=
  renormalizedStretchedWeight_add κ s l m hκ hs hl hm

end TiltedIsing.Impl.RG

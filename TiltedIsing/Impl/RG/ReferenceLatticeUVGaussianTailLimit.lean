-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianTail
import Mathlib.Tactic

/-! # Uniform removal of the high-scale Gaussian budget -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- The centered Gaussian shell-pair tail can be made arbitrarily small
uniformly in the cutoff, area and compact unit-area shape family. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_chirality_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ,
      (∑ ω : Bool, ∑ ν : Bool, ∑ n ∈ Finset.range (N+1),
        ∑ j ∈ Finset.range (n+M+1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (n+M) j ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, H⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_chirality_high_scale_bound χ K hK hdet
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (div_pos hε hC)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨M₀, ?_⟩
  intro M hM B hBK t ht hB N
  refine (H B hBK t ht hB M N).trans (ENNReal.ofReal_le_ofReal ?_)
  have hp : (1 / 2 : ℝ)^M ≤ (1 / 2 : ℝ)^M₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
  have hc : C * (1 / 2 : ℝ)^M₀ < ε := by
    simpa [mul_comm] using (lt_div_iff₀ hC).mp hM₀
  exact (mul_le_mul_of_nonneg_left hp hC.le).trans hc.le

end TiltedIsing.Impl.RG

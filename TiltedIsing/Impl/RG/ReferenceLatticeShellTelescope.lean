-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShells

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- A finite interval of shell propagators is the difference of the two endpoint
scale propagators, without assuming the lower endpoint vanishes. -/
theorem referenceLatticeShellPropagator_sum_eq_sub_scalePropagator
    (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ) (k : ℤ × ℤ)
    (chirality : Bool) (h₀ : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n,
      referenceLatticeShellPropagator χ q (h₀ + (i : ℤ)) chirality k) =
      referenceLatticeScalePropagator χ q (h₀ + (n : ℤ) - 1) chirality k -
      referenceLatticeScalePropagator χ q (h₀ - 1) chirality k := by
  simp_rw [referenceLatticeShellPropagator, referenceLatticeScalePropagator]
  rw [← Finset.sum_div, ← sub_div]
  congr 1
  exact_mod_cast referenceLatticeShellCutoff_sum_range χ q k h₀ n

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledComparisonNorm
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Passing the labelled comparison through one shell -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- At a fixed depth, combine the torus shell Lipschitz estimate with the
volume consistency estimate for the antiperiodized sampled input. The
spatial and engineering scales and the occurrence labels can change at
the shell. The Lipschitz constant must be independent of the period. -/
theorem nativeJetShellLimit_of_lipschitz_and_consistency
    {X Y : ℝ → Type*} [∀ L, AddGroup (X L)] [∀ L, AddGroup (Y L)]
    (inNorm : ∀ L, X L → ℝ) (outNorm : ∀ L, Y L → ℝ)
    (native sampled : ∀ L, X L) (nextSampled : ∀ L, Y L)
    (shell : ∀ L, X L → Y L) (K : ℝ)
    (hpos : ∀ L (x : Y L), 0 ≤ outNorm L x)
    (htriangle : ∀ L (x y z : Y L),
      outNorm L (x - z) ≤ outNorm L (x - y) + outNorm L (y - z))
    (hLip : ∀ᶠ L : ℝ in atTop,
      outNorm L (shell L (native L) - shell L (sampled L)) ≤ K * inNorm L (native L - sampled L))
    (hIn : Tendsto (fun L => inNorm L (native L - sampled L)) atTop (𝓝 0))
    (hConsistent : Tendsto (fun L => outNorm L (shell L (sampled L) - nextSampled L)) atTop (𝓝 0)) :
    Tendsto (fun L => outNorm L (shell L (native L) - nextSampled L)) atTop (𝓝 0) := by
  have hScaled : Tendsto (fun L => K * inNorm L (native L - sampled L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hIn
  have hUpper := hScaled.add hConsistent
  rw [zero_add] at hUpper
  refine squeeze_zero' (Eventually.of_forall fun L => hpos L _) ?_ hUpper
  filter_upwards [hLip] with L hL
  exact (htriangle L _ (shell L (sampled L)) _).trans (add_le_add hL le_rfl)

/-- Nonnegativity on the actual coefficient carrier, for the limit above. -/
theorem nativeJetFamilyRealNorm_nonneg {I : Type*} (m : ℕ) (f : I → ℕ)
    (T κ ρ s r : ℝ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : nativeJetFiniteFamilies m f T κ ρ s r dirs) :
    0 ≤ nativeJetFamilyRealNorm m f T κ ρ s r dirs U :=
  ENNReal.toReal_nonneg

end TiltedIsing.Impl.Reference.Packet7R1

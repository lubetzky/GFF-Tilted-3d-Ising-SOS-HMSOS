-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedMass

/-! # Absolute mass from the native reference lattice line bound -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The native shell control gives the absolute line sum at the actual
lattice endpoints, retaining both endpoint jet multi-indices. -/
theorem packet9RouteB_referenceShellLine_summable_of_bounds
    (D : AdaptedInfraredCutoffData) (j : ℕ) {κ c₁ cΓ : ℝ}
    (f : Fin 2 → (ℝ × ℝ) → ℂ) (h : SourceRGShellBounds D j κ c₁ cΓ f) (a b : JetLeg) :
    Summable fun x : ℤ × ℤ => ‖(sourceRGShellPairing D f).value (a,x) (b,0)‖ := by
  obtain ⟨G⟩ := h.1.2
  apply (G.line_summable a b).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_jetKernelOneStepLineWeight G.kappa_nonneg x)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

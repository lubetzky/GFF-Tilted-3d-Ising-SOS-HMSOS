-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalAllocatedPrice
import Mathlib.Tactic

/-! # Widening the Gram cap of the actual principal patch price -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- A section-specific Gram cap may be replaced by a common pressure cap.
Only the residual stencil factor increases under this replacement. -/
theorem uvPrincipalAllocatedPatchPrice_mono_gram
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {k : ℕ}
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) {η M M₀ : ℝ}
    (hη : 0 < η) (hM : M ≤ M₀) (h : PhysicalTorusOuterHistory J[T,E] (k+1) 1)
    (hprice : uvPrincipalAllocatedPatchPrice C chart w y η M h) :
    uvPrincipalAllocatedPatchPrice C chart w y η M₀ h := by
  dsimp only [uvPrincipalAllocatedPatchPrice] at hprice ⊢
  intro tag
  refine (hprice tag).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  have hs := Real.sqrt_le_sqrt hM
  gcongr

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

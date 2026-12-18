-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumOrders
import TiltedIsing.Impl.RG.FirstTreesExternalNaturality
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatTransport
import all TiltedIsing.Impl.RG.ReferenceUVTorusOrientedMarkedScalar
import Mathlib.Tactic

/-! # Augmentation of a finite native tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Grassmann

private theorem movingSiteInput_map_zero
    {T : RGTorusShape} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (slow : ℝ × ℝ → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : RGTorusPattern T) (z : ℂ) :
    ExteriorAlgebra.map (firstTreeExternalGeneratorMap (0 : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 0))
        (torusFirstTreesMovingSiteInput w y slow rB rW out P z) =
      torusFirstTreesMovingSiteInput w y slow rB rW (d := 0) Fin.elim0 P z := by
  classical
  rw [torusFirstTrees_movingSiteInput_eq_weightedWord, torusFirstTrees_movingSiteInput_eq_weightedWord]
  simp only [map_smul, map_list_prod, List.map_map, Function.comp_def]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro x _
  rw [ExteriorAlgebra.map_apply_ι]
  apply congrArg (ExteriorAlgebra.ι ℂ)
  apply Prod.ext
  · by_cases h : x.2 = 0 <;> simp [firstTreeExternalGeneratorMap, torusFirstTreesMovingSiteVector, h]
  · funext i
    exact Fin.elim0 i

/-- Reading the empty word on the retained-site carrier is the same
scalar as mapping all surviving generators to zero before contraction.
The equality keeps the order and signs of all labelled input fields. -/
theorem physicalTorusUVMovingTuple_empty_eq_scalar
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T J) (base : TorusFirstTreesInput T J → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out p base A ∅ =
      torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW
        (d := 0) Fin.elim0 p base A ∅ := by
  classical
  unfold torusFirstTreesMovingSiteTupleCoefficient
  let C := torusFirstTreesMovingSiteCovariance T y fast
  let X v := torusFirstTreesMovingSiteInput w y slow rB rW out
    (torusFirstTreesInputPattern (p v)) (base (p v) * torusFirstTreesInputSourceFactor A (p v))
  let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 0 := 0
  have h := firstTreeExternalCumulant_naturality C f X
  simp only [X, f, movingSiteInput_map_zero] at h
  rw [h]
  change grassmannScalarPart d _ = grassmannScalarPart 0 _
  rw [grassmannScalarPart_eq_augmentation, grassmannScalarPart_eq_augmentation]
  exact DFunLike.congr_fun (augmentation_map f).symm _

end TiltedIsing.Impl.RG.Packet3


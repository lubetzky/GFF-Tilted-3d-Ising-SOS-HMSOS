-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNormalizedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowSourced
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedLiftIndex
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import Mathlib.Tactic

/-! # The finite source images in physical and reflected coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- Identify the one relative source displacement in the original rooted
tuples with the reflected displacement in the corrected native rows. -/
@[expose] noncomputable def vacuumPlanarSpatial_sourceImageEquiv (T : RGTorusShape) :
    (Fin 1 → rgPeriodLattice T.basis) ≃ torusFirstStepModePeriodLattice T where
  toFun γ := torusFirstStep_periodModeEquiv T (γ 0)
  invFun δ := fun _ => (torusFirstStep_periodModeEquiv T).symm δ
  left_inv γ := by
    funext i
    exact ((torusFirstStep_periodModeEquiv T).symm_apply_apply (γ 0)).trans
      (congrArg γ (Subsingleton.elim 0 i))
  right_inv δ := (torusFirstStep_periodModeEquiv T).apply_symm_apply δ

/-- The image reindexing preserves both marked physical edges, including
the orientation and the fixed first mark. -/
theorem vacuumPlanarSpatial_liftedSourceEdge_eq_repeatedSourceImage
    (T : RGTorusShape) (e : CoefficientRgEdge) (γ : Fin 1 → rgPeriodLattice T.basis) :
    vacuumLiftedSourceEdge T (fun _ => e) γ =
      ![e,(repeatedSourceImageEquiv (torusFirstStepModePeriodLattice T) e
        (vacuumPlanarSpatial_sourceImageEquiv T γ)).val] := by
  funext i
  fin_cases i
  · change (e.1 + 0, e.2) = e
    rw [add_zero]
  · change (e.1 + (γ 0).val,e.2) =
      (((e.1.1 + (γ 0).val.1),e.1.2 - (-(γ 0).val.2)),e.2)
    rw [sub_neg_eq_add]
    rfl

/-- All relative images have the same zero-source polynomial on a fixed
site window, so the normalization can use one eventual nonzero event. -/
theorem vacuumPlanarSpatial_windowPolynomial_zero_sources
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e b : Fin 2 → CoefficientRgEdge)
    (W : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) :
    vacuumPlanarWindowPolynomial D β ξ w e W loc 0 =
      vacuumPlanarWindowPolynomial D β ξ w b W loc 0 := by
  rw [vacuumPlanarWindowPolynomial_zero, vacuumPlanarWindowPolynomial_zero]

end TiltedIsing.Impl.RG.Packet3


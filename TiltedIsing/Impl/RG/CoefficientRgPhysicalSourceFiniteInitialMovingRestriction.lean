-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass
public import TiltedIsing.Impl.RG.FirstTreesExteriorRestriction
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants

/-! # Ordered exterior restriction for a moving ultraviolet cumulant -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann

/-- The moving finite cumulant has the same coefficient after restricting
the exterior algebra to an ordered local output chart. The fast Gaussian
matrix and the original source factors are unchanged (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingSiteTupleCoefficient_restrict
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d e r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ) (rB rW : ℝ)
    (out : Fin (2*e) → QuotientHexVertex (rgPeriodLattice T.basis))
    (f : Fin (2*d) ↪o Fin (2*e))
    (p : Fin r → TorusFirstTreesInput T J) (base : TorusFirstTreesInput T J → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2*d))) :
    torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW (out ∘ f) p base A U =
      torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out p base A (U.image f) := by
  let G := torusFirstTreesMovingSiteCovariance T y fast
  let L := firstTreeOrderedRestriction f
  let coef v := base (p v) * torusFirstTreesInputSourceFactor A (p v)
  let X v := torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (p v)) (coef v)
  let Y v := torusFirstTreesMovingSiteInput w y slow rB rW (out ∘ f)
    (torusFirstTreesInputPattern (p v)) (coef v)
  change (monomialBasis d).coord U (gaussianCovarianceJointCumulant G Y) =
    (monomialBasis e).coord (U.image f) (gaussianCovarianceJointCumulant G X)
  rw [← firstTreeOrderedRestriction_coordinate f U (gaussianCovarianceJointCumulant G X),
    ← torusFirstStep_fastCumulant_naturality_of_external G L X]
  apply congrArg ((monomialBasis d).coord U)
  apply congrArg (gaussianCovarianceJointCumulant G)
  funext v
  have hv (q : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Bool) :
      (LinearMap.id.prodMap L) (torusFirstTreesMovingSiteVector T y slow rB rW out q) =
        torusFirstTreesMovingSiteVector T y slow rB rW (out ∘ f) q := by
    rcases q with ⟨i,b⟩
    cases b <;> apply Prod.ext
    · simp [torusFirstTreesMovingSiteVector]
    · funext j
      simp [torusFirstTreesMovingSiteVector, L, firstTreeOrderedRestriction]
    · simp [torusFirstTreesMovingSiteVector]
    · funext j
      simp [torusFirstTreesMovingSiteVector, L, firstTreeOrderedRestriction]
  simp only [X, Y, torusFirstTreesMovingSiteInput, torusFirstTreesMovingPairedInput,
    map_smul, map_list_prod, List.map_map, Function.comp_def, map_mul, ExteriorAlgebra.map_apply_ι, hv]

/-- The ordered output restriction commutes with the actual scalar
one-edge derivative, since it preserves the whole source polynomial. -/
theorem torusFirstTrees_movingSiteTupleDerivative_restrict
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d e r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ) (rB rW : ℝ)
    (out : Fin (2*e) → QuotientHexVertex (rgPeriodLattice T.basis))
    (f : Fin (2*d) ↪o Fin (2*e))
    (p : Fin r → TorusFirstTreesInput T J) (base : TorusFirstTreesInput T J → ℂ)
    (E : RGTorusEdgeOrbit T) (U : Finset (Fin (2*d))) :
    deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW (out ∘ f)
      p base (fun j => if j = E then t else 0) U) 0 =
    deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out
      p base (fun j => if j = E then t else 0) (U.image f)) 0 := by
  congr 1
  funext t
  exact torusFirstTrees_movingSiteTupleCoefficient_restrict w y fast slow rB rW
    out f p base (fun j => if j = E then t else 0) U

end TiltedIsing.Impl.RG

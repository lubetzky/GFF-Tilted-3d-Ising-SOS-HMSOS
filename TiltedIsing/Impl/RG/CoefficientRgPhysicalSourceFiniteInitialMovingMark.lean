-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingProjected
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMark

/-! # The marked derivative of a projected moving tuple

The original source factors multiply the original labelled edges before
the moving fast average. Differentiation at zero singles out one vertex
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The scalar interaction activity, before the original edge factors
already included in the moving paired word. -/
noncomputable def torusFirstTreesMovingInputActivity
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori)
    {J : Finset (RGTorusEdgeOrbit T)} : TorusFirstTreesInput T J → ℂ
  | .inl P => (A.torusCoefficient β ξ T hT P : ℝ)
  | .inr _ => 1

/-- Restoring the edge factors of the moving paired word gives exactly
the coefficient of the original labelled input. -/
theorem torusFirstTreesInputBaseScalar_eq_movingInputActivity
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J) :
    torusFirstTreesInputBaseScalar A β ξ hT w y p =
      torusFirstTreesMovingInputActivity A β ξ hT p *
        ∏ e ∈ torusFirstTreesInputSourceEdges p, rgBerezinEdgeCoefficient T w y e := by
  cases p <;> simp [torusFirstTreesInputBaseScalar, torusFirstTreesMovingInputActivity,
    torusFirstTreesInputSourceEdges, rgTorusLabelledCoefficient]

/-- The active moving tuple's source derivative keeps the exact
projection, with a zero-source factor at every unmarked vertex. -/
theorem torusFirstTreesMovingSiteTuple_hasDerivAt_zero
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T J) (coef : Fin r → ℂ)
    (a : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2*d))) :
    let G := torusFirstTreesMovingSiteCovariance T y fast
    let X v := torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (p v)) (coef v)
    let z := (monomialBasis d).coord U (gaussianCovarianceJointCumulant G X)
    HasDerivAt (fun t : ℂ => (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun v =>
      torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (p v))
        (coef v * torusFirstTreesInputSourceFactor (fun e => t * a e) (p v)))))
      ((∑ i : Fin r, (∏ j ∈ Finset.univ.erase i, torusFirstTreesInputSourceFactor 0 (p j)) *
        ∑ e ∈ torusFirstTreesInputSourceEdges (p i), a e) * z) 0 := by
  classical
  intro G X z
  have he (t : ℂ) (v : Fin r) :
      torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (p v))
        (coef v * torusFirstTreesInputSourceFactor (fun e => t * a e) (p v)) =
      torusFirstTreesInputSourceFactor (fun e => t * a e) (p v) • X v := by
    simp only [X, torusFirstTreesMovingSiteInput, torusFirstTreesMovingPairedInput, smul_smul]
    rw [mul_comm (coef v)]
  simp_rw [he, firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul]
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => torusFirstTreesInputSourceFactor_hasDerivAt_zero a (p i))
  have hz : (fun e => (0 : ℂ) * a e) = 0 := funext fun e => zero_mul (a e)
  simpa only [hz, smul_eq_mul, z] using h.mul_const z

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingActiveMark
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingMarkMass

/-! # The saturated source bound for the actual moving one-edge derivative -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann

/-- One positive source radius pays the derivative of each actual
moving tuple, with the cutoff, original paired words, output
coefficient and all mark multiplicities held fixed (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstTrees_movingSiteTuple_deriv_le_saturated
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (input : Fin r → TorusFirstTreesInput T J) (coef : Fin r → ℂ)
    (E : RGTorusEdgeOrbit T) (U : Finset (Fin (2*d))) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    let G := torusFirstTreesMovingSiteCovariance T y fast
    let V (A : RGTorusEdgeOrbit T → ℂ) :=
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun i =>
        torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (input i))
          (coef i * torusFirstTreesInputSourceFactor A (input i))))
    ρ * ‖deriv (fun z : ℂ => V (fun f => if f = E then z else 0)) 0‖ ≤
      ‖V (fun _ => (ρ : ℂ))‖ := by
  intro G V
  let X v := torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (input v)) (coef v)
  let z := (monomialBasis d).coord U (gaussianCovarianceJointCumulant G X)
  have hd := (torusFirstTreesMovingSiteTuple_hasDerivAt_singleMark w y fast slow rB rW out input coef E U).deriv
  change deriv (fun t : ℂ => V (fun f => if f = E then t else 0)) 0 =
    ∑ v, if E ∈ torusFirstTreesInputSourceEdges (input v) ∧ ∀ j ≠ v, (input j).isLeft then z else 0 at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hd
  let A (f : RGTorusEdgeOrbit T) := (ρ : ℂ)
  have he v : torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (input v))
      (coef v * torusFirstTreesInputSourceFactor A (input v)) =
      torusFirstTreesInputSourceFactor A (input v) • X v := by
    simp only [X, torusFirstTreesMovingSiteInput, torusFirstTreesMovingPairedInput, smul_smul]
    rw [mul_comm (coef v)]
  have hV : V A = (∏ v, torusFirstTreesInputSourceFactor A (input v)) * z := by
    unfold V
    simp_rw [he, firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul, z]
  rw [hd, hV]
  exact torusFirstTrees_activeMarkSlots_weightedMass_le input E hρ z

end TiltedIsing.Impl.RG

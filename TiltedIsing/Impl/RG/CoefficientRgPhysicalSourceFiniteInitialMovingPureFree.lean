-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingActiveMark

/-! # The pure free term in the moving ultraviolet source derivative -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann Dimers

/-- A tuple with two or more inputs and no ordinary interaction has
zero one-edge derivative. Every other free-source slot contributes
a source factor vanishing at zero (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingPureFree_deriv_eq_zero
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (input : Fin (r+2) → TorusFirstTreesInput T J)
    (base : TorusFirstTreesInput T J → ℂ)
    (edge : RGTorusEdgeOrbit T) (U : Finset (Fin (2*d)))
    (hfree : ¬ ∃ j P, input j = Sum.inl P) :
    deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW
      out input base (fun f => if f = edge then t else 0) U) 0 = 0 := by
  simp only [torusFirstTreesMovingSiteTupleCoefficient]
  rw [(torusFirstTreesMovingSiteTuple_hasDerivAt_singleMark w y fast slow rB rW out input
      (fun j => base (input j)) edge U).deriv]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨i, hij⟩ := exists_ne j
  have hnot : ¬ (input i).isLeft := by
    cases h : input i with
    | inl P => exact (hfree ⟨i, P, h⟩).elim
    | inr e => simp
  exact if_neg (fun h => hnot (h.2 i hij))

/-- At order one, a free-source input contributes only at its own edge.
The coefficient is the Gaussian expectation of the original slow-field
monomial, so it includes the scalar contraction when the output is empty
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingSingletonFree_deriv
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (e : {f // f ∈ J}) (base : TorusFirstTreesInput T J → ℂ)
    (edge : RGTorusEdgeOrbit T) (U : Finset (Fin (2*d))) :
    let input : Fin 1 → TorusFirstTreesInput T J := fun _ => Sum.inr e
    let G := torusFirstTreesMovingSiteCovariance T y fast
    let X := torusFirstTreesMovingSiteInput w y slow rB rW out
      (torusFirstTreesInputPattern (Sum.inr e)) (base (Sum.inr e))
    deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW
      out input base (fun f => if f = edge then t else 0) U) 0 =
      if edge = e.val then (monomialBasis d).coord U
        (externalGaussianExpectation (windowGaussianKernel G.transpose)
          (windowGaussianKernel_det_ne_zero G.transpose) (gaussianOccurrenceLift X)) else 0 := by
  intro input G X
  simp only [torusFirstTreesMovingSiteTupleCoefficient]
  rw [(torusFirstTreesMovingSiteTuple_hasDerivAt_singleMark w y fast slow rB rW out input
      (fun j => base (input j)) edge U).deriv, Fin.sum_univ_one]
  have hother : ∀ j : Fin 1, j ≠ 0 → (input j).isLeft := by
    intro j hj
    exact (hj (Subsingleton.elim j 0)).elim
  simp [input, G, X, torusFirstTreesInputSourceEdges, hother,
    gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton]

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedShellStep
import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout

/-! # The projected coefficient paired with the full bare cumulant -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- The full-cell coupling and source coefficient, in arbitrary
continuous separated source tests, is the full-label Gaussian
cumulant with its coupling and source factorials. -/
theorem referenceUV_torusRestoredCoefficient_pair_eq_bareCumulant
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let V := referenceUV_bareSpatialVertex L hL M v χ φ
    let X := fun i => ∫ z, V i z ∂μ i
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let Q := fun (α : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M α.1 α.2 x)
    let T := fun (α : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u α Q φ
    (∀ α, Measurable (T α)) → (∀ α, ∃ K : ℝ, ∀ y, ‖T α y‖ ≤ K) →
    (∑ α, ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j]) =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X i))) := by
  intro m μ V X C Q T hT hK
  let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
  let heven (i : Fin (r+q)) : GrassmannEven (X i) := (H i).2
  let N := h + (n : ℤ)
  have hp := referenceUV_torusShellStep_by_exteriorDegree_eq_restoredPairings (r := r)
    L hL M h h n v hv χ φ hφ u j P hT hK
  have hs := referenceUV_torusFormalLog_fullLabel_shellStep_by_exteriorDegree
    L hL h h N M P X heven
  have hc := referenceUV_torusFormalSourceLog_fullLabel_eq_cumulant
    L hL h N M P X heven
  dsimp only at hp hs
  exact hp.symm.trans (congrArg (fun z : Algebra d => ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
    (monomialBasis d).coord u z) ((congrArg Subtype.val hs).trans hc))

end TiltedIsing.Impl.RG

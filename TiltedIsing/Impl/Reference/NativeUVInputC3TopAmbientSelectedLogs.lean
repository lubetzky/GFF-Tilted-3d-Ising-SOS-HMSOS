-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopAmbientBand
import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementAmbient
import Mathlib.Tactic

/-! # Wick pullback of the transported band on arbitrary probe carriers -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Pullback of the finite Fourier covariance to labeled spatial
occurrences. The equality is independent of the enlarged probe carrier. -/
theorem nativeUVC3TopOccurrenceCovariance_eq_pullback_on
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (M A : ℕ) (h : ℤ) (hh : h ≤ (M+1 : ℕ)) (hA : M+1 ≤ A) {q : ℕ}
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    nativeUVC3TopOccurrenceCovariance L hL t h M χ χ' x y =
      Matrix.of (fun i j => ∑ a, ∑ b,
        referenceUV_positionProbe L hL A (χ i) (x i) a *
          (-nativeUVC3TopBandCovarianceOn L hL t h M A) a b *
          referenceUV_positionProbe L hL A (χ' j) (-y j) b) := by
  classical
  ext i j
  simp only [nativeUVC3TopOccurrenceCovariance, Matrix.of_apply]
  split_ifs with heq
  · rw [← heq, ← nativeUVC3TopSpatialBandOn_eq_of_ambient_le L hL t h M A hh hA]
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact (congrArg Neg.neg (nativeUVC3TopPositionProbe_contract_on L hL t M A h (χ i) (x i) (y j))).symm
  · symm
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a = b
    · subst b
      by_cases ha : (referenceDensityTorusDecode L hL A a).1 = χ i
      · have hb : (referenceDensityTorusDecode L hL A a).1 ≠ χ' j := ha ▸ heq
        simp [referenceUV_positionProbe, hb]
      · simp [referenceUV_positionProbe, ha]
    · simp [nativeUVC3TopBandCovarianceOn, Matrix.diagonal_apply_ne _ hab]

/-- The same pointwise sum of spatial selected logs is read by a single
Fourier cumulant on the ambient carrier. The surviving vectors can
include shell phases and independent external test probes. -/
theorem nativeUVC3TopBareFourierCumulantOn_coord_eq_selectedLogs
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (top : NativeUVC3TopDilation) (M A : ℕ) (h : ℤ) (hh : h ≤ (M+1 : ℕ)) (hA : M+1 ≤ A) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (j : Fin u.card ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
    let B := fun i => referenceUV_positionProbe L hL A (referenceUV_bareChirality χ (slot i))
      (x (referenceUV_bareSite (slot i)))
    let W := fun i => referenceUV_positionProbe L hL A (referenceUV_bareChirality χ (slot i))
      (-x (referenceUV_bareSite (slot i)))
    let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
      (fun i => (0,E x i))
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-nativeUVC3TopBandCovarianceOn L hL top h M A)
        (a.insertion (G ∘ F))) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x := by
  dsimp only
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let c := referenceUV_bareChirality χ ∘ slot
  let p := x ∘ referenceUV_bareSite ∘ slot
  let B := fun i => referenceUV_positionProbe L hL A (c i) (p i)
  let W := fun i => referenceUV_positionProbe L hL A (c i) (-p i)
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id + (fun i => (0,E x i))
  let C := -nativeUVC3TopBandCovarianceOn L hL top h M A
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (a.insertion (G ∘ F))) = _
  have hcomp : a.insertion (G ∘ F) = fun i => ExteriorAlgebra.map G (a.insertion F i) :=
    funext fun i => (a.insertion_map_linear G F i).symm
  rw [hcomp, referenceUV_covarianceCumulant_linear C B W]
  have hC : (Matrix.of (fun i k => ∑ s, ∑ t, B i s * C s t * W k t)) =
      nativeUVC3TopBareAllOccurrenceCovariance L hL top M h χ x :=
    (nativeUVC3TopOccurrenceCovariance_eq_pullback_on L hL top M A h hh hA c c p p).symm
  rw [hC]
  exact nativeUVC3TopBareCumulant_coord_eq_selectedLogs L hL v χ top M h u E j x

end TiltedIsing.Impl.Reference

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVPositionProbe
public import TiltedIsing.Impl.RG.ReferenceLatticeUVSelectedReadout
import Mathlib.Tactic

/-! # Position-space occurrence covariance for the selected UV readout -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped BigOperators

/-- Pullback of a diagonal Fourier covariance between two independently chosen chiralities. -/
theorem referenceLatticeUVPositionProbe_contract_chiral (D : ReferenceLatticeCarrierDatum)
    (q : ℤ × ℤ → ℝ × ℝ) (m : Bool → (ℤ × ℤ) → ℂ)
    (ω ω' : Bool) (x y : ℝ × ℝ) :
    (∑ i, ∑ j, referenceLatticeUVPositionProbe D q ω x i *
      referenceLatticeCarrierDiagonalCovariance D m i j *
        referenceLatticeUVPositionProbe D q ω' (-y) j) =
      if ω = ω' then referenceLatticeUVSpatialBand D q m ω (x-y) else 0 := by
  classical
  by_cases h : ω = ω'
  · subst ω'
    simp only [if_pos rfl]
    exact referenceLatticeUVPositionProbe_contract D q m ω x y
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i = j
    · subst j
      by_cases hi : (referenceLatticeCarrierDecode D i).1 = ω
      · have hi' : (referenceLatticeCarrierDecode D i).1 ≠ ω' := by
          intro heq
          exact h (hi.symm.trans heq)
        simp [referenceLatticeUVPositionProbe, hi']
      · simp [referenceLatticeUVPositionProbe, hi]
    · simp [referenceLatticeCarrierDiagonalCovariance, Matrix.diagonal_apply_ne _ hij]

/-- Position-space covariance on the slots of a bare interaction. -/
noncomputable def referenceLatticeUVOccurrenceCovariance
    {r qn : ℕ} (D : ReferenceLatticeCarrierDatum)
    (q : ℤ × ℤ → ℝ × ℝ) (m : Bool → (ℤ × ℤ) → ℂ)
    (χ χ' : ReferenceUVBareSlot r qn → Bool)
    (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) :
    Matrix (ReferenceUVBareSlot r qn) (ReferenceUVBareSlot r qn) ℂ :=
  Matrix.of fun i j => if χ i = χ' j then
    referenceLatticeUVSpatialBand D q m (χ i) (x i - y j) else 0

/-- The selected cumulant expansion uses exactly the position-space occurrence covariance. -/
theorem referenceLatticeUV_barePositionCumulant_coord_eq_selections
    {r qn d : ℕ} [Nonempty (Fin (r+qn))]
    (D : ReferenceLatticeCarrierDatum) (q : ℤ × ℤ → ℝ × ℝ)
    (m : Bool → (ℤ × ℤ) → ℂ)
    (χ χ' : ReferenceUVBareSlot r qn → Bool)
    (x y : ReferenceUVBareSlot r qn → ℝ × ℝ)
    (E : ReferenceUVBareSlot r qn → GeneratorSpace d) (u : Finset (Fin (2*d))) :
    let C := referenceLatticeCarrierDiagonalCovariance D m
    let B := fun i => referenceLatticeUVPositionProbe D q (χ i) (x i)
    let W := fun i => referenceLatticeUVPositionProbe D q (χ' i) (-y i)
    let G := (firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r qn)
    let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r qn) id id +
      (fun i => (0,E i))
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (a.insertion (G ∘ F))) =
      ∑ s ∈ referenceUV_bareSelections r qn u.card,
        (monomialBasis d).coord u (gaussianCovarianceJointCumulant
          (referenceLatticeUVOccurrenceCovariance D q m χ χ' x y)
          (a.insertion (firstTreeRoleVectors (referenceUV_bareRole s) id id E))) := by
  dsimp only
  have hK : Matrix.of (fun i j => ∑ s, ∑ t,
      referenceLatticeUVPositionProbe D q (χ i) (x i) s *
        referenceLatticeCarrierDiagonalCovariance D m s t *
        referenceLatticeUVPositionProbe D q (χ' j) (-y j) t) =
      referenceLatticeUVOccurrenceCovariance D q m χ χ' x y := by
    ext i j
    exact referenceLatticeUVPositionProbe_contract_chiral D q m (χ i) (χ' j) (x i) (y j)
  have h := referenceLatticeUV_bareFourierCumulant_coord_eq_selections
    (referenceLatticeCarrierDiagonalCovariance D m)
    (fun i => referenceLatticeUVPositionProbe D q (χ i) (x i))
    (fun i => referenceLatticeUVPositionProbe D q (χ' i) (-y i)) E u
  dsimp only at h
  rw [hK] at h
  exact h

end TiltedIsing.Impl.RG

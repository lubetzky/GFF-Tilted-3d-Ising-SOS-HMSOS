-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRoleSupport
public import TiltedIsing.Impl.RG.TruncatedExpectationNode
import TiltedIsing.Impl.RG.FirstTreesVertexWeights

/-! # Signed BBF summands in ordered external coordinates -/

public section

open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- One forest summand retains the tree-line product, the signed residual
determinant integral, and the exterior sign of the assignment of output labels. -/
@[expose] noncomputable def torusFirstStepBBFCoordinateSummand
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (e : Fin t → GeneratorSpace d) (U : Finset (Fin (2 * d)))
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (label : Fin t → Fin (2 * d)) : ℂ :=
  (a.wickSign * (contractionHistorySign h : ℂ) * contractionCovarianceProduct C h *
    (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex C s h).det)) *
    (∏ j, e j (label j)) *
    (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1))

private theorem externalCoordinate_eq_sum_labels {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e) =
      ∑ label : Fin t → Fin (2 * d), (∏ j, e j (label j)) *
        (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1)) := by
  let A := ((monomialBasis d).coord U).compMultilinearMap
    (ExteriorAlgebra.ιMulti ℂ t).toMultilinearMap
  have he : e = fun j => ∑ k : Fin (2 * d), e j k • Pi.single k 1 := by
    funext j k
    simp [Pi.single_apply, Pi.smul_apply]
  change A e = _
  conv_lhs => rw [he]
  rw [A.map_sum (α := fun _ : Fin t => Fin (2 * d))
    (fun j k => e j k • (Pi.single k 1 : GeneratorSpace d))]
  apply Finset.sum_congr rfl
  intro label _
  rw [A.map_smul_univ]
  rfl

/-- The finite BBF sum with balanced choices, compatible contractions,
and ordered external output labels. -/
@[expose] noncomputable def torusFirstStepBBFCoordinateSum
    {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (U : Finset (Fin (2 * d))) : ℂ :=
  ∑ P : {P : Finset (Fin N) //
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack},
    let role := firstTreeChoiceRole colour P.1
    let h := P.2
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h)
    let C' := C.submatrix (b ∘ firstTreeRoleBlackSlot role h) (w ∘ firstTreeRoleWhiteSlot role h)
    let external := e ∘ firstTreeRoleExternalSlot role h
    ∑ S ∈ wickSpanningTrees (V := V),
      ∑ k ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
        ∑ label, torusFirstStepBBFCoordinateSummand f C' external U S k label

/-- Expand the actual complete occurrence cumulant over balanced choices,
compatible tree contractions and ordered output labels. This identity
works for either covariance and keeps the scalar weight at every input. -/
theorem torusFirstStep_cumulantCoordinate_eq_bbfSum
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {N m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (U : Finset (Fin (2 * d)))
    (coefficient : V → ℂ) (heven : ∀ i, Even (a.words i).length) :
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (fun v => coefficient v •
        a.insertion (firstTreeOriginalFastVectors colour b w + (fun j => (0, e j))) v)) =
      (∏ v, coefficient v) * torusFirstStepBBFCoordinateSum C a colour b w e U := by
  unfold torusFirstStepBBFCoordinateSum
  rw [firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul,
    firstTreeActualCoefficient_balanced_choices]
  congr 1
  have hfilter : (Finset.univ : Finset (Finset (Fin N))).filter (fun P =>
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack =
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite) =
      Finset.univ.filter (fun P =>
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
          firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_comm
  rw [hfilter, Finset.sum_subtype (p := fun P : Finset (Fin N) =>
    firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack) _ (by simp) _]
  apply Finset.sum_congr rfl
  intro P _
  dsimp only
  rw [firstTreeBalancedChoice_cumulant C a _ P.2 b w e,
    GaussianOccurrenceFamily.physical_tree_expansion _ _ _ _ _ (firstTreeOccurrenceRelabel_even a _ heven)]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro k _
  rw [externalCoordinate_eq_sum_labels, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro label _
  simp only [torusFirstStepBBFCoordinateSummand, mul_assoc]
  rfl

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalCoordinates
import TiltedIsing.Impl.RG.TorusFirstStepImageWindowChart
import TiltedIsing.Impl.RG.TorusFirstStepImageLabelReduction

/-! # Exterior support of a signed moving contraction history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- A single history and its signed reference have the same exterior
degree. Thus the full weighted coordinate sum in the canonical cumulant
comparison is exactly the sum indexed by physical supports of that size
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBFHistory_weightedError_eq_supportSum
    {V : Type*} [Fintype V] [LinearOrder V] {q d k : ℕ}
    (occ : GaussianOccurrenceFamily V (q + q + k))
    (C : Matrix (Fin q) (Fin q) ℂ) (ext : Fin k → GeneratorSpace d)
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (reference : Finset (Fin (2 * d)) → ℂ) (W : Finset (Fin (2 * d)) → ℝ)
    (hreference : ∀ U, U.card ≠ k → reference U = 0) :
    let err U := W U * ‖(∑ v, torusFirstStepBBFCoordinateSummand occ C ext U S h v) - reference U‖
    (∑ U, err U) = ∑ U : {U : Finset (Fin (2 * d)) // U.card = k}, err U.val := by
  intro err
  have hzero (U : Finset (Fin (2 * d))) (hU : U.card ≠ k) : err U = 0 := by
    have hcoord (v : Fin k → Fin (2 * d)) :
        (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (v i) 1)) = 0 := by
      by_cases hv : Function.Injective v
      · apply torusFirstStep_monomialWord_coord_eq_zero v hv U
        intro he
        apply hU
        rw [← he, Finset.card_image_of_injective _ hv, Finset.card_fin]
      · rw [ExteriorAlgebra.ιMulti_eq_zero_of_not_inj (fun he =>
          hv (fun i j hij => he (congrArg (fun x => Pi.single x (1 : ℂ)) hij)))]
        exact map_zero _
    have hsum : (∑ v, torusFirstStepBBFCoordinateSummand occ C ext U S h v) = 0 :=
      Finset.sum_eq_zero fun v _ =>
        torusFirstStepBBFCoordinateSummand_eq_zero_of_coord occ C ext U S h v (hcoord v)
    simp only [err, hsum, hreference U hU, sub_self, norm_zero, mul_zero]
  have huniv : (Finset.univ : Finset {U : Finset (Fin (2 * d)) // U.card = k}) =
      Finset.univ.subtype (fun U : Finset (Fin (2 * d)) => U.card = k) := by
    ext U
    simp
  rw [huniv, Finset.sum_subtype_eq_sum_filter]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro U _ hn
  exact hzero U (fun hk => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))

/-- Keep the principal reference as a signed coordinate of the physical
support when summing the errors over choices, forests and contraction
histories (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingCanonicalCumulant_weightedSupportError_le_historySums
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (coef : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let P v := torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y)
    let e := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    let choice := {Q : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
      firstTreeRoleCount (firstTreeChoiceRole (fun j => (label j).2) Q) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole (fun j => (label j).2) Q) .fastBlack}
    let role (Q : choice) := firstTreeChoiceRole (fun j => (label j).2) Q.val
    let q (Q : choice) := firstTreeRoleCount (role Q) .fastBlack
    let occ (Q : choice) := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum (role Q) Q.property)
    let slot (Q : choice) := label ∘ firstTreeRoleExternalSlot (role Q) Q.property
    ∀ (reference : ∀ (Q : choice) (S : Finset (ForestPair (Fin (r + 1)))),
        ContractionHistory (q Q) S.toList.length → Finset (Fin (2 * d)) → ℂ)
      (W : Finset (Fin (2 * d)) → ℝ), (∀ U, 0 ≤ W U) →
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
    let BBF (Q : choice) (S) (h : ContractionHistory (q Q) S.toList.length) U :=
      ∑ v, torusFirstStepBBFCoordinateSummand (occ Q)
        (C.submatrix (idx ∘ firstTreeRoleBlackSlot (role Q) Q.property)
          (idx ∘ firstTreeRoleWhiteSlot (role Q) Q.property)) (e ∘ slot Q) U S h v
    let phase := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) * (coef v / (K v).det)
    let torus := gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
      (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v))
    let histories (Q : choice) (S : Finset (ForestPair (Fin (r + 1)))) :=
      compatibleContractionHistories S.toList (occ Q).blackVertex (occ Q).whiteVertex
    (∑ U, W U * ‖(monomialBasis d).coord U torus - phase *
      (∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, reference Q S h U)‖) ≤
      ‖phase‖ * ∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S,
        ∑ U, W U * ‖BBF Q S h U - reference Q S h U‖ := by
  intro n P ST K C e words label idx choice role q occ slot reference W hW hdet BBF phase torus histories
  let error (Q : choice) (S : Finset (ForestPair (Fin (r + 1))))
      (h : ContractionHistory (q Q) S.toList.length) U := BBF Q S h U - reference Q S h U
  let total U := ∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, error Q S h U
  let cost U := ∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, ‖error Q S h U‖
  have hcoord (U : Finset (Fin (2 * d))) :
      (monomialBasis d).coord U torus =
        phase * ∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, BBF Q S h U :=
    lastMode_movingCanonicalCoordinate_eq_bbfSum T L M D F z y rB rW out p coef U hi hdet
  have herror (U : Finset (Fin (2 * d))) :
      (monomialBasis d).coord U torus - phase *
        (∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, reference Q S h U) =
        phase * total U := by
    rw [hcoord, ← mul_sub]
    simp only [total, error, Finset.sum_sub_distrib]
  have hcost U : ‖total U‖ ≤ cost U := by
    dsimp only [total, cost]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    exact norm_sum_le _ _
  calc
    _ = ‖phase‖ * ∑ U, W U * ‖total U‖ := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U _
      rw [herror, norm_mul, mul_left_comm (W U)]
    _ ≤ ‖phase‖ * ∑ U, W U * cost U :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hcost U) (hW U)) (norm_nonneg _)
    _ = _ := by
      congr 1
      dsimp only [cost, error]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro _ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro _ _
      rw [Finset.sum_comm]

end TiltedIsing.Impl.Transfer

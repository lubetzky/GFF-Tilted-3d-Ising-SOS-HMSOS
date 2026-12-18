-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPrincipalPermutation
import TiltedIsing.Impl.RG.TorusFirstStepImageLabelReduction
import TiltedIsing.Impl.RG.InfraredTorusDistance
import TiltedIsing.Impl.RG.SelectedPatchMatrix
import Mathlib.Tactic

/-! # The principal comparison summed over physical output assignments -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- For one compatible contraction history and fixed period lifts, the
principal amplitudes summed over colour-compatible physical assignments
equal the full planar BBF sum on the lifted support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def LastModePrincipalAssignmentSumEquality
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} (T : RGTorusShape)
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (D : TorusFirstStepCutoff)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.1 fast.toSmall.bStar)
    {ι : Type*} {C : FirstStepFamilyConstants} (bulk : FirstStepFamilyData ι C) (member : ι)
    (y : Fin 3 → ℂ)
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) : Prop :=
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    ∀ (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))))),
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    ∀ hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
    let q := firstTreeRoleCount role .fastBlack
    let k := firstTreeRoleCount role .external
    let rows (i : Fin q) := firstTreePatchEnum n (idx (firstTreeRoleBlackSlot role hbal i))
    let cols (j : Fin q) := firstTreePatchEnum n (idx (firstTreeRoleWhiteSlot role hbal j))
    let slot (j : Fin k) := label (firstTreeRoleExternalSlot role hbal j)
    let o (j : Fin k) := !(slot j).2
    ∀ (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
      (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length)
      (v : Fin k → HexVertex) (δ : Fin k → rgPeriodLattice T.basis)
      (sites : ℕ ≃ HexCoord) {d dW : ℕ}
      (gT : Fin k → Fin (2 * d)) (gW : Fin k → Fin (2 * dW)),
    Function.Injective gW →
    (∀ j, firstTreeWindowOutput sites dW (gW j) =
      torusFirstStepImageOutputOccurrence ((v j).1 + (δ j).val, (v j).2)) →
    let Sz v := (Sc v).translate (Z v).val
    let CT : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T fast z y
        ((Sc (cols j).1).black l + (Z (cols j).1).val)
        ((Sc (rows i).1).white (rows i).2 + (Z (rows i).1).val) 0
    let CP := (firstStepFamilyPatchCovariance Sz bulk member).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let e j := firstStepFamilyPatchConvolutionVector Sz bulk member 1
      (firstTreeWindowSite sites dW) (slot j)
    let ext (σ : Equiv.Perm (Fin k)) := ∏ j, lastModeUltravioletLiftedExternalEntry K D y
      (1 / Real.sqrt D.cutoff.d.1) (Real.sqrt D.cutoff.d.1)
      (fun v => (Sc v).black) (fun v => (Sc v).white)
      (slot j) (o j) (v (σ j)).1 (Z (slot j).1.1) (δ (σ j))
    let residual := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex CT s h).det
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p v)) /
          (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) D.cutoff.weights).det)
    let UT := Finset.univ.image gT
    let UW := Finset.univ.image gW
    let coordT (f : Fin k → Fin (2 * d)) :=
      (monomialBasis d).coord UT (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (f j) 1))
    let coordW :=
      (monomialBasis dW).coord UW (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (gW j) 1))
    let phase := ∏ j, torusFirstStepImageVertexPhase y (v j)
    let twist := ∏ j, torusFirstStepImageBoundaryCharacter T y (v j).2 (δ j)
    let amplitude (σ : Equiv.Perm (Fin k)) :=
      if ∀ j, (v (σ j)).2 = o j then
        (a.wickSign * (contractionHistorySign h : ℂ)) *
          (contractionCovarianceProduct CT h * ext σ) * residual * coordT (gT ∘ σ)
      else 0
    phase * ΦT * (∑ σ : Equiv.Perm (Fin k), amplitude σ) =
      (twist * ΦP * (coordT gT * coordW)) *
        ∑ g, torusFirstStepBBFCoordinateSummand a CP e UW S h g

/-- The positive-degree principal-image identity on a common physical
output support, after summing the assignments of its generators to the
external slots (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_principalImage_eq_planarAssignmentSum
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ A.tori)
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (D : TorusFirstStepCutoff) (hprofile : D.profile = firstParametersProfile)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.1 fast.toSmall.bStar)
    {ι : Type*} {C : FirstStepFamilyConstants} (bulk : FirstStepFamilyData ι C) (member : ι)
    (hw : bulk.weights = D.cutoff.weights) (hd : C.scale = D.cutoff.d.1)
    (hm : ∀ k, bulk.externalMultiplier member k = firstStepFamilyPeriodicExternal
      D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) k)
    (hf : ∀ x, bulk.covariance.kernel member x = dressedSourceFastSpatialMatrixElement fast z x)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) :
    LastModePrincipalAssignmentSumEquality T Q L M p hi D fast z bulk member y Z := by
  have heq := lastMode_movingBBF_principalImage_eq_planarOnPermutation A T hT
    Q L M p hi hsmall D hprofile fast z bulk member hw hd hm hf y hy₀ hy₁ hy₂ Z
  unfold LastModePrincipalAssignmentSumEquality
  intro n Sc K label idx P role hbal q k rows cols slot o a S h v δ sites d dW gT gW hgW hgLift
    Sz CT CP e ext residual ΦT ΦP UT UW coordT coordW phase twist amplitude
  let B := torusFirstStepBBFCoordinateSummand a CP e UW S h
  change phase * ΦT * (∑ σ, amplitude σ) = (twist * ΦP * (coordT gT * coordW)) * ∑ g, B g
  rw [sum_labels_eq_sum_perm gW hgW B (torusFirstStepBBFCoordinateSummand_eq_zero_of_coord
    a CP e UW S h), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hcol : ∀ j, (v (σ j)).2 = o j
  · have hlabel j : firstTreeWindowOutput sites dW (gW (σ j)) =
        torusFirstStepImageOutputOccurrence ((v (σ j)).1 + (δ (σ j)).val, o j) := by
      rw [← hcol j]
      exact hgLift (σ j)
    have hp : (∏ j, torusFirstStepImageVertexPhase y ((v (σ j)).1, o j)) = phase := by
      apply Fintype.prod_equiv σ
      intro j
      rw [← hcol j, Prod.eta]
    have ht : (∏ j, torusFirstStepImageBoundaryCharacter T y (o j) (δ (σ j))) = twist := by
      apply Fintype.prod_equiv σ
      intro j
      rw [← hcol j]
    dsimp only [amplitude]
    rw [ite_eq_left hcol, ← hp, ← ht, mul_right_comm (_ * ΦP) (coordT gT * coordW) (B (gW ∘ σ))]
    have hterm := heq P hbal a S h (fun j => (v (σ j)).1) (δ ∘ σ) sites gT gW σ hgW hlabel
    dsimp only [B, coordT, coordW, UT, UW, ΦT, ΦP, ext, residual, CP, CT, e, Sz, o, slot, rows,
      cols, k, q, role, idx, label, K, Sc, n, Function.comp_apply]
    simp only [Function.comp_apply] at hterm
    with_reducible exact hterm
  · obtain ⟨j, hj⟩ := not_forall.mp hcol
    have hB : B (gW ∘ σ) = 0 := lastMode_movingPlanarBBFCoordinateSummand_eq_zero_of_colour
      Sz bulk member a CP slot sites UW S h (gW ∘ σ) j
      ((v (σ j)).1 + (δ (σ j)).val, (v (σ j)).2) (hgLift (σ j)) hj
    rw [hB, mul_zero]
    dsimp only [amplitude]
    rw [ite_eq_right hcol, mul_zero]

/-- Distinct quotient generators have a common window for every choice of
their planar lifts. The window labels are injective and can therefore be used
in the principal assignment sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingLiftedOutput_exists_injectiveWindowLabels
    (Γ : AddSubgroup HexCoord) (sites : ℕ ≃ HexCoord) {k : ℕ}
    (u : Fin k → QuotientHexVertex Γ) (hu : Function.Injective u)
    (δ : Fin k → Γ) :
    let v (j : Fin k) : HexVertex :=
      (infraredTorusImageEquiv Γ ((u j).1, 0) + (δ j).val, (u j).2)
    let word := torusFirstStepImageOutputOccurrence ∘ v
    let d := firstTreeSupportWindowSize sites (Finset.univ.image word)
    ∃ g : Fin k → Fin (2 * d), Function.Injective g ∧ firstTreeWindowOutput sites d ∘ g = word := by
  intro v word d
  have hproj (j : Fin k) : quotientHex Γ (v j) = u j := by
    apply Prod.ext
    · change ((infraredTorusImageEquiv Γ ((u j).1, 0) + (δ j).val : HexCoord) :
        HexCoord ⧸ Γ) = (u j).1
      rw [QuotientAddGroup.mk_add, infraredTorusImageEquiv_quotient,
        (QuotientAddGroup.eq_zero_iff _).mpr (δ j).property, add_zero]
    · rfl
  have he : Function.Injective torusFirstStepImageOutputOccurrence := by
    rintro ⟨x, b⟩ ⟨y, c⟩ h
    apply Prod.ext
    · have hs := congrArg Prod.snd h
      change selectedPatchFourierCoord (-x) = selectedPatchFourierCoord (-y) at hs
      apply Prod.ext
      · simpa [selectedPatchFourierCoord] using congrArg Prod.fst hs
      · simpa [selectedPatchFourierCoord] using congrArg Prod.snd hs
    · have hc := congrArg Prod.fst h
      cases b <;> cases c <;> simp_all [torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence]
  obtain ⟨g, hg, hinj⟩ := lastMode_movingPlanarOutput_exists_windowLabels sites v
  refine ⟨g, hinj (he.comp ?_), hg⟩
  intro i j h
  apply hu
  rw [← hproj i, ← hproj j, h]

end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedPrincipal
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPrincipalInputPhase
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletGaugeTranslation
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPlanarSummand

/-! # Principal amplitude in the order of the surviving slots -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

private theorem principal_assignment_cancel (A L T P X S C G B : ℂ)
    (hA : A = L * T) (hP : P * L * G = S) (hX : X * C = G * B) (hC : C * C = 1) :
    A * P * X = T * S * B * C := by
  calc
    A * P * X = A * P * (X * C * C) := by rw [mul_assoc X, hC, mul_one]
    _ = T * (P * L * G) * B * C := by
      rw [hA, hX]
      ac_rfl
    _ = _ := by rw [hP]

/-- Principal comparison in the order of a balanced choice's surviving
slots, with the boundary characters of those slots' output lifts
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def LastModePrincipalAssignmentEquality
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
      (x : Fin k → HexCoord) (δ : Fin k → rgPeriodLattice T.basis)
      (sites : ℕ ≃ HexCoord) {dW : ℕ} (g : Fin k → Fin (2 * dW)),
    Function.Injective g →
    (∀ j, firstTreeWindowOutput sites dW (g j) =
      torusFirstStepImageOutputOccurrence (x j + (δ j).val, o j)) →
    let Sz v := (Sc v).translate (Z v).val
    let CT : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T fast z y
        ((Sc (cols j).1).black l + (Z (cols j).1).val)
        ((Sc (rows i).1).white (rows i).2 + (Z (rows i).1).val) 0
    let CP := (firstStepFamilyPatchCovariance Sz bulk member).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let e j := firstStepFamilyPatchConvolutionVector Sz bulk member 1
      (firstTreeWindowSite sites dW) (slot j)
    let ext := ∏ j, lastModeUltravioletLiftedExternalEntry K D y
      (1 / Real.sqrt D.cutoff.d.1) (Real.sqrt D.cutoff.d.1)
      (fun v => (Sc v).black) (fun v => (Sc v).white)
      (slot j) (o j) (x j) (Z (slot j).1.1) (δ j)
    let residual := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex CT s h).det
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p v)) /
          (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) D.cutoff.weights).det)
    let U := Finset.univ.image g
    (∏ j, torusFirstStepImageVertexPhase y (x j, o j)) * ΦT *
      ((a.wickSign * (contractionHistorySign h : ℂ)) * (contractionCovarianceProduct CT h * ext) * residual) =
      (∏ j, torusFirstStepImageBoundaryCharacter T y (o j) (δ j)) * ΦP *
        torusFirstStepBBFCoordinateSummand a CP e U S h g *
        (monomialBasis dW).coord U (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (g j) 1))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical input prefactors cancel the gauges in a principal
history on the moving patches. The equality allows the first lifted
output to be pinned above any quotient site (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_principalImage_eq_planarOnAssignment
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
    LastModePrincipalAssignmentEquality T Q L M p hi D fast z bulk member y Z := by
  unfold LastModePrincipalAssignmentEquality
  intro n Sc K label idx P role hbal q k rows cols slot o a S h x δ sites dW g hg hgLift
    Sz CT CP e ext residual ΦT ΦP U
  let G := (((∏ i, (torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates
        ((Sc (rows i).1).white (rows i).2 + (Z (rows i).1).val)))⁻¹) *
      ∏ j, torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates (Z (cols j).1).val) *
        torusFirstStepProjectedColumnPhase y (Sc (cols j).1) (cols j).2) *
      ∏ j, torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1) (Z (slot j).1.1).val
        (slot j).1.2 (slot j).2 (x j + (δ j).val) * torusFirstTreesPlanarOutputSign (g j))
  let B := torusFirstStepBBFCoordinateSummand a CP e U S h g
  let cW := (monomialBasis dW).coord U (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (g j) 1))
  have hsq : cW * cW = 1 := by
    simpa only [pow_two] using monomialCoord_image_sq g hg
  let xLift j := x j + (δ j).val
  have hphase := lastMode_movingPrincipalInputPhase_eq_planar A T hT Q L M p hi hsmall D.cutoff.weights
    y hy₀ hy₁ hy₂ (fun v => (Z v).val) P hbal xLift sites g hgLift
  have hphase' : ΦT * (∏ j, torusFirstStepImageVertexPhase y (xLift j, o j)) * G = ΦP := by
    exact hphase
  have hchar : (∏ j, torusFirstStepImageVertexPhase y (x j, o j)) =
      (∏ j, torusFirstStepImageVertexPhase y (xLift j, o j)) *
        ∏ j, torusFirstStepImageBoundaryCharacter T y (o j) (δ j) := by
    symm
    simpa only [add_zero] using lastMode_movingBalancedVertexPhase_prod_reanchor T n P y 0 hbal x δ
  have hprincipal := lastMode_movingBBF_principal_eq_planarWindow A T hT L M D hprofile
    fast z bulk member hw hd hm hf y hy₀ hy₁ hy₂ p hi hsmall Z rows cols slot a S h
    U g x o δ sites U g hgLift
  let X := (a.wickSign * (contractionHistorySign h : ℂ)) * (contractionCovarianceProduct CT h * ext) * residual
  have hwindow : ((a.wickSign * (contractionHistorySign h : ℂ)) * cW) *
      (contractionCovarianceProduct CT h * ext) * residual * cW = cW * (G * B) := hprincipal
  have hne : cW ≠ 0 := by
    intro hz
    exact zero_ne_one (by simpa only [hz, zero_mul] using hsq)
  have hX' : X * cW = G * B := by
    apply mul_left_cancel₀ hne
    calc
      cW * (X * cW) = ((a.wickSign * (contractionHistorySign h : ℂ)) * cW) *
          (contractionCovarianceProduct CT h * ext) * residual * cW := by
        dsimp only [X]
        ac_rfl
      _ = _ := hwindow
  exact principal_assignment_cancel _ _ _ ΦT X ΦP cW G B hchar hphase' hX' hsq

end TiltedIsing.Impl.Transfer

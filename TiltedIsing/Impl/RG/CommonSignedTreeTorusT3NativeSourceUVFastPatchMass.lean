-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBlocks
import Mathlib.Tactic

/-! # Absolute BBF mass of an original fast-window tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix Lozenge Weak51
open scoped ENNReal InnerProductSpace

private theorem nativeUV_fastPatchHistoryMass
    {C₀ : FirstStepFamilyConstants} {q r : ℕ} {n t : Fin (r+1) → ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (P : ∀ v, SelectedPatchSupport (n v) (t v))
    (white black : Fin q ≃ Σ v, Fin (n v)) (M : ℝ) (hM : 0 ≤ M) :
    let vb (i : Fin q) := (white i).1
    let vw (j : Fin q) := (black j).1
    let x (i : Fin q) := torusFirstStepModeCoordinates ((P (vb i)).white (white i).2)
    let y (j : Fin q) := torusFirstStepModeCoordinates ((P (vw j)).black (black j).2)
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => dressedSourceFastSpatialMatrixElement F z (x i - y j)
    let L := Real.sqrt (1 + u ^ 2 + 2 * M)
    let R (j : Fin q) := Real.sqrt ((max 1 ‖B (firstNodePatchForm (P (vw j)) D.weights (black j).2)‖) ^ 2 + 18 * M)
    (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList vb vw,
        ‖contractionCovarianceProduct C h‖ * ‖outerResidualIntegral S vb vw h C‖) *
      (∏ v, ‖(selectedPatchMatrix (P v) D.weights).det‖) ≤
      firstTreeEndpointSum vb vw C * (((∏ _i : Fin q, L) * ∏ j, R j) * Real.exp (2 * r)) := by
  classical
  intro vb vw x y C L R
  let U (x : HexCoord) := W (-torusFirstStepModeCoordinates x)
  let U' (v : Fin (r+1)) (i : Fin (n v)) := B (firstNodePatchForm (P v) D.weights i)
  have hinner (v : Fin (r+1)) (x : HexCoord) (i : Fin (n v)) :
      (∑ j, dressedSourceFastSpatialMatrixElement F z
        (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates ((P v).black j)) *
        selectedPatchMatrix (P v) D.weights j i) = ⟪U x, U' v i⟫_ℂ := by
    unfold U U'
    rw [← hGram.1, firstStepFamilyPatchForm_covariance]
    apply Finset.sum_congr rfl
    intro j _
    have hcoord : selectedPatchFourierCoord (-(P v).black j) -
        -torusFirstStepModeCoordinates x =
        torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates ((P v).black j) := by
      change torusFirstStepModeCoordinates (-(P v).black j) - -torusFirstStepModeCoordinates x = _
      rw [map_neg]
      abel
    rw [hcoord, hD, mul_comm]
  let A₀ := vacuumPlanarBlockPatch P D.weights
  let C₀' : Matrix (Σ v, Fin (n v)) (Σ v, Fin (n v)) ℂ :=
    fun i j => dressedSourceFastSpatialMatrixElement F z
      (torusFirstStepModeCoordinates ((P i.1).white i.2) -
        torusFirstStepModeCoordinates ((P j.1).black j.2))
  let A : Matrix (Fin q) (Fin q) ℂ := A₀.submatrix black black
  have hA (i j : Fin q) (hij : vw i ≠ vw j) : A i j = 0 := by
    simp only [A, A₀, Matrix.submatrix_apply, vacuumPlanarBlockPatch, Matrix.blockDiagonal'_apply]
    exact dite_eq_right (show (black i).1 ≠ (black j).1 from hij)
  have hrows (i : Fin q) : ∑ j, ‖A i j‖ ^ 2 ≤ 3 := by
    rw [show (∑ j, ‖A i j‖ ^ 2) = ∑ j, ‖A₀ (black i) j‖ ^ 2 from
      black.sum_comp (fun j => ‖A₀ (black i) j‖ ^ 2)]
    exact vacuumPlanarBlockPatch_row_sq_le P D.weights (black i)
  have hdet : ‖A.det‖ = ∏ v, ‖(selectedPatchMatrix (P v) D.weights).det‖ := by
    rw [show A.det = A₀.det from Matrix.det_submatrix_equiv_self _ _,
      vacuumPlanarBlockPatch_det, norm_prod]
  let U₁ (i : Fin q) := U ((P (vb i)).white (white i).2)
  let U₂ (j : Fin q) := U' (vw j) (black j).2
  have hCA : C * A = (C₀' * A₀).submatrix white black := by
    change C₀'.submatrix white black * A₀.submatrix black black = _
    rw [Matrix.submatrix_mul_equiv]
  have hi (i j : Fin q) : (C * A) i j = ⟪U₁ i, U₂ j⟫_ℂ := by
    rw [hCA, Matrix.submatrix_apply]
    change (C₀' * vacuumPlanarBlockPatch P D.weights) (white i) ⟨(black j).1,(black j).2⟩ = _
    rw [vacuumPlanarBlockPatch_mul_apply]
    exact hinner (vw j) ((P (vb i)).white (white i).2) (black j).2
  have hcap₁ (i : Fin q) : max 1 ‖U₁ i‖ ≤ L := by
    have hp : 0 ≤ 1 + u ^ 2 + 2 * M := by positivity
    apply max_le ((Real.le_sqrt (by norm_num) hp).mpr (by nlinarith [sq_nonneg u]))
    exact (hGram.2.1 _).trans (Real.sqrt_le_sqrt (by linarith))
  have hcap₂ (j : Fin q) : max 1 ‖U₂ j‖ ≤ R j :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by
      dsimp only [U₂, U', R]
      linarith)
  rw [← hdet]
  exact vacuumPlanar_historyMass_mul_patch_le_of_gram vb vw C A hA hrows U₁ U₂ hi _ _ hcap₁ hcap₂

private theorem nativeUV_fastPatchSupportMass
    {C₀ : FirstStepFamilyConstants} {q r : ℕ} {n t : Fin (r+1) → ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (P : ∀ v, SelectedPatchSupport (n v) (t v)) (white black : Fin q ≃ Σ v, Fin (n v))
    (support : Fin (r+1) → Finset HexVertex)
    (hwhite : ∀ v i, whiteVertex ((P v).white i) ∈ support v)
    (hblack : ∀ v i, blackVertex ((P v).black i) ∈ support v) (M : ℝ) (hM : 0 ≤ M) :
    let f := dressedSourceFastSpatialMatrixElement F z
    let vb (i : Fin q) := (white i).1
    let vw (j : Fin q) := (black j).1
    let x (i : Fin q) := torusFirstStepModeCoordinates ((P (vb i)).white (white i).2)
    let y (j : Fin q) := torusFirstStepModeCoordinates ((P (vw j)).black (black j).2)
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => f (x i - y j)
    let L := Real.sqrt (1 + u ^ 2 + 2 * M)
    let R (j : Fin q) := Real.sqrt ((max 1 ‖B (firstNodePatchForm (P (vw j)) D.weights (black j).2)‖) ^ 2 + 18 * M)
    ENNReal.ofReal ((∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList vb vw,
        ‖contractionCovarianceProduct C h‖ * ‖outerResidualIntegral S vb vw h C‖) *
      (∏ v, ‖(selectedPatchMatrix (P v) D.weights).det‖)) ≤
      ENNReal.ofReal ((∏ _i : Fin q, L) * ∏ j, R j) *
        ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine f)
            (support (firstTreeLabelledParent S j)) (support j.succ) := by
  classical
  intro f vb vw x y C L R
  let k (a b : HexVertex) : ℝ≥0∞ :=
    ENNReal.ofReal ‖f (torusFirstStepModeCoordinates a.1 - torusFirstStepModeCoordinates b.1)‖ +
      ENNReal.ofReal ‖f (torusFirstStepModeCoordinates b.1 - torusFirstStepModeCoordinates a.1)‖
  let w (i : Fin q) := whiteVertex ((P (vb i)).white (white i).2)
  let b (j : Fin q) := blackVertex ((P (vw j)).black (black j).2)
  have hiw : Function.Injective (fun i => (vb i,w i)) := by
    intro i j h
    apply white.injective
    rcases hi : white i with ⟨a,i'⟩
    rcases hj : white j with ⟨d,j'⟩
    have had : a = d := by simpa only [vb, hi, hj] using congrArg Prod.fst h
    subst d
    have hsite : (P (white i).1).white (white i).2 = (P (white j).1).white (white j).2 :=
      congrArg (fun p : Fin (r+1) × HexVertex => p.2.1) h
    rw [hi, hj] at hsite
    exact congrArg (Sigma.mk a) ((P a).white_injective hsite)
  have hib : Function.Injective (fun j => (vw j,b j)) := by
    intro i j h
    apply black.injective
    rcases hi : black i with ⟨a,i'⟩
    rcases hj : black j with ⟨d,j'⟩
    have had : a = d := by simpa only [vw, hi, hj] using congrArg Prod.fst h
    subst d
    have hsite : (P (black i).1).black (black i).2 = (P (black j).1).black (black j).2 :=
      congrArg (fun p : Fin (r+1) × HexVertex => p.2.1) h
    rw [hi, hj] at hsite
    exact congrArg (Sigma.mk a) ((P a).black_injective hsite)
  have htree := firstTreeEndpointSum_le_supportProducts vb vw C w b support k (fun _ _ => add_comm _ _)
    hiw hib (fun i => hwhite _ _) (fun i => hblack _ _) (fun _ _ => le_add_of_nonneg_right bot_le)
  have hhist := nativeUV_fastPatchHistoryMass
    F z D hD u W B hGram P white black M hM
  apply (ENNReal.ofReal_le_ofReal hhist).trans
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg vb vw C),
    ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))]
  refine (mul_le_mul_of_nonneg_right htree bot_le).trans_eq ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  have hscale : vacuumPlanarAbsorbedLine f = fun a b => ENNReal.ofReal (Real.exp 2) * (2 * k a b) := by
    funext a b
    change (2 * ENNReal.ofReal (Real.exp 2)) * k a b = _
    ac_rfl
  rw [hscale]
  simp_rw [firstTreeSupportEdge_smul (ENNReal.ofReal (Real.exp 2)) (fun a b => 2 * k a b)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm (r : ℝ) 2, mul_comm]

/-- The original fast covariance gives the connected patch bound on the
outer window, retaining the full selected-patch determinant. The patch
cost may use the same nonnegative reserve as the two absorbed windows. -/
theorem physicalT3_nativeUV_fastTuplePatchMass_le_of_gram
    {C₀ : FirstStepFamilyConstants} {r : ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m) :
    let patch v := vacuumPlanarInputPatch L M (fat v) (P v)
    let words := vacuumBarePlanarWords P
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let f := dressedSourceFastSpatialMatrixElement F z
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
      f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    ENNReal.ofReal ((∑' i : VacuumBarePlanarHistory P,
      ‖torusFirstStepBBFCoordinateEntry C a (fun l => !(label l).2) id id (fun _ => 0) ∅ i‖) *
      ∏ v, ‖(selectedPatchMatrix (patch v).2.2 D.weights).det‖) ≤
      ENNReal.ofReal (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v).2.2 D.weights B) *
        ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine f)
            (P (firstTreeLabelledParent S k)).support (P k.succ).support := by
  classical
  intro patch words a label f C
  by_cases h : Nonempty (VacuumBarePlanarHistory P)
  swap
  · let noHistory : IsEmpty (VacuumBarePlanarHistory P) := not_nonempty_iff.mp h
    simp
  obtain ⟨i₀⟩ := h
  let role := firstTreeChoiceRole (fun l => !(label l).2) i₀.1.val
  let bal := i₀.1.property
  let g := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role bal)
  let C' := C.submatrix (firstTreeRoleBlackSlot role bal) (firstTreeRoleWhiteSlot role bal)
  obtain ⟨white,black,hw,hb⟩ := vacuumPlanar_bbfPairedSlots P L M fat i₀
  have hsitew v i := (vacuumPlanarInputPatch_mem_support L M (fat v) (P v) i).1
  have hsiteb v i := (vacuumPlanarInputPatch_mem_support L M (fat v) (P v) i).2
  have H := nativeUV_fastPatchSupportMass
    F z D hD u W B hGram (fun v => (patch v).2.2) white black
    (fun v => (P v).support) hsitew hsiteb m hm
  have hvw : (fun i => (white i).1) = g.blackVertex := funext (fun i => (hw i).1)
  have hvb : (fun i => (black i).1) = g.whiteVertex := funext (fun i => (hb i).1)
  have hc : (fun i k =>
      f (torusFirstStepModeCoordinates ((patch (white i).1).2.2.white (white i).2) -
         torusFirstStepModeCoordinates ((patch (black k).1).2.2.black (black k).2))) = C' := by
    funext i k
    have hwi := congrArg Prod.fst (hw i).2
    have hbk := congrArg Prod.fst (hb k).2
    change _ = f (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role bal i)).1 -
      torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role bal k)).1)
    exact congrArg₂ (fun x y => f (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y)) hwi hbk
  dsimp only at H
  rw [hvw, hvb, hc] at H
  rw [vacuumPlanar_sum_coordinates_eq_history_sum C a _ i₀]
  apply H.trans_eq
  congr 2
  let A (_ : Σ v, Fin (patch v).1) := Real.sqrt (1 + u ^ 2 + 2 * m)
  let B' (z : Σ v, Fin (patch v).1) :=
    Real.sqrt ((max 1 ‖B (firstNodePatchForm (patch z.1).2.2 D.weights z.2)‖) ^ 2 + 18 * m)
  change (∏ i, A (white i)) * (∏ j, B' (black j)) = _
  rw [white.prod_comp A, black.prod_comp B', Fintype.prod_sigma, Fintype.prod_sigma,
    ← Finset.prod_mul_distrib]
  rfl

end TiltedIsing.Impl.RG.Packet3

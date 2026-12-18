-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarSlotEmbedding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarResidual
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBlocks
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatchGram
import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import Mathlib.Tactic

/-! # The complete patch bound at the unabsorbed fast covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Matrix MeasureTheory Lozenge Weak51
open scoped InnerProductSpace

private theorem bareFast_patch_gram
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C.ordinaryMass) u W B)
    {n t : ℕ} (P : SelectedPatchSupport n t) (x : HexCoord) (i : Fin n) :
      (∑ j, dressedSourceFastSpatialMatrixElement F z (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates (P.black j)) *
        selectedPatchMatrix P D.weights j i) =
        ⟪W (-(torusFirstStepModeCoordinates x)), B (firstNodePatchForm P D.weights i)⟫_ℂ := by
  let pos := torusFirstStepModeCoordinates
  rw [← hGram.1, firstStepFamilyPatchForm_covariance]
  apply Finset.sum_congr rfl
  intro j _
  have hcoord : selectedPatchFourierCoord (-P.black j) - -(pos x) = pos x - pos (P.black j) := by
    change pos (-P.black j) - -(pos x) = _
    unfold pos
    rw [map_neg]
    abel
  rw [hcoord, hD, mul_comm]

/-- The original bare-fast residual uses the same selected patch and
degree charge as the absorbed residual. It is paid directly by the
 Gram vectors, before the lower explicit correction. -/
theorem physicalFieldBarePlanar_fastResidual_mul_patchDet_le_of_gram
    {C₀ : FirstStepFamilyConstants} {r : ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m)
    {n : ℕ} (i : PhysicalFieldBarePlanarHistory P n) :
    let patch v := (vacuumPlanarInputPatch L M (fat v) (P v)).2.2
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => !(label l).2) i.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role i.1.property)
    let A : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun l k =>
      dressedSourceFastSpatialMatrixElement F z
        (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role i.1.property l)).1 -
          torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role i.1.property k)).1)
    let tree := i.2.1.val
    let h := i.2.2.1.val
    ‖outerResidualIntegral tree f.blackVertex f.whiteVertex h A‖ *
      (∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖) ≤
      (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) *
        Real.exp (((firstTreeRoleCount role .external : ℕ) : ℝ) + 2*r) := by
  intro patch words label role f A tree h
  obtain ⟨white,black,hw,hb,hCount⟩ := physicalFieldBarePlanar_pairedSlots_embed_in_patch P L M fat i.1
  let Z := Σ v, Fin (vacuumPlanarInputPatch L M (fat v) (P v)).1
  let p := Fintype.card Z
  let q := firstTreeRoleCount role .fastBlack
  let enum : Fin p ≃ Z := (Fintype.equivFin Z).symm
  let slotsB : Fin q ↪ Fin p := white.trans enum.symm.toEmbedding
  let slotsW : Fin q ↪ Fin p := black.trans enum.symm.toEmbedding
  let C₀' : Matrix Z Z ℂ := fun a b =>
    dressedSourceFastSpatialMatrixElement F z
      (torusFirstStepModeCoordinates ((patch a.1).white a.2) -
        torusFirstStepModeCoordinates ((patch b.1).black b.2))
  let A₀ := vacuumPlanarBlockPatch patch D.weights
  let C' := C₀'.submatrix enum enum
  let A' := A₀.submatrix enum enum
  have hA' (i j : Fin p) (h : A' i j ≠ 0) : (enum i).1 = (enum j).1 := by
    by_contra! hn
    apply h
    simp only [A', A₀, vacuumPlanarBlockPatch, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
    exact dite_eq_right hn
  have hRows (i : Fin p) : ∑ j, ‖A' i j‖^2 ≤ 3 := by
    rw [show (∑ j, ‖A' i j‖^2) = ∑ j, ‖A₀ (enum i) j‖^2 from
      enum.sum_comp (fun j => ‖A₀ (enum i) j‖^2)]
    exact vacuumPlanarBlockPatch_row_sq_le patch D.weights (enum i)
  let pos (x : HexCoord) := torusFirstStepModeCoordinates x
  let left (i : Fin p) := W (-(pos ((patch (enum i).1).white (enum i).2)))
  let right (i : Fin p) := B (firstNodePatchForm (patch (enum i).1) D.weights (enum i).2)
  have hCA (i j : Fin p) : (C' * A') i j = ⟪left i,right j⟫_ℂ := by
    rw [show C' * A' = (C₀' * A₀).submatrix enum enum from Matrix.submatrix_mul_equiv ..,
      Matrix.submatrix_apply]
    change (C₀' * vacuumPlanarBlockPatch patch D.weights) (enum i) ⟨(enum j).1,(enum j).2⟩ = _
    rw [vacuumPlanarBlockPatch_mul_apply]
    exact bareFast_patch_gram F z D hD u W B hGram
      (patch (enum j).1) ((patch (enum i).1).white (enum i).2) (enum j).2
  have heB (j : Fin q) : enum (slotsB j) = white j := enum.apply_symm_apply _
  have heW (j : Fin q) : enum (slotsW j) = black j := enum.apply_symm_apply _
  have hC' : C'.submatrix slotsB slotsW = A := by
    ext i k
    change dressedSourceFastSpatialMatrixElement F z
      (torusFirstStepModeCoordinates ((patch (enum (slotsB i)).1).white (enum (slotsB i)).2) -
      torusFirstStepModeCoordinates ((patch (enum (slotsW k)).1).black (enum (slotsW k)).2)) = _
    rw [heB, heW]
    exact congrArg₂ (fun x y => dressedSourceFastSpatialMatrixElement F z
      (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y))
      (congrArg Prod.fst (hw i).2) (congrArg Prod.fst (hb k).2)
  have hvB : (fun i => (enum (slotsB i)).1) = f.blackVertex :=
    funext fun i => (congrArg Sigma.fst (heB i)).trans (hw i).1
  have hvW : (fun i => (enum (slotsW i)).1) = f.whiteVertex :=
    funext fun i => (congrArg Sigma.fst (heW i)).trans (hb i).1
  have hBound := physicalField_outerResidual_mul_patchDet_le_of_embeddings tree
    (fun i => (enum i).1) (fun i => (enum i).1) slotsB slotsW h C' A' hA'
    left right hRows hCA
  simp only [Function.comp_def,hvB,hvW,hC'] at hBound
  have hDet : ‖A'.det‖ = ∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖ := by
    rw [show A'.det = A₀.det from Matrix.det_submatrix_equiv_self _ _,vacuumPlanarBlockPatch_det,norm_prod]
  have hl (i : Fin p) : max 1 ‖left i‖ ≤ Real.sqrt (1+u^2+2*m) := by
    apply max_le
    · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg u])
    · refine (hGram.2.1 _).trans (Real.sqrt_le_sqrt ?_)
      linarith
  let R (z : Z) := Real.sqrt ((max 1 ‖B (firstNodePatchForm (patch z.1) D.weights z.2)‖)^2+18*m)
  have hr (i : Fin p) : max 1 ‖right i‖ ≤ R (enum i) := by
    unfold R
    let b := max 1 ‖right i‖
    have hb : 0 ≤ b := zero_le_one.trans (le_max_left _ _)
    change b ≤ Real.sqrt (b^2 + 18*m)
    exact (Real.le_sqrt hb (by positivity)).mpr (by linarith)
  have hprod :
      ((∏ i, max 1 ‖left i‖) * ∏ i, max 1 ‖right i‖) ≤
      ∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B := by
    have hP : ((∏ i : Fin p, max 1 ‖left i‖) * ∏ i : Fin p, max 1 ‖right i‖) ≤
        (∏ _ : Fin p, Real.sqrt (1+u^2+2*m)) * ∏ i : Fin p, R (enum i) :=
      mul_le_mul
        (Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (le_max_left 1 ‖left i‖)) (fun i _ => hl i))
        (Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (le_max_left 1 ‖right i‖)) (fun i _ => hr i))
        (Finset.prod_nonneg (fun i _ => zero_le_one.trans (le_max_left 1 ‖right i‖)))
        (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))
    have hE : ((∏ _ : Fin p, Real.sqrt (1+u^2+2*m)) * ∏ i : Fin p, R (enum i)) =
        ∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B := by
      rw [enum.prod_comp (fun _ : Z => Real.sqrt (1+u^2+2*m)), enum.prod_comp R,
        Fintype.prod_sigma, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
      rfl
    exact hP.trans_eq hE
  have hLen : tree.toList.length = r := by
    rw [Finset.length_toList]
    have hSize := wickSpanningTrees_card i.2.1.property
    rw [Fintype.card_fin] at hSize
    change tree.card + 1 = r+1 at hSize
    omega
  have hExp : ((1 + (3 : ℝ))/2) * ((p-q+tree.toList.length : ℕ) : ℝ) =
      ((firstTreeRoleCount role .external : ℕ) : ℝ) + 2*r := by
    rw [hLen,Nat.cast_add]
    have hc' : (2 : ℝ) * ((p-q : ℕ) : ℝ) = (firstTreeRoleCount role .external : ℝ) := by
      exact_mod_cast hCount
    linarith
  rw [hDet, hExp] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _))

end TiltedIsing.Impl.RG.Packet3


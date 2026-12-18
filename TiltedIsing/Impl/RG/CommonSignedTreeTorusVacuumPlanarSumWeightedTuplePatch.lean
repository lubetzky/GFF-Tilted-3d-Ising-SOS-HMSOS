-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedPatchSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPairedSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatchSupport
import Mathlib.Tactic

/-! # The absorbed patch bound on the original planar tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Weak51
open scoped ENNReal

/-- Put the reserve on the contraction product of the actual bare
history. The residual integral uses the original absorbed covariance. -/
@[expose] noncomputable def vacuumPlanarWeightedBBFMass
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (C Cw : Matrix (Fin N) (Fin N) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) : ℝ :=
  let role := firstTreeChoiceRole colour i.1.val
  let b := firstTreeRoleBlackSlot role i.1.property
  let w := firstTreeRoleWhiteSlot role i.1.property
  let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role i.1.property)
  let h := i.2.2.1.val
  ‖contractionCovarianceProduct (Cw.submatrix b w) h‖ *
    ‖outerResidualIntegral i.2.1.val f.blackVertex f.whiteVertex h (C.submatrix b w)‖

private theorem vacuumPlanar_sum_weightedCoordinates_eq_history_sum
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (C Cw : Matrix (Fin N) (Fin N) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (i₀ : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) :
    let role := firstTreeChoiceRole colour i₀.1.val
    let bal := i₀.1.property
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role bal)
    let C' := C.submatrix (firstTreeRoleBlackSlot role bal) (firstTreeRoleWhiteSlot role bal)
    let Cw' := Cw.submatrix (firstTreeRoleBlackSlot role bal) (firstTreeRoleWhiteSlot role bal)
    ∑' i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour,
      vacuumPlanarWeightedBBFMass C Cw a colour i =
    ∑ S ∈ wickSpanningTrees (V := V), ∑ h ∈ compatibleContractionHistories S.toList
      f.blackVertex f.whiteVertex,
      ‖contractionCovarianceProduct Cw' h‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex h C'‖ := by
  classical
  intro role bal f C' Cw'
  rw [tsum_fintype]
  let I := TorusFirstStepBBFChoice colour
  let J (P : I) :=
    Σ S : {S // S ∈ wickSpanningTrees (V := V)},
      let role := firstTreeChoiceRole colour P.val
      let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role P.property)
      {k // k ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex} ×
        (Fin (firstTreeRoleCount role .external) → Fin (2 * 0))
  have onlyChoice (P : I) (j : J P) : P = i₀.1 := by
    apply Subtype.ext
    exact (vacuumPlanar_bbfVacuumChoice_eq_univ (⟨P,j⟩ :
        TorusFirstStepBBFCoordinateIndex (d := 0) a colour)).trans
      (vacuumPlanar_bbfVacuumChoice_eq_univ i₀).symm
  let term (i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) :=
    vacuumPlanarWeightedBBFMass C Cw a colour i
  calc
    (∑ i, term i) = ∑ x : J i₀.1, term ⟨i₀.1,x⟩ :=
      sum_sigma_eq_vacuum_fibre i₀.1 onlyChoice term
    _ = _ := by
      let ext := i₀.2.2.2
      have he (x : Fin (firstTreeRoleCount role .external) → Fin (2 * 0)) : x = ext := by
        funext j
        exact Fin.elim0 (ext j)
      let T := wickSpanningTrees (V := V)
      let H (S : Finset (ForestPair V)) :=
        compatibleContractionHistories S.toList f.blackVertex f.whiteVertex
      let core (S : Finset (ForestPair V)) (v : ContractionHistory
          (firstTreeRoleCount role .fastBlack) S.toList.length) :=
        ‖contractionCovarianceProduct Cw' v‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex v C'‖
      let summand (j : Σ S : T, H S.val × (Fin (firstTreeRoleCount role .external) → Fin (2 * 0))) :=
        term ⟨i₀.1,j⟩
      have hcore (S : T) (v : H S.val) : summand ⟨S,v,ext⟩ = core S.val v.val :=
        rfl
      exact sum_vacuum_trees (T := T) (H := H) ext he core summand hcore

/-- The full patch bound persists if the physical line reserve is
placed only on the selected BBF tree lines. -/
theorem vacuumPlanar_bbfWeightedTuplePatchMass_of_localMass
    {C₀ : FirstStepFamilyConstants} {r : ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (weighted : HexCoord → ℂ) (m : ℝ) (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w) (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w q‖ ∂(volume.prod volume)) ≤ m) :
    let patch v := vacuumPlanarInputPatch L M (fat v) (P v)
    let words := vacuumBarePlanarWords P
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let f := physicalVacuumNativeLatticeRow F z O j
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
      f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    let Cw : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
      weighted (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    ENNReal.ofReal ((∑' i : VacuumBarePlanarHistory P,
      vacuumPlanarWeightedBBFMass C Cw a (fun l => !(label l).2) i) *
      ∏ v, ‖(selectedPatchMatrix (patch v).2.2 D.weights).det‖) ≤
      ENNReal.ofReal (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v).2.2 D.weights B) *
        ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine weighted)
            (P (firstTreeLabelledParent S k)).support (P k.succ).support := by
  classical
  intro patch words a label f C Cw
  by_cases h : Nonempty (VacuumBarePlanarHistory P)
  swap
  · letI noHistory : IsEmpty (VacuumBarePlanarHistory P) := not_nonempty_iff.mp h
    simp
  obtain ⟨i₀⟩ := h
  let role := firstTreeChoiceRole (fun l => !(label l).2) i₀.1.val
  let bal := i₀.1.property
  let g := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role bal)
  let C' := C.submatrix (firstTreeRoleBlackSlot role bal) (firstTreeRoleWhiteSlot role bal)
  obtain ⟨white,black,hw,hb⟩ := vacuumPlanar_bbfPairedSlots P L M fat i₀
  have hsitew v i := (vacuumPlanarInputPatch_mem_support L M (fat v) (P v) i).1
  have hsiteb v i := (vacuumPlanarInputPatch_mem_support L M (fat v) (P v) i).2
  have H := vacuumPlanar_absorbedWeightedHistoryMass_le_supportProducts_of_localMass
    F z O j D hD u W B hGram (fun v => (patch v).2.2) white black weighted
    (fun v => (P v).support) hsitew hsiteb m hm hlocal hmass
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
  have hwc : (fun i k =>
      weighted (torusFirstStepModeCoordinates ((patch (white i).1).2.2.white (white i).2) -
        torusFirstStepModeCoordinates ((patch (black k).1).2.2.black (black k).2))) =
      Cw.submatrix (firstTreeRoleBlackSlot role bal) (firstTreeRoleWhiteSlot role bal) := by
    funext i k
    exact congrArg₂ (fun x y => weighted (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y))
      (congrArg Prod.fst (hw i).2) (congrArg Prod.fst (hb k).2)
  dsimp only at H
  rw [hvw, hvb, hc, hwc] at H
  rw [vacuumPlanar_sum_weightedCoordinates_eq_history_sum C Cw a _ i₀]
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


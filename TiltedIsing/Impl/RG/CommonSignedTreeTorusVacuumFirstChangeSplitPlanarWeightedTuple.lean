-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarTuple
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import Mathlib.Tactic

/-! # The selected-line reserve on the original planar vacuum coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Weak51
open scoped ENNReal

/-- Product of one spatial weight per selected line of an original vacuum
coordinate, in the original order of the contraction history. -/
@[expose] noncomputable def vacuumCoordinateLineWeight
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) (colour : Fin N → Bool) (weight : Fin N → Fin N → ℝ)
    (i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) : ℝ :=
  let role := firstTreeChoiceRole colour i.1.val
  let h := i.2.2.1.val
  let b := firstTreeRoleBlackSlot role i.1.property
  let w := firstTreeRoleWhiteSlot role i.1.property
  ∏ l : Fin i.2.1.val.toList.length, weight
    (b ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm l)))
    (w ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm l)))

private theorem norm_selectedLines_mul_weights {q k : ℕ} (h : ContractionHistory q k)
    (C : Matrix (Fin q) (Fin q) ℂ) (weight : Fin q → Fin q → ℝ)
    (hweight : ∀ i j, 0 ≤ weight i j) :
    let b l := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm l)
    let w l := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm l)
    (∏ l : Fin k, weight (b l) (w l)) * ‖contractionCovarianceProduct C h‖ =
      ‖contractionCovarianceProduct (fun i j => (weight i j : ℂ) * C i j) h‖ := by
  intro b w
  let L : Matrix (Fin q) (Fin q) ℂ := fun i j => (weight i j : ℂ) * C i j
  change _ = ‖contractionCovarianceProduct L h‖
  simp only [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  change _ = ‖(weight (b l) (w l) : ℂ) * C (b l) (w l)‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hweight _ _)]

private theorem vacuumPlanar_weightedCoordinates_eq_historySum
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (weight : Fin N → Fin N → ℝ)
    (hweight : ∀ i j, 0 ≤ weight i j) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (i₀ : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) :
    let role := firstTreeChoiceRole colour i₀.1.val
    let bal := i₀.1.property
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role bal)
    let C' := C.submatrix (firstTreeRoleBlackSlot role bal) (firstTreeRoleWhiteSlot role bal)
    let L : Matrix (Fin N) (Fin N) ℂ := fun i j => (weight i j : ℂ) * C i j
    let L' := L.submatrix (firstTreeRoleBlackSlot role bal) (firstTreeRoleWhiteSlot role bal)
    ∑' i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour,
      vacuumCoordinateLineWeight a colour weight i * ‖torusFirstStepBBFCoordinateEntry C a colour id id (fun _ => 0) ∅ i‖ =
    ∑ S ∈ wickSpanningTrees (V := V), ∑ h ∈ compatibleContractionHistories S.toList
      f.blackVertex f.whiteVertex,
      ‖contractionCovarianceProduct L' h‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex h C'‖ := by
  classical
  intro role bal f C' L L'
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
    vacuumCoordinateLineWeight a colour weight i *
      ‖torusFirstStepBBFCoordinateEntry C a colour id id (fun _ => 0) ∅ i‖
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
        ‖contractionCovarianceProduct L' v‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex v C'‖
      let summand (j : Σ S : T, H S.val × (Fin (firstTreeRoleCount role .external) → Fin (2 * 0))) :=
        term ⟨i₀.1,j⟩
      have hcore (S : T) (v : H S.val) : summand ⟨S,v,ext⟩ = core S.val v.val := by
        have hn := vacuumPlanar_bbfVacuumEntry_norm_eq_history C a colour id id
          (fun _ => 0) ⟨i₀.1,S,v,ext⟩
        dsimp only at hn
        change vacuumCoordinateLineWeight a colour weight ⟨i₀.1,S,v,ext⟩ * _ = _
        rw [hn, ← mul_assoc]
        congr 1
        exact norm_selectedLines_mul_weights v.val C'
          (fun i j => weight (firstTreeRoleBlackSlot role bal i) (firstTreeRoleWhiteSlot role bal j))
          (fun _ _ => hweight _ _)
      exact sum_vacuum_trees (T := T) (H := H) ext he core summand hcore

/-- The weighted vacuum coordinates retain the full original planar
patch product at both absorbed cutoffs. -/
theorem vacuumPlanar_bbfTuplePatchMass_of_selectedWeight
    {C₀ : FirstStepFamilyConstants} {r : ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m)
    (weight : HexCoord → ℝ) (hweight : ∀ x, 0 ≤ weight x)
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
    let d (a b : Fin (Fintype.card (FirstTreeInputSlot words))) :=
      torusFirstStepModeCoordinates (label a).1 - torusFirstStepModeCoordinates (label b).1
    ENNReal.ofReal ((∑' i : VacuumBarePlanarHistory P,
      vacuumCoordinateLineWeight a (fun l => !(label l).2) (fun x y => weight (d x y)) i *
      ‖torusFirstStepBBFCoordinateEntry C a (fun l => !(label l).2) id id (fun _ => 0) ∅ i‖) *
      ∏ v, ‖(selectedPatchMatrix (patch v).2.2 D.weights).det‖) ≤
      ENNReal.ofReal (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v).2.2 D.weights B) *
        ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine (fun x => (weight x : ℂ) * f x))
            (P (firstTreeLabelledParent S k)).support (P k.succ).support := by
  classical
  intro patch words a label f C d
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
  have H := vacuumPlanar_absorbedHistoryMass_le_supportProducts_of_selectedWeight
    F z O j D hD u W B hGram (fun v => (patch v).2.2) white black
    (fun v => (P v).support) hsitew hsiteb m hm weight hlocal hmass
  have hvw : (fun i => (white i).1) = g.blackVertex := funext (fun i => (hw i).1)
  have hvb : (fun i => (black i).1) = g.whiteVertex := funext (fun i => (hb i).1)
  let x (i : Fin (firstTreeRoleCount role .fastBlack)) :=
    ((patch (white i).1).2.2.white (white i).2)
  let y (j : Fin (firstTreeRoleCount role .fastBlack)) :=
    ((patch (black j).1).2.2.black (black j).2)
  let b := firstTreeRoleBlackSlot role bal
  let w := firstTreeRoleWhiteSlot role bal
  have hx : x = fun i => (label (b i)).1 := funext fun i => congrArg Prod.fst (hw i).2
  have hy : y = fun i => (label (w i)).1 := funext fun i => congrArg Prod.fst (hb i).2
  let matrix (k : HexCoord → ℂ) : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ :=
    fun i j => k (torusFirstStepModeCoordinates (x i) - torusFirstStepModeCoordinates (y j))
  have hmtrx (k : HexCoord → ℂ) : matrix k =
      Matrix.submatrix (fun i j => k (d i j)) b w := by
    unfold matrix
    rw [hx, hy]
    rfl
  let wf (d : HexCoord) := (weight d : ℂ) * f d
  let S₀ (bv wv : Fin (firstTreeRoleCount role .fastBlack) → Fin (r+1))
      (G₀ G₁ : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ) :=
    ∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList bv wv,
      ‖contractionCovarianceProduct G₁ h‖ * ‖outerResidualIntegral S bv wv h G₀‖
  have hsum : S₀ (fun i => (white i).1) (fun i => (black i).1) (matrix f) (matrix wf) =
      S₀ g.blackVertex g.whiteVertex C' (Matrix.submatrix (fun i j => wf (d i j)) b w) := by
    rw [hvw, hvb, hmtrx, hmtrx]
  have hs := vacuumPlanar_weightedCoordinates_eq_historySum C (fun x y => weight (d x y))
    (fun _ _ => hweight _) a (fun l => !(label l).2) i₀
  change _ = S₀ g.blackVertex g.whiteVertex C'
    (Matrix.submatrix (fun i j => wf (d i j)) b w) at hs
  rw [hs, ← hsum]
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


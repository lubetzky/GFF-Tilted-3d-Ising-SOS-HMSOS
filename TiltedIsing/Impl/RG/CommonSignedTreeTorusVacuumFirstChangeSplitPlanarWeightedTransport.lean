-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedTuple
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularCumulantMass
import Mathlib.Tactic

/-! # The planar selected-line weights under the quotient slot reindexing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- A single embedding preserves the weighted selected lines and the
unweighted residual integral under the original colour equivalences. -/
theorem vacuumPlanar_weightedHistoryEmbedding_of_colourEquivs
    {q q' : ℕ} {V : Type*} [Fintype V] [LinearOrder V] (S : Finset (ForestPair V))
    (b w : Fin q ≃ Fin q') (vb vw : Fin q' → V) (C L : Matrix (Fin q') (Fin q') ℂ) :
    let X := {h // h ∈ compatibleContractionHistories S.toList (vb ∘ b) (vw ∘ w)}
    let Y := {h // h ∈ compatibleContractionHistories S.toList vb vw}
    ∃ E : X ↪ Y, ∀ h : X,
      contractionCovarianceProduct (L.submatrix b w) h.val =
        contractionCovarianceProduct L (E h).val ∧
      ‖outerResidualIntegral S (vb ∘ b) (vw ∘ w) h.val (C.submatrix b w)‖ =
        ‖outerResidualIntegral S vb vw (E h).val C‖ := by
  classical
  have hq : q = q' := by simpa only [Fintype.card_fin] using Fintype.card_congr b
  subst q'
  intro X Y
  have hex (h : X) : ∃ z : Y,
      contractionHistoryBlack z.val = (contractionHistoryBlack h.val).map b ∧
      contractionHistoryWhite z.val = (contractionHistoryWhite h.val).map w ∧
      contractionCovarianceProduct (L.submatrix b w) h.val = contractionCovarianceProduct L z.val ∧
      ‖outerResidualIntegral S (vb ∘ b) (vw ∘ w) h.val (C.submatrix b w)‖ =
        ‖outerResidualIntegral S vb vw z.val C‖ := by
    obtain ⟨z,hb,hw,B,W,hB,hW⟩ :=
      vacuumPlanar_contractionHistory_exists_reindex_residual b.toEmbedding w.toEmbedding h.val
    have hcomp : ContractionHistoryCompatible S.toList (vb ∘ b) (vw ∘ w) h.val :=
      Finset.mem_filter.mp h.property |>.2
    have hz : z ∈ compatibleContractionHistories S.toList vb vw := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [jetKernelOneStep_history_compatible_slots] at hcomp ⊢
      simpa only [hb, hw, List.zipWith_map, Function.comp_def, Equiv.toEmbedding_apply] using hcomp
    refine ⟨⟨z,hz⟩,hb,hw,?_,?_⟩
    · simp only [jetKernelOneStep_history_covariance_slots, hb, hw, List.zipWith_map,
        Matrix.submatrix_apply, Equiv.toEmbedding_apply]
    · exact vacuumPlanar_outerResidualIntegral_norm_eq_of_reindex S b.toEmbedding w.toEmbedding
        vb vw C h.val z B W hB hW
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro h k hfk
    apply Subtype.ext
    apply jetKernelOneStep_history_slots_injective
    refine Prod.ext ?_ ?_
    · apply (List.map_injective_iff.mpr b.injective)
      rw [← (hf h).1, ← (hf k).1, hfk]
    · apply (List.map_injective_iff.mpr w.injective)
      rw [← (hf h).2.1, ← (hf k).2.1, hfk]
  exact ⟨⟨f,hinj⟩,fun h => (hf h).2.2⟩

/-- Transfer the selected-line weight along the same colour equivalences
used for the unweighted planar histories. -/
theorem vacuumPlanar_bbfWeightedCoordinateMass_le_of_colourBlocks
    {V : Type*} [Fintype V] [LinearOrder V] {n m : ℕ}
    (a : GaussianOccurrenceFamily V n) (a' : GaussianOccurrenceFamily V m)
    (c : Fin n → Bool) (c' : Fin m → Bool)
    (C : Matrix (Fin n) (Fin n) ℂ) (C' : Matrix (Fin m) (Fin m) ℂ)
    (weight : Fin n → Fin n → ℝ) (weight' : Fin m → Fin m → ℝ)
    (hweight : ∀ i j, 0 ≤ weight i j) (hweight' : ∀ i j, 0 ≤ weight' i j)
    (i : TorusFirstStepBBFCoordinateIndex (d := 0) a c)
    (P : TorusFirstStepBBFChoice c') (hP : P.val = Finset.univ) :
    let r := firstTreeChoiceRole c i.1.val
    let r' := firstTreeChoiceRole c' P.val
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum r i.1.property)
    let f' := firstTreeOccurrenceRelabel a' (firstTreeBalancedRoleEnum r' P.property)
    let G := C.submatrix (firstTreeRoleBlackSlot r i.1.property) (firstTreeRoleWhiteSlot r i.1.property)
    let G' := C'.submatrix (firstTreeRoleBlackSlot r' P.property) (firstTreeRoleWhiteSlot r' P.property)
    let H : Matrix (Fin n) (Fin n) ℂ := fun i j => (weight i j : ℂ) * C i j
    let H' : Matrix (Fin m) (Fin m) ℂ := fun i j => (weight' i j : ℂ) * C' i j
    let L := H.submatrix (firstTreeRoleBlackSlot r i.1.property) (firstTreeRoleWhiteSlot r i.1.property)
    let L' := H'.submatrix (firstTreeRoleBlackSlot r' P.property) (firstTreeRoleWhiteSlot r' P.property)
    ∀ (B W : Fin (firstTreeRoleCount r .fastBlack) ≃ Fin (firstTreeRoleCount r' .fastBlack)),
      f.blackVertex = f'.blackVertex ∘ B →
      f.whiteVertex = f'.whiteVertex ∘ W →
      G = G'.submatrix B W →
      L = L'.submatrix B W →
      (∑' h : TorusFirstStepBBFCoordinateIndex (d := 0) a c,
        vacuumCoordinateLineWeight a c weight h * ‖torusFirstStepBBFCoordinateEntry C a c id id (fun _ => 0) ∅ h‖) ≤
      ∑' h : TorusFirstStepBBFCoordinateIndex (d := 0) a' c',
        vacuumCoordinateLineWeight a' c' weight' h * ‖torusFirstStepBBFCoordinateEntry C' a' c' id id (fun _ => 0) ∅ h‖ := by
  classical
  intro r r' f f' G G' H H' L L' B W hb hw hg hl
  let row (S : Finset (ForestPair V)) (h : ContractionHistory
      (firstTreeRoleCount r' .fastBlack) S.toList.length) :=
    ‖contractionCovarianceProduct L' h‖ * ‖outerResidualIntegral S f'.blackVertex f'.whiteVertex h G'‖
  have hEmb (S : Finset (ForestPair V)) :=
    vacuumPlanar_weightedHistoryEmbedding_of_colourEquivs S B W f'.blackVertex f'.whiteVertex G' L'
  let S := i.2.1
  have h₀ : i.2.2.1.val ∈
      compatibleContractionHistories S.val.toList (f'.blackVertex ∘ B) (f'.whiteVertex ∘ W) := by
    rw [← hb,← hw]
    exact i.2.2.1.property
  obtain ⟨E,_⟩ := hEmb S.val
  let e (j : Fin (firstTreeRoleCount r' .external)) : Fin (2*0) :=
    Fin.elim0 (Fin.cast (vacuumPlanar_fullChoice_externalCount c' P.val hP) j)
  let i' : TorusFirstStepBBFCoordinateIndex (d := 0) a' c' := ⟨P,S,E ⟨i.2.2.1.val,h₀⟩,e⟩
  have hleft := vacuumPlanar_weightedCoordinates_eq_historySum C weight hweight a c i
  have hright := vacuumPlanar_weightedCoordinates_eq_historySum C' weight' hweight' a' c' i'
  dsimp only at hleft hright
  rw [hleft, hright]
  change (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
    ‖contractionCovarianceProduct L h‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex h G‖) ≤
      ∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList f'.blackVertex f'.whiteVertex,
        row S h
  rw [hb,hw,hg,hl]
  apply Finset.sum_le_sum
  intro T _
  let X := compatibleContractionHistories T.toList (f'.blackVertex ∘ B) (f'.whiteVertex ∘ W)
  let Y := compatibleContractionHistories T.toList f'.blackVertex f'.whiteVertex
  obtain ⟨E,hE⟩ := hEmb T
  let lhs (h : ContractionHistory (firstTreeRoleCount r .fastBlack) T.toList.length) :=
    ‖contractionCovarianceProduct (L'.submatrix B W) h‖ *
      ‖outerResidualIntegral T (f'.blackVertex ∘ B) (f'.whiteVertex ∘ W) h (G'.submatrix B W)‖
  change (∑ h ∈ X, lhs h) ≤ ∑ h ∈ Y, row T h
  rw [← Finset.sum_coe_sort X lhs, ← Finset.sum_coe_sort Y (row T)]
  have hle : (∑' h : X, lhs h.val) ≤ ∑' h : Y, row T h.val := by
    calc
      _ = ∑' h : X, row T (E h).val := by
        apply tsum_congr
        intro h
        unfold lhs row
        rw [(hE h).1, (hE h).2]
      _ ≤ _ := tsum_comp_le_tsum_of_inj (f := fun h : Y => row T h.val) Summable.of_finite
        (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) E.injective
  simpa only [tsum_fintype] using hle

/-- Compare the weighted absolute masses for the two enumerations of the
same lifted planar positions. The absolute cutoff rows and the labelled
source assignments are unchanged by the reindexing. -/
theorem physicalVacuumPlanarCutoff_weightedHistoryMass_le_original
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner)
    (u : {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u} //
      vacuumRegularPlanarTupleProject D T hT e owner u = p}) (j : Fin 2)
    (weight : HexCoord → ℝ) (hweight : ∀ z, 0 ≤ weight z) :
    let words := physicalTorusOuterWords p.val
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let P := u.val.val.val.1
    ∀ x : Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord,
      (∀ t, (x t : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label t).1 ∧
        (x t, decide ((label t).2 = 0)) ∈ ((P (firstTreeInputSlotEnum words t).1).support : Set HexVertex)) →
      (∑' h : VacuumTorusTupleHistory p.val,
        vacuumCoordinateLineWeight a (fun t => (label t).2 != 0)
          (fun t v => weight (torusFirstStepModeCoordinates (x t) - torusFirstStepModeCoordinates (x v))) h *
          ‖physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j‖) ≤
      ∑' h : VacuumBarePlanarHistory P,
        vacuumBarePlanarLineWeight P weight h *
          ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
            owner u.val.val h j‖ := by
  classical
  intro words a label P x hx
  by_cases hn : Nonempty (VacuumTorusTupleHistory p.val)
  swap
  · have noHistory : IsEmpty (VacuumTorusTupleHistory p.val) := not_nonempty_iff.mp hn
    rw [tsum_empty]
    refine tsum_nonneg fun h => mul_nonneg ?_ (norm_nonneg _)
    unfold vacuumBarePlanarLineWeight vacuumCoordinateLineWeight
    exact Finset.prod_nonneg fun _ _ => hweight _
  obtain ⟨i⟩ := hn
  let Q := p.val
  have hp := (vacuumRegularPlanarTupleProject_eq_iff D T hT e owner u.val p).mp u.property
  let hi (v : Fin (k+1)) := (hp v).choose
  obtain ⟨choice, hchoice, E', hE, B, W, hB, hW⟩ :=
    vacuumPlanar_regularProjection_colourBlocks Q P hi (fun v => (hp v).choose_spec) i
  let original := vacuumBarePlanarWords P
  let a' := firstTreeInputWordFamily original
  let lab := firstTreeInputSlotLabel original
  let c t := (label t).2 != 0
  let c' t := !(lab t).2
  have hpos (t : Fin (Fintype.card (FirstTreeInputSlot words))) : x t = (lab (E' t)).1 := by
    obtain ⟨_,hq,hcolour,hmem⟩ := hE t
    have hx' : (x t, decide ((label t).2 = 0)) ∈
        ((P (firstTreeInputSlotEnum words t).1).support : Set HexVertex) := (hx t).2
    have hs : (x t, decide ((label t).2 = 0)) = lab (E' t) :=
      hi _ hx' hmem (Prod.ext ((hx t).1.trans hq.symm) hcolour.symm)
    exact congrArg Prod.fst hs
  let wgt (i j : Fin (Fintype.card (FirstTreeInputSlot words))) :=
    weight (torusFirstStepModeCoordinates (x i) - torusFirstStepModeCoordinates (x j))
  let wgt' (i j : Fin (Fintype.card (FirstTreeInputSlot original))) :=
    weight (torusFirstStepModeCoordinates (lab i).1 - torusFirstStepModeCoordinates (lab j).1)
  let f := physicalVacuumNativeLatticeRow S.family S.member O j
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun t v =>
    f (torusFirstStepModeCoordinates (x t) - torusFirstStepModeCoordinates (x v))
  let C' : Matrix (Fin (Fintype.card (FirstTreeInputSlot original))) _ ℂ := fun t v =>
    f (torusFirstStepModeCoordinates (lab t).1 - torusFirstStepModeCoordinates (lab v).1)
  let buff := firstTreeChoiceRole c i.1.val
  let buff' := firstTreeChoiceRole c' choice.val
  let g := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum buff i.1.property)
  let g' := firstTreeOccurrenceRelabel a' (firstTreeBalancedRoleEnum buff' choice.property)
  have hb : g.blackVertex = g'.blackVertex ∘ B := by
    funext t
    have he := (hE (firstTreeRoleBlackSlot buff i.1.property t)).1
    rw [hB t] at he
    exact he.symm
  have hw : g.whiteVertex = g'.whiteVertex ∘ W := by
    funext t
    have he := (hE (firstTreeRoleWhiteSlot buff i.1.property t)).1
    rw [hW t] at he
    exact he.symm
  have hc :
      C.submatrix (firstTreeRoleBlackSlot buff i.1.property) (firstTreeRoleWhiteSlot buff i.1.property) =
        (C'.submatrix (firstTreeRoleBlackSlot buff' choice.property)
          (firstTreeRoleWhiteSlot buff' choice.property)).submatrix B W := by
    funext t v
    change f (torusFirstStepModeCoordinates (x _) - torusFirstStepModeCoordinates (x _)) =
      f (torusFirstStepModeCoordinates (lab _).1 - torusFirstStepModeCoordinates (lab _).1)
    rw [hpos, hpos, hB, hW]
  have hl :
      Matrix.submatrix (fun t v => (wgt t v : ℂ) * C t v)
        (firstTreeRoleBlackSlot buff i.1.property) (firstTreeRoleWhiteSlot buff i.1.property) =
        (Matrix.submatrix (fun t v => (wgt' t v : ℂ) * C' t v)
          (firstTreeRoleBlackSlot buff' choice.property)
          (firstTreeRoleWhiteSlot buff' choice.property)).submatrix B W := by
    funext t v
    change (wgt (firstTreeRoleBlackSlot buff i.1.property t)
        (firstTreeRoleWhiteSlot buff i.1.property v) : ℂ) * C _ _ =
      (wgt' (firstTreeRoleBlackSlot buff' choice.property (B t))
        (firstTreeRoleWhiteSlot buff' choice.property (W v)) : ℂ) * C' _ _
    dsimp only [wgt, wgt', C, C']
    rw [hpos, hpos, hB, hW]
  let marks := vacuumLiftedSourceEdge T (Subtype.val ∘ e) u.val.val.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P v)
    (sourceAllocatedDirections owner marks v)
  let scal := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ v, amp v)
  have hrow (h : VacuumTorusTupleHistory Q) :
      physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j =
        scal * torusFirstStepBBFCoordinateEntry C a c id id (fun _ => 0) ∅ h :=
    physicalVacuumPlanarCutoffRow_eq_coordinate_of_positions D β ξ hT cut S O e owner p u j x hx h
  have hbare (h : VacuumBarePlanarHistory P) :
      physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        owner u.val.val h j =
        scal * torusFirstStepBBFCoordinateEntry C' a' c' id id (fun _ => 0) ∅ h := rfl
  have hnorm := vacuumPlanar_bbfWeightedCoordinateMass_le_of_colourBlocks a a' c c' C C'
    wgt wgt' (fun _ _ => hweight _) (fun _ _ => hweight _) i choice hchoice B W hb hw hc hl
  simp_rw [hrow, hbare, norm_mul, mul_left_comm _ ‖scal‖, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3


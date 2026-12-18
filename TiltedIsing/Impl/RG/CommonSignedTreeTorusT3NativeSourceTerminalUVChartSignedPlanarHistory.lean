-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftedPlanarRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ReceivingPrimitiveWickOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitPlanarLength

/-! # Signed fast histories on the original planar tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

private theorem liftedOccurrence_eq_of_planarProjection
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge}
    {k m d : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k d) (u : a.Lifts hT)
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hP : ((a.planarLiftEquiv hT u).val.val.val.1) = P)
    (z : HexVertex)
    (j : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1))))
    {v : Fin (k+1)}
    (hv : v = (firstTreeInputWordFamily (physicalTorusOuterWords a.outer.1)).owner j)
    (hproj : (torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)) z =
      firstTreeInputSlotLabel (physicalTorusOuterWords a.outer.1) j)
    (hmem : z ∈ vacuumBarePlanarWords P v) :
    v = (firstTreeInputWordFamily (physicalTorusOuterWords a.outer.1)).owner j ∧
      z = (a.liftedSlot hT u j,
        decide ((firstTreeInputSlotLabel (physicalTorusOuterWords a.outer.1) j).2 = 0)) := by
  refine ⟨hv, ?_⟩
  subst v
  let W := physicalTorusOuterWords a.outer.1
  let label := firstTreeInputSlotLabel W
  let v := (firstTreeInputSlotEnum W j).1
  have hz := (vacuumPlanar_bareWords_mem_iff_support P v z).mp hmem
  have hColour : z.2 = decide ((label j).2 = 0) := by
    have hs := congrArg Prod.snd hproj
    change (if z.2 then (0 : Fin 2) else 1) = (label j).2 at hs
    rw [← hs]
    cases z.2 <;> simp
  have hSite : (z.1 : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label j).1 :=
    ((rgBerezinCoordinateIndex T).symm_apply_eq).mp (congrArg Prod.fst hproj)
  let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
  have hTranslated : P v = lastModeUVTranslateInput (u.val.1 v).val (R.endpoint v) := by
    rw [← hP]
    exact congrArg (fun t => t.1 v)
      (vacuumRegularPlanarTupleFibreEquiv_apply D T hT word a.1 a.2.1
        R.endpoint R.embedded R.projects R.small R.source R.incident R.aligned u)
  have hx := a.liftedSlot_spec hT u j
  have hmem' : (a.liftedSlot hT u j, decide ((label j).2 = 0)) ∈ (P v).support := by
    rw [hTranslated]
    exact hx.2
  exact hi v hz hmem' (Prod.ext (hSite.trans hx.1.symm) hColour)

private theorem selectedSlot_get_of_map {α β : Type*} (f : α → β)
    {l : List α} {l' : List β} (h : l' = l.map f)
    (i : Fin l.length) (j : Fin l'.length) (hij : i.val = j.val) :
    l'.get j = f (l.get i) := by
  subst l'
  simp only [List.get_eq_getElem, List.getElem_map, hij]

private theorem selectedLength_reindex_of_slots {q q' r r' : ℕ}
    (b w : Fin q ≃ Fin q') (d : Matrix (Fin q') (Fin q') ℝ)
    (h : ContractionHistory q r) (h' : ContractionHistory q' r')
    (hb : contractionHistoryBlack h' = (contractionHistoryBlack h).map b)
    (hw : contractionHistoryWhite h' = (contractionHistoryWhite h).map w) :
    vacuumPlanarContractionLength (d.submatrix b w) h = vacuumPlanarContractionLength d h' := by
  have hr : r' = r := by
    simpa only [contractionHistoryBlack_length, List.length_map] using congrArg List.length hb
  subst r'
  rw [vacuumPlanarContractionLength_eq_sum_slots, vacuumPlanarContractionLength_eq_sum_slots]
  apply Finset.sum_congr rfl
  intro i _
  have hB := selectedSlot_get_of_map b hb
    (Fin.cast (contractionHistoryBlack_length h).symm i)
    (Fin.cast (contractionHistoryBlack_length h').symm i) rfl
  have hW := selectedSlot_get_of_map w hw
    (Fin.cast (contractionHistoryWhite_length h).symm i)
    (Fin.cast (contractionHistoryWhite_length h').symm i) rfl
  exact (congrArg₂ d hB hW).symm

/-- The original planar history bijection uses the primitive occurrence
map for the lifted vertices, the deletion lists and the Wick sign. -/
theorem physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u}) :
    let p := vacuumRegularPlanarTupleProject D T hT word owner u
    let P := u.val.val.1
    let a (h : UVNativeTupleHistory p.val) : PhysicalFieldRegularAllocatedHistory D T word k 1 :=
      ⟨owner,p,(h.assign (n := 1) (fun _ => 0)).2⟩
    let lift (h : UVNativeTupleHistory p.val) := ((a h).planarLiftEquiv hT).symm ⟨u,rfl⟩
    let N := physicalTorusOuterWords p.val
    let L := vacuumBarePlanarWords P
    let nat := firstTreeInputWordFamily N
    let plane := firstTreeInputWordFamily L
    let label := firstTreeInputSlotLabel N
    let lab := firstTreeInputSlotLabel L
    let cn l := (label l).2 != 0
    let cl l := !(lab l).2
    ∃ F : Fin (Fintype.card (FirstTreeInputSlot N)) ≃ Fin (Fintype.card (FirstTreeInputSlot L)),
    ∃ G : UVNativeTupleHistory p.val ≃ UVPlaneFastTupleHistory P,
      (∀ h j, plane.owner (F j) = nat.owner j ∧
        lab (F j) = ((a h).liftedSlot hT (lift h) j, decide ((label j).2 = 0))) ∧
      (∀ {q n : ℕ}
        (enumN : Fin (q + q + n) ≃ Fin (Fintype.card (FirstTreeInputSlot N)))
        (enumP : Fin (q + q + n) ≃ Fin (Fintype.card (FirstTreeInputSlot L))),
        let e : Equiv.Perm (Fin (q + q + n)) := enumN.trans (F.trans enumP.symm)
        (firstTreeOccurrenceRelabel nat enumN).wickSign =
          (e.sign : ℂ) * (firstTreeOccurrenceRelabel plane enumP).wickSign) ∧
      torusFirstStepBBFHistorySlotsTransported (a := nat) (a' := plane)
        (colour := cn) (colour' := cl) F G ∧
      ∀ h, (a h).treeLength hT (lift h) ≤
        (∑ v, 2 * ((P v).edges.card : ℝ)) + (G h).selectedLength := by
  intro p P a lift N L nat plane label lab cn cl
  have hproj := (vacuumRegularPlanarTupleProject_eq_iff D T hT word owner u p).mp rfl
  let hi v := (hproj v).choose
  obtain ⟨F, hF, hWick⟩ :=
    physicalT3_regularPrimitive_wickSign_of_lift p.val P hi (fun v => (hproj v).choose_spec)
  have hColour j : (lab (F j)).2 = decide ((label j).2 = 0) := by
    have hs := congrArg Prod.snd (hF j).2
    change (if (lab (F j)).2 then (0 : Fin 2) else 1) = (label j).2 at hs
    rw [← hs]
    cases (lab (F j)).2 <;> simp
  have hc j : cl (F j) = cn j := by
    change (!(lab (F j)).2) = _
    rw [hColour j]
    by_cases he : (label j).2 = 0 <;> simp [cn, he]
  obtain ⟨G, hG⟩ := torusFirstStepBBFHistory_equiv_of_signedSlots
    nat plane cn cl F hc (fun j => (hF j).1)
  have hx h j : plane.owner (F j) = nat.owner j ∧
      lab (F j) = ((a h).liftedSlot hT (lift h) j, decide ((label j).2 = 0)) :=
    liftedOccurrence_eq_of_planarProjection hT (a h) (lift h) P hi
      (congrArg (fun t => t.val.val.val.1) (((a h).planarLiftEquiv hT).apply_symm_apply ⟨u,rfl⟩))
      (lab (F j)) j (hF j).1 (hF j).2
      (List.get_mem (L (plane.owner (F j))) (firstTreeInputSlotEnum L (F j)).2)
  refine ⟨F, G, hx, hWick, hG, ?_⟩
  intro h
  obtain ⟨B, W, A, hB, hW, hA, hTree, hb, hw⟩ := hG h
  let role := firstTreeChoiceRole cn h.1.val
  let role' := firstTreeChoiceRole cl (G h).1.val
  let bs := firstTreeRoleBlackSlot role h.1.property
  let ws := firstTreeRoleWhiteSlot role h.1.property
  let bs' := firstTreeRoleBlackSlot role' (G h).1.property
  let ws' := firstTreeRoleWhiteSlot role' (G h).1.property
  let dist : Matrix (Fin (Fintype.card (FirstTreeInputSlot L))) _ ℝ := fun b d =>
    let z := torusFirstStepModeCoordinates (lab b).1 - torusFirstStepModeCoordinates (lab d).1
    momentumNorm (z.1,z.2)
  have hLength := selectedLength_reindex_of_slots B W
    (dist.submatrix bs' ws') h.2.2.val (G h).2.2.val hb hw
  have hline : (∑ l : (a h).Line, (a h).selectedLength hT (lift h) l) = UVPlaneFastTupleHistory.selectedLength (P := P) (G h) := by
    change _ = vacuumPlanarContractionLength (dist.submatrix bs' ws') (G h).2.2.val
    rw [← hLength, vacuumPlanarContractionLength_eq_sum_slots]
    apply Finset.sum_congr rfl
    intro l _
    have he := (a h).selectedLength_liftedSlot_eq hT (lift h) l
    let b := bs (jetKernelOneStepHistoryBlackEmbedding h.2.2.val l)
    let w := ws (jetKernelOneStepHistoryWhiteEmbedding h.2.2.val l)
    let z := torusFirstStepModeCoordinates ((a h).liftedSlot hT (lift h) b) -
      torusFirstStepModeCoordinates ((a h).liftedSlot hT (lift h) w)
    change (a h).selectedLength hT (lift h) l = momentumNorm (z.1,z.2) at he
    rw [he]
    let ib := jetKernelOneStepHistoryBlackEmbedding h.2.2.val l
    let iw := jetKernelOneStepHistoryWhiteEmbedding h.2.2.val l
    let measure (x y : HexCoord) :=
      let z := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y
      momentumNorm (z.1,z.2)
    change measure ((a h).liftedSlot hT (lift h) b) ((a h).liftedSlot hT (lift h) w) =
      measure (lab (bs' (B ib))).1 (lab (ws' (W iw))).1
    have heB : (lab (bs' (B ib))).1 = (a h).liftedSlot hT (lift h) b :=
      (congrArg (fun i => (lab i).1) (hB ib)).symm.trans (congrArg Prod.fst (hx h b).2)
    have heW : (lab (ws' (W iw))).1 = (a h).liftedSlot hT (lift h) w :=
      (congrArg (fun i => (lab i).1) (hW iw)).symm.trans (congrArg Prod.fst (hx h w).2)
    exact (congrArg₂ measure heB heW).symm
  unfold PhysicalFieldRegularAllocatedHistory.treeLength
  rw [hline]
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro v _
  have hv := (a h).connectingLength_le_planarSize hT (lift h) v
  have ht : ((a h).planarLiftEquiv hT (lift h)).val.val.val.1 = P :=
    congrArg (fun t => t.val.val.val.1) (((a h).planarLiftEquiv hT).apply_symm_apply ⟨u,rfl⟩)
  change _ ≤ 2 * ((((a h).planarLiftEquiv hT (lift h)).val.val.val.1 v).edges.card : ℝ) at hv
  rw [ht] at hv
  exact hv

end TiltedIsing.Impl.RG.Packet3

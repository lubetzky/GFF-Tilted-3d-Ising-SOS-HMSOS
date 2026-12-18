-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageHistoryMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitPlanarTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarHistoryIndex
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitPlanarLength
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularLift

/-! # Reindexing fast histories before assigning emitted fields -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

private theorem fastHistoryEmbedding_of_slots
    {V : Type*} [Fintype V] [LinearOrder V] {N M : ℕ}
    (a : GaussianOccurrenceFamily V N) (a' : GaussianOccurrenceFamily V M)
    (colour : Fin N → Bool) (colour' : Fin M → Bool)
    (e : Fin N ≃ Fin M) (hc : ∀ j, colour' (e j) = colour j)
    (ho : ∀ j, a'.owner (e j) = a.owner j) :
    ∃ E : TorusFirstStepBBFHistoryIndex a colour ↪ TorusFirstStepBBFHistoryIndex a' colour',
      ∀ i,
        let r := firstTreeChoiceRole colour i.1.val
        let s := firstTreeChoiceRole colour' (E i).1.val
        ∃ A : Fin (firstTreeRoleCount r .external) ≃ Fin (firstTreeRoleCount s .external),
          (∀ j, e (firstTreeRoleExternalSlot r i.1.property j) =
            firstTreeRoleExternalSlot s (E i).1.property (A j)) ∧
          ∀ d : Matrix (Fin M) (Fin M) ℝ,
            vacuumPlanarContractionLength
              (d.submatrix (e ∘ firstTreeRoleBlackSlot r i.1.property)
                (e ∘ firstTreeRoleWhiteSlot r i.1.property)) i.2.2.val =
            vacuumPlanarContractionLength
              (d.submatrix (firstTreeRoleBlackSlot s (E i).1.property)
                (firstTreeRoleWhiteSlot s (E i).1.property)) (E i).2.2.val := by
  obtain ⟨choice, hChoice⟩ := physicalField_choiceEmbedding_of_slotEquiv colour colour' e hc
  choose B W A hSlots using hChoice
  let r (i : TorusFirstStepBBFChoice colour) := firstTreeChoiceRole colour i.val
  let s (i : TorusFirstStepBBFChoice colour) := firstTreeChoiceRole colour' (choice i).val
  let f i := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum (r i) i.property)
  let g i := firstTreeOccurrenceRelabel a' (firstTreeBalancedRoleEnum (s i) (choice i).property)
  have hB i : (f i).blackVertex = (g i).blackVertex ∘ B i := by
    funext j
    change a.owner (firstTreeRoleBlackSlot (r i) i.property j) =
      a'.owner (firstTreeRoleBlackSlot (s i) (choice i).property (B i j))
    rw [← (hSlots i).1 j, ho]
  have hW i : (f i).whiteVertex = (g i).whiteVertex ∘ W i := by
    funext j
    change a.owner (firstTreeRoleWhiteSlot (r i) i.property j) =
      a'.owner (firstTreeRoleWhiteSlot (s i) (choice i).property (W i j))
    rw [← (hSlots i).2.1 j, ho]
  let Tree := {S : Finset (ForestPair V) // S ∈ wickSpanningTrees}
  choose hist hh using fun (i : TorusFirstStepBBFChoice colour) (S : Tree) =>
    physicalField_historyEmbedding_of_colourEquivs S.val (B i) (W i)
      (g i).blackVertex (g i).whiteVertex (f i).blackVertex (f i).whiteVertex (hB i) (hW i)
  let move (i : TorusFirstStepBBFHistoryIndex a colour) : TorusFirstStepBBFHistoryIndex a' colour' :=
    ⟨choice i.1, i.2.1, hist i.1 i.2.1 i.2.2⟩
  have hinj : Function.Injective move := by
    rintro ⟨i, S, h⟩ ⟨j, U, k⟩ he
    obtain rfl : i = j := choice.injective (congrArg Sigma.fst he)
    have he := eq_of_heq (Sigma.mk.inj he).2
    obtain rfl : S = U := congrArg Sigma.fst he
    obtain rfl : h = k := (hist i S).injective (eq_of_heq (Sigma.mk.inj he).2)
    rfl
  refine ⟨⟨move, hinj⟩, ?_⟩
  rintro ⟨i, S, h⟩
  refine ⟨A i, (hSlots i).2.2, fun d => ?_⟩
  let D := d.submatrix (firstTreeRoleBlackSlot (s i) (choice i).property)
    (firstTreeRoleWhiteSlot (s i) (choice i).property)
  have hd : d.submatrix (e ∘ firstTreeRoleBlackSlot (r i) i.property)
      (e ∘ firstTreeRoleWhiteSlot (r i) i.property) = D.submatrix (B i) (W i) := by
    funext j l
    exact congrArg₂ d ((hSlots i).1 j) ((hSlots i).2.1 l)
  change vacuumPlanarContractionLength (d.submatrix _ _) h.val =
    vacuumPlanarContractionLength D (hist i S h).val
  rw [hd]
  exact (hh i S h).2 D

/-- Original slot transport covers every unassigned fast history on both
carriers. It preserves the selected path length and identifies each
emitted slot with its original label on the target word. -/
theorem torusFirstStepBBFHistory_equiv_of_slotEquiv
    {V : Type*} [Fintype V] [LinearOrder V] {N M : ℕ}
    (a : GaussianOccurrenceFamily V N) (a' : GaussianOccurrenceFamily V M)
    (colour : Fin N → Bool) (colour' : Fin M → Bool)
    (e : Fin N ≃ Fin M) (hc : ∀ j, colour' (e j) = colour j)
    (ho : ∀ j, a'.owner (e j) = a.owner j) :
    ∃ E : TorusFirstStepBBFHistoryIndex a colour ≃ TorusFirstStepBBFHistoryIndex a' colour',
      ∀ i,
        let r := firstTreeChoiceRole colour i.1.val
        let s := firstTreeChoiceRole colour' (E i).1.val
        ∃ A : Fin (firstTreeRoleCount r .external) ≃ Fin (firstTreeRoleCount s .external),
          (∀ j, e (firstTreeRoleExternalSlot r i.1.property j) =
            firstTreeRoleExternalSlot s (E i).1.property (A j)) ∧
          ∀ d : Matrix (Fin M) (Fin M) ℝ,
            vacuumPlanarContractionLength
              (d.submatrix (e ∘ firstTreeRoleBlackSlot r i.1.property)
                (e ∘ firstTreeRoleWhiteSlot r i.1.property)) i.2.2.val =
            vacuumPlanarContractionLength
              (d.submatrix (firstTreeRoleBlackSlot s (E i).1.property)
                (firstTreeRoleWhiteSlot s (E i).1.property)) (E i).2.2.val := by
  obtain ⟨f, hf⟩ := fastHistoryEmbedding_of_slots a a' colour colour' e hc ho
  have hc' j : colour (e.symm j) = colour' j := by simpa using (hc (e.symm j)).symm
  have ho' j : a.owner (e.symm j) = a'.owner j := by simpa using (ho (e.symm j)).symm
  obtain ⟨g, -⟩ := fastHistoryEmbedding_of_slots a' a colour' colour e.symm hc' ho'
  have hcard := le_antisymm (Fintype.card_le_of_injective f f.injective)
    (Fintype.card_le_of_injective g g.injective)
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, hcard⟩)
  exact ⟨E, hf⟩

/-- A fixed regular planar tuple accounts for every bare fast history of
its quotient projection. Transport preserves the emitted occurrence
and bounds the lifted tree length by the selected line length and
original endpoint sizes. -/
theorem physicalFieldRegularPlaneFastHistory_equiv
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
    ∃ E : UVNativeTupleHistory p.val ≃ UVPlaneFastTupleHistory P, ∀ h,
      (∃ A : Fin h.degree ≃ Fin (E h).degree, ∀ j,
        ((E h).emitter (A j)).1 = (h.emitter j).1 ∧
        quotientHex (rgPeriodLattice T.basis) ((E h).emitter (A j)).2 = (h.emitter j).2) ∧
      (a h).treeLength hT (lift h) ≤
        (∑ v, 2 * ((P v).edges.card : ℝ)) + (E h).selectedLength := by
  intro p P a lift
  let N := physicalTorusOuterWords p.val
  let L := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel N
  let lab := firstTreeInputSlotLabel L
  let cn l := (label l).2 != 0
  let cl l := !(lab l).2
  have hproj := (vacuumRegularPlanarTupleProject_eq_iff D T hT word owner u p).mp rfl
  let hi v := (hproj v).choose
  obtain ⟨F,hF⟩ := vacuumPlanar_regularProjection_originalPositions p.val P hi (fun v => (hproj v).choose_spec)
  have hcolour l : (lab (F l)).2 = decide ((label l).2 = 0) := (hF l).2.2.1
  have hc l : cl (F l) = cn l := by
    change (!(lab (F l)).2) = _
    rw [hcolour l]
    by_cases he : (label l).2 = 0 <;> simp [cn,he]
  obtain ⟨G,hG⟩ := torusFirstStepBBFHistory_equiv_of_slotEquiv
    (firstTreeInputWordFamily N) (firstTreeInputWordFamily L) cn cl F hc (fun l => (hF l).1)
  change UVNativeTupleHistory p.val ≃ UVPlaneFastTupleHistory P at G
  have ht (h : UVNativeTupleHistory p.val) : ((a h).planarLiftEquiv hT (lift h)).val.val = u.val :=
    congrArg (fun t => t.val.val) (((a h).planarLiftEquiv hT).apply_symm_apply ⟨u,rfl⟩)
  have hx (h : UVNativeTupleHistory p.val) (l : Fin (Fintype.card (FirstTreeInputSlot N))) :
      (a h).liftedSlot hT (lift h) l = (lab (F l)).1 := by
    let Hx := (a h).liftedSlot_spec hT (lift h) l
    let v := (firstTreeInputSlotEnum N l).1
    have hP : lastModeUVTranslateInput ((lift h).val.1 v).val
        ((vacuumRegularLiftReference D T hT word owner p).endpoint v) = P v :=
      congrArg (fun t => t.val.1 v) (ht h)
    have hm : ((a h).liftedSlot hT (lift h) l, decide ((label l).2 = 0)) ∈ (P v).support := by
      rw [← hP]
      exact Hx.2
    exact congrArg Prod.fst (hi v hm (hF l).2.2.2
      (Prod.ext (Hx.1.trans (hF l).2.1.symm) (hcolour l).symm))
  refine ⟨G, fun h => ?_⟩
  obtain ⟨A,hSlots,hLen⟩ := hG h
  let role := firstTreeChoiceRole cn h.1.val
  let bs := firstTreeRoleBlackSlot role h.1.property
  let ws := firstTreeRoleWhiteSlot role h.1.property
  let es := firstTreeRoleExternalSlot role h.1.property
  let dist : Matrix (Fin (Fintype.card (FirstTreeInputSlot L))) _ ℝ := fun b d =>
    let z := torusFirstStepModeCoordinates (lab b).1 - torusFirstStepModeCoordinates (lab d).1
    momentumNorm (z.1,z.2)
  constructor
  · refine ⟨A,fun j => ?_⟩
    have he := hF (es j)
    rw [hSlots j] at he
    exact ⟨he.1, Prod.ext he.2.1 he.2.2.1⟩
  · have hline : (∑ l : (a h).Line, (a h).selectedLength hT (lift h) l) =
        (G h).selectedLength := by
      change _ = vacuumPlanarContractionLength (dist.submatrix _ _) (G h).2.2.val
      rw [← hLen dist, vacuumPlanarContractionLength_eq_sum_slots]
      apply Finset.sum_congr rfl
      intro l _
      have he := (a h).selectedLength_liftedSlot_eq hT (lift h) l
      let b := bs (jetKernelOneStepHistoryBlackEmbedding h.2.2.val l)
      let w := ws (jetKernelOneStepHistoryWhiteEmbedding h.2.2.val l)
      let z := torusFirstStepModeCoordinates ((a h).liftedSlot hT (lift h) b) -
        torusFirstStepModeCoordinates ((a h).liftedSlot hT (lift h) w)
      change (a h).selectedLength hT (lift h) l = momentumNorm (z.1,z.2) at he
      rw [he]
      unfold z
      rw [hx h b, hx h w]
      rfl
    unfold PhysicalFieldRegularAllocatedHistory.treeLength
    rw [hline]
    refine add_le_add ?_ le_rfl
    apply Finset.sum_le_sum
    intro v _
    have hv := (a h).connectingLength_le_planarSize hT (lift h) v
    change _ ≤ 2 * ((((a h).planarLiftEquiv hT (lift h)).val.val.val.1 v).edges.card : ℝ) at hv
    rw [ht h] at hv
    exact hv

end TiltedIsing.Impl.RG.Packet3

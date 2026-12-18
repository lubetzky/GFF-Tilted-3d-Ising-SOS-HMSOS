-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPairedSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPairedSlots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularRoles
import Mathlib.Tactic

/-! # Selected entropy patches on the complete regular vacuum lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- The projection of the planar entropy patch on a regular endpoint.
This also projects the identity patch on a free-source edge. -/
@[expose] noncomputable def vacuumFirstChange_projectPatch
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Bool)
    (P : TorusFirstTreesPlanarInput)
    (hP : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex)) :
    RGTorusPatchSupport T (vacuumPlanarInputPatch L M fat P).1
      (vacuumPlanarInputPatch L M fat P).2.1 := by
  let K := (vacuumPlanarInputPatch L M fat P).2.2
  let π := quotientHex (rgPeriodLattice T.basis)
  refine ⟨fun i => ⟨π (blackVertex (K.black i)),rfl⟩,
    fun i => ⟨π (whiteVertex (K.white i)),rfl⟩, ?_,?_,K.patch⟩
  · intro a b h
    have hs i := (vacuumPlanarInputPatch_mem_support L M fat P i).2
    exact K.black_injective (congrArg Prod.fst (hP (hs a) (hs b) (congrArg Subtype.val h)))
  · intro a b h
    have hs i := (vacuumPlanarInputPatch_mem_support L M fat P i).1
    exact K.white_injective (congrArg Prod.fst (hP (hs a) (hs b) (congrArg Subtype.val h)))

/-- The selected patch slots match the two colour blocks of the actual
quotient history and the positions on its fixed complete reference lift.
The equivalences preserve the endpoint of every occurrence. -/
theorem physicalVacuumFirstChange_regularPairedSlots
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (k+1) → Bool) :
    let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
    let i := a.outer
    let words := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let x := vacuumRegularReferenceSlot a R
    let patch v := vacuumPlanarInputPatch L M (fat v) (R.endpoint v)
    let q := firstTreeRoleCount role .fastBlack
    ∃ (white black : Fin q ≃ Σ v, Fin (patch v).1),
      (∀ j, (white j).1 = f.blackVertex j ∧
        (patch (white j).1).2.2.white (white j).2 = x (bs j)) ∧
      (∀ j, (black j).1 = f.whiteVertex j ∧
        (patch (black j).1).2.2.black (black j).2 = x (ws j)) := by
  classical
  intro R i words label role f bs ws x patch q
  let P := R.endpoint
  let la := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
  let qf := firstTreeInputWordFamily words
  let a₀ := firstTreeInputWordFamily (vacuumBarePlanarWords P)
  obtain ⟨S,hS,E₀,hE,B,W,hB,hW⟩ := vacuumPlanar_regularProjection_colourBlocks i.1 P
    R.embedded R.projects i.2
  let ra := firstTreeChoiceRole (fun l => !(la l).2) S.val
  let ba := S.property
  let Wa := firstTreeRoleFibreEnum ra .fastBlack rfl
  let Ba := firstTreeRoleFibreEnum ra .fastWhite ba
  obtain ⟨ew,hw⟩ := vacuumPlanar_roleFibrePatch P L M fat S.val hS false
  obtain ⟨eb,hb⟩ := vacuumPlanar_roleFibrePatch P L M fat S.val hS true
  let ew' := B.trans (Wa.trans ew)
  let eb' := W.trans (Ba.trans eb)
  have hwSlot (j : Fin q) : (Wa (B j)).val = E₀ (bs j) := by
    rw [hB]
    simp [Wa, firstTreeRoleBlackSlot, firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv,
      Equiv.sigmaFiberEquiv]
    rfl
  have hbSlot (j : Fin q) : (Ba (W j)).val = E₀ (ws j) := by
    rw [hW]
    simp only [firstTreeRoleWhiteSlot, firstTreeBalancedRoleEnum, Equiv.trans_apply,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Sum.map_inl, Sum.map_inr]
    rfl
  have hslot (l : Fin (Fintype.card (FirstTreeInputSlot words))) :
      (la (E₀ l)).1 = x l := by
    have h := (physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
      i P R.embedded R.projects).choose_spec 0
    have hx := h.1 l
    have ht (v : Fin (k+1)) : (lastModeUVTranslateInput 0 (P v)).support = (P v).support := by
      rw [lastModeUVTranslateInput_support]
      have hz : translateHex (0 : HexCoord) = id := by funext z; simp [translateHex]
      rw [hz,Finset.image_id]
    have hx' : ((x l : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
        rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (qf.owner l)).support : Set HexVertex) := by
      simp only [Pi.zero_apply, AddSubgroup.coe_zero, add_zero, ht] at hx
      exact hx
    have hq : quotientHex (rgPeriodLattice T.basis) (la (E₀ l)) =
        quotientHex (rgPeriodLattice T.basis) (x l, decide ((label l).2 = 0)) :=
      Prod.ext ((hE l).2.1.trans hx'.1.symm) (hE l).2.2.1
    exact congrArg Prod.fst (R.embedded (qf.owner l) (hE l).2.2.2 hx'.2 hq)
  refine ⟨ew',eb',fun j => ?_,fun j => ?_⟩
  · have hwj : (ew' j).1 = a₀.owner (E₀ (bs j)) ∧
        whiteVertex ((patch (ew' j).1).2.2.white (ew' j).2) = la (E₀ (bs j)) := by
      simpa only [ew',Equiv.trans_apply,hwSlot,vacuumPlanarPatchSite,Bool.false_eq_true,ite_false]
        using hw (Wa (B j))
    exact ⟨hwj.1.trans (hE (bs j)).1,
      (congrArg Prod.fst hwj.2).trans (hslot (bs j))⟩
  · have hbj : (eb' j).1 = a₀.owner (E₀ (ws j)) ∧
        blackVertex ((patch (eb' j).1).2.2.black (eb' j).2) = la (E₀ (ws j)) := by
      simpa only [eb',Equiv.trans_apply,hbSlot,vacuumPlanarPatchSite,ite_true]
        using hb (Ba (W j))
    exact ⟨hbj.1.trans (hE (ws j)).1,
      (congrArg Prod.fst hbj.2).trans (hslot (ws j))⟩

/-- The incomplete rows are exactly the disjoint union of the
ordinary residual sets, in the same occurrence order. -/
theorem vacuumFirstChange_patchResidual_card
    {V : Type*} [Fintype V] {q : ℕ} {n t : V → ℕ}
    (K : ∀ v, SelectedPatchSupport (n v) (t v)) (e : Fin q ≃ Σ v, Fin (n v)) :
    (by classical exact (Finset.univ.filter fun a => ¬(K (e a).1).IsInterior (e a).2).card) =
      ∑ v, Fintype.card (K v).Residual := by
  classical
  let p (v : Σ v, Fin (n v)) := ¬(K v.1).IsInterior v.2
  let F : {v : (Σ v, Fin (n v)) // p v} ≃ Σ v, (K v).Residual :=
    { toFun := fun l => ⟨l.val.1,⟨l.val.2,l.property⟩⟩
      invFun := fun l => ⟨⟨l.1,l.2.val⟩,l.2.property⟩
      left_inv := fun ⟨⟨_,_⟩,_⟩ => rfl
      right_inv := fun ⟨_,⟨_,_⟩⟩ => rfl }
  let E : {a : Fin q // p (e a)} ≃ {v : (Σ v, Fin (n v)) // p v} :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  rw [← Fintype.card_subtype (fun a => p (e a)), Fintype.card_congr (E.trans F), Fintype.card_sigma]

/-- A complete planar left stencil remains complete after translating
the entire endpoint by its common lift. -/
theorem vacuumFirstChange_patchInterior_translate
    {n t : ℕ} (K : SelectedPatchSupport n t) (z : HexCoord) (l : Fin n)
    (hl : K.IsInterior l) :
    K.patch l ≠ none ∧ ∀ d, ∃ l', K.patch l' = K.patch l ∧
      K.white l' + z = K.black l + z + honeycombOffset d := by
  refine ⟨hl.1,fun d => ?_⟩
  have hoff (x : HexCoord) : honeycombNeighborCoord x d = x + honeycombOffset d := by
    fin_cases d <;> simp [honeycombNeighborCoord,honeycombOffset,sub_eq_add_neg]
  obtain ⟨l',hpatch,hpos⟩ := hl.2 d
  refine ⟨l',hpatch,?_⟩
  rw [hpos,hoff]
  abel

end TiltedIsing.Impl.RG.Packet3


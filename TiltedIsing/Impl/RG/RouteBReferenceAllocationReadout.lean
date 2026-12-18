-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumDatum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVWickOrder
import Mathlib.Tactic

/-! # Matching the plane and sampled scalar Wick field slots at every source order -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

/-- A plane cut slot indexes exactly one slot in the corresponding empty-retained
Item 5 role fibre. -/
noncomputable def packet9RouteBVacuumCutEquiv {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    {f : Fin (d.r+1) → ℕ} (hfields : ∀ i, f i = d.fields i) (c : Bool) :
    Fin d.q ≃ {x : Fin (Fintype.card (JetKernelOneStepInputSlots f)) //
      jetKernelOneStepInputRole
        (e := 0) (fun _ => ⟨∅, rfl⟩)
        (fun i k => jetKernelOneStepColorRepresentative
          (d.legs i (Fin.cast (hfields i) k)).1.2) x =
      (if c then .fastBlack else .fastWhite)} := by
  classical
  let E : JetKernelOneStepInputSlots f ≃ JetKernelOneStepInputSlots d.fields :=
    Equiv.sigmaCongrRight (fun i => finCongr (hfields i))
  let S := E.symm.trans (jetKernelOneStepInputEnum f)
  let role := jetKernelOneStepInputRole
    (e := 0) (fun _ => ⟨∅, rfl⟩)
    (fun i k => jetKernelOneStepColorRepresentative
      (d.legs i (Fin.cast (hfields i) k)).1.2)
  let target : FirstTreeFieldRole := if c then .fastBlack else .fastWhite
  have hrole (z : JetKernelOneStepInputSlots d.fields) :
      role (S z) = target ↔ (d.legs z.1 z.2).1.2 = c := by
    cases z with
    | mk i k =>
      change role (jetKernelOneStepInputEnum f (E.symm ⟨i,k⟩)) = target ↔ _
      unfold role jetKernelOneStepInputRole
      rw [Equiv.symm_apply_apply]
      have hE : E.symm ⟨i,k⟩ = ⟨i, Fin.cast (hfields i).symm k⟩ := rfl
      rw [hE]
      dsimp only
      have hcast : Fin.cast (hfields i) (Fin.cast (hfields i).symm k) = k := Fin.ext rfl
      simp only [hcast, Finset.notMem_empty, ite_false, target]
      cases c <;> cases (d.legs i k).1.2 <;>
        simp [jetKernelOneStepColorRepresentative]
  let cut (k : Fin d.q) : Fin d.q ⊕ (Fin d.q ⊕ Fin 0) :=
    if c then .inl k else .inr (.inl k)
  have hcut (k : Fin d.q) : (d.legs (d.pick (cut k)).1 (d.pick (cut k)).2).1.2 = c := by
    cases c
    · exact d.white k
    · exact d.black k
  let H : Fin d.q → {x // role x = target} :=
    fun k => ⟨S (d.pick (cut k)), (hrole _).2 (hcut k)⟩
  have hH : Function.Bijective H := by
    constructor
    · intro k l h
      have hl := d.pick.injective (S.injective (congrArg Subtype.val h))
      cases c <;> simpa [cut] using hl
    · intro x
      let z := d.pick.symm (S.symm x.val)
      have hz : S (d.pick z) = x.val := by simp [z]
      have hl := (hrole (d.pick z)).1 (hz ▸ x.property)
      cases h : z with
      | inl k =>
        rw [h] at hl
        have hc : c = true := hl.symm.trans (d.black k)
        refine ⟨k, Subtype.ext ?_⟩
        rw [h] at hz
        simpa [H, cut, hc] using hz
      | inr s =>
        cases s with
        | inl k =>
          rw [h] at hl
          have hc : c = false := hl.symm.trans (d.white k)
          refine ⟨k, Subtype.ext ?_⟩
          rw [h] at hz
          simpa [H, cut, hc] using hz
        | inr k => exact Fin.elim0 k
  exact Equiv.ofBijective H hH

/-- The equivalence preserves the original field address and its vertex. -/
theorem packet9RouteBVacuumCutEquiv_val {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    {f : Fin (d.r+1) → ℕ} (hfields : ∀ i, f i = d.fields i) (c : Bool) (k : Fin d.q) :
    (packet9RouteBVacuumCutEquiv d hfields c k).val =
      jetKernelOneStepInputEnum f
        ((Equiv.sigmaCongrRight (fun i => finCongr (hfields i))).symm
          (d.pick (if c then .inl k else .inr (.inl k)))) := by
  unfold packet9RouteBVacuumCutEquiv
  rfl

private theorem vacuumShape_roleCount {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    {f : Fin (d.r+1) → ℕ} (hfields : ∀ i, f i = d.fields i) (c : Bool) :
    firstTreeRoleCount
      (jetKernelOneStepInputRole
        (e := 0) (fun _ => ⟨∅, rfl⟩)
        (fun i k => jetKernelOneStepColorRepresentative
          (d.legs i (Fin.cast (hfields i) k)).1.2))
      (if c then .fastBlack else .fastWhite) = d.q :=
  (Fintype.card_congr (packet9RouteBVacuumCutEquiv d hfields c)).symm.trans (Fintype.card_fin _)

private theorem vacuumShape_degree {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) (i : Fin (d.r+1)) :
    d.fields i - 2 + 2 = d.fields i := by
  obtain ⟨k, hk⟩ := d.fields_even i
  have hp := d.fields_positive i
  omega

/-- A selected vacuum shape has an Item 5 datum with the same complete degrees
and black/white slot colours. In particular, both cut fibres have size (q). -/
noncomputable def packet9RouteBVacuumDatum {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    SourceRGVacuumColorDatum (d.r+1) := by
  classical
  let hf := vacuumShape_degree d
  exact {
    arity_pos := Nat.succ_pos _
    degree := fun i => d.fields i - 2
    retained := 0
    selection := fun _ => ⟨∅, rfl⟩
    color := fun i k => (d.legs i (Fin.cast (hf i) k)).1.2
    balanced := (vacuumShape_roleCount d hf false).trans (vacuumShape_roleCount d hf true).symm
    vacuum := by rw [jetKernelOneStepInputRole_external_count]; simp
    even := fun i => (hf i).symm ▸ d.fields_even i }

/-- The Item 5 degree code gives the actual complete plane valence. -/
theorem packet9RouteBVacuumDatum_degree {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) (i : Fin (d.r+1)) :
    (packet9RouteBVacuumDatum d).degree i + 2 = d.fields i := by
  unfold packet9RouteBVacuumDatum
  exact vacuumShape_degree d i

/-- The Wick colour at a datum address is the colour at the same
address of the complete plane field word. -/
theorem packet9RouteBVacuumDatum_color {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (i : Fin (d.r + 1)) (k : Fin ((packet9RouteBVacuumDatum d).degree i + 2)) :
    (packet9RouteBVacuumDatum d).color i k =
      (d.legs i (Fin.cast (packet9RouteBVacuumDatum_degree d i) k)).1.2 := by
  unfold packet9RouteBVacuumDatum
  rfl

/-- The Item 5 number of contractions equals the plane cut size. -/
theorem packet9RouteBVacuumDatum_pairs {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    Packet3.vacuumPairs (packet9RouteBVacuumDatum d) = d.q := by
  unfold packet9RouteBVacuumDatum
  exact vacuumShape_roleCount d (vacuumShape_degree d) true

/-- Reindex the plane cut order by the canonical Item 5 role enumeration
without requiring either enumeration to choose the other's order. -/
theorem packet9RouteBVacuumCut_canonicalOrder {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    {f : Fin (d.r+1) → ℕ} (hfields : ∀ i, f i = d.fields i) (c : Bool) :
    let role := jetKernelOneStepInputRole (e := 0) (fun _ => ⟨∅, rfl⟩)
      (fun i k => jetKernelOneStepColorRepresentative
        (d.legs i (Fin.cast (hfields i) k)).1.2)
    let target : FirstTreeFieldRole := if c then .fastBlack else .fastWhite
    ∃ hCard : firstTreeRoleCount role target = d.q,
      ∃ π : Equiv.Perm (Fin d.q), ∀ k,
        (firstTreeRoleFibreEnum role target hCard (π k)).val =
          jetKernelOneStepInputEnum f
            ((Equiv.sigmaCongrRight (fun i => finCongr (hfields i))).symm
              (d.pick (if c then .inl k else .inr (.inl k)))) := by
  intro role target
  let h := vacuumShape_roleCount d hfields c
  let enum := firstTreeRoleFibreEnum role target h
  let E := packet9RouteBVacuumCutEquiv d hfields c
  refine ⟨h, E.trans enum.symm, fun k => ?_⟩
  change (enum (enum.symm (E k))).val = _
  rw [Equiv.apply_symm_apply]
  exact packet9RouteBVacuumCutEquiv_val d hfields c k

private theorem occurrenceFamily_eq_of_words_owner
    {r n : ℕ} (A B : GaussianOccurrenceFamily (Fin r) n)
    (hw : A.words = B.words) (ho : A.owner = B.owner) : A = B := by
  cases A
  cases B
  cases hw
  cases ho
  rfl

/-- The two vacuum cut bijections transport the original vertex words and the
Wick sign, including the change to the canonical Item 5 colour order. -/
theorem packet9RouteBVacuumDatum_cutSigns {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    let V := packet9RouteBVacuumDatum d
    let Q := Packet3.vacuumPairs V
    let t := firstTreeRoleCount (jetKernelOneStepInputRole V.selection
      (fun i k => jetKernelOneStepColorRepresentative (V.color i k))) .external
    ∃ (b w : Fin d.q ≃ Fin Q) (e : Fin (d.q + d.q + 0) ≃ Fin (Q + Q + t)),
      selectedPlaneOccurrenceFamily d = firstTreeOccurrenceRelabel V.family e ∧
      (∀ j, e (slotEnum d.q 0 (.inl j)) = slotEnum Q t (.inl (b j))) ∧
      (∀ j, e (slotEnum d.q 0 (.inr (.inl j))) = slotEnum Q t (.inr (.inl (w j)))) ∧
      (selectedPlaneOccurrenceFamily d).wickSign *
        ((Equiv.Perm.sign (b.trans (finCongr (packet9RouteBVacuumDatum_pairs d))) : ℂ) *
         (Equiv.Perm.sign (w.trans (finCongr (packet9RouteBVacuumDatum_pairs d))) : ℂ)) =
        V.family.wickSign := by
  classical
  intro V Q t
  let f i := V.degree i + 2
  let hf := packet9RouteBVacuumDatum_degree d
  let W : JetKernelOneStepInputSlots f ≃ JetKernelOneStepInputSlots d.fields :=
    Equiv.sigmaCongrRight (fun i => finCongr (hf i))
  let P := (slotEnum d.q 0).symm.trans d.pick
  let role := jetKernelOneStepInputRole V.selection
    (fun i k => jetKernelOneStepColorRepresentative (V.color i k))
  let C := firstTreeBalancedRoleEnum role V.balanced
  let e := (P.trans W.symm).trans ((jetKernelOneStepInputEnum f).trans C.symm)
  let b := (packet9RouteBVacuumCutEquiv d hf true).trans
    (firstTreeRoleFibreEnum role .fastBlack rfl).symm
  let w := (packet9RouteBVacuumCutEquiv d hf false).trans
    (firstTreeRoleFibreEnum role .fastWhite V.balanced).symm
  have hb (j : Fin d.q) : e (slotEnum d.q 0 (.inl j)) = slotEnum Q t (.inl (b j)) := by
    apply C.injective
    calc
      C (e (slotEnum d.q 0 (.inl j))) = (packet9RouteBVacuumCutEquiv d hf true j).val := by
        simpa only [e, P, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
          Bool.true_eq, ite_true] using (packet9RouteBVacuumCutEquiv_val d hf true j).symm
      _ = C (slotEnum Q t (.inl (b j))) := by
        rw [slotEnum_inl]
        change _ = C (Fin.castAdd (firstTreeRoleCount role .external)
          (Fin.castAdd (firstTreeRoleCount role .fastBlack) (b j)))
        simp only [C, firstTreeBalancedRoleEnum, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl]
        change _ = (firstTreeRoleFibreEnum role .fastBlack rfl (b j)).val
        exact congrArg Subtype.val
          ((firstTreeRoleFibreEnum role .fastBlack rfl).apply_symm_apply
            (packet9RouteBVacuumCutEquiv d hf true j)).symm
  have hw (j : Fin d.q) :
      e (slotEnum d.q 0 (.inr (.inl j))) = slotEnum Q t (.inr (.inl (w j))) := by
    apply C.injective
    calc
      C (e (slotEnum d.q 0 (.inr (.inl j)))) = (packet9RouteBVacuumCutEquiv d hf false j).val := by
        simpa only [e, P, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
          Bool.false_eq_true, ite_false] using (packet9RouteBVacuumCutEquiv_val d hf false j).symm
      _ = C (slotEnum Q t (.inr (.inl (w j)))) := by
        rw [slotEnum_inr_inl]
        change _ = C (Fin.castAdd (firstTreeRoleCount role .external)
          (Fin.natAdd (firstTreeRoleCount role .fastBlack) (w j)))
        simp only [C, firstTreeBalancedRoleEnum, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
        change _ = (firstTreeRoleFibreEnum role .fastWhite V.balanced (w j)).val
        exact congrArg Subtype.val
          ((firstTreeRoleFibreEnum role .fastWhite V.balanced).apply_symm_apply
            (packet9RouteBVacuumCutEquiv d hf false j)).symm
  have hwords (i : Fin (d.r + 1)) : (selectedPlaneOccurrenceFamily d).words i =
      (V.family.words i).map e.symm := by
    change _ = ((List.ofFn fun k : Fin (f i) =>
      jetKernelOneStepInputEnum f ⟨i,k⟩).map C.symm).map e.symm
    rw [routeBSelectedPlaneFamily_words, List.map_map, List.map_ofFn, List.ofFn_congr (hf i)]
    congr 1
    funext k
    simp [e, P, W]
  have hrel : selectedPlaneOccurrenceFamily d = firstTreeOccurrenceRelabel V.family e := by
    have ho : (selectedPlaneOccurrenceFamily d).owner =
        (firstTreeOccurrenceRelabel V.family e).owner := by
      funext k
      change ((jetKernelOneStepInputEnum d.fields).symm
          (jetKernelOneStepInputEnum d.fields (P k))).1 =
        ((jetKernelOneStepInputEnum f).symm (C (e k))).1
      simp [e, W]
      rfl
    exact occurrenceFamily_eq_of_words_owner _ _ (funext hwords) ho
  refine ⟨b, w, e, hrel, hb, hw, ?_⟩
  apply Packet3.physicalT3_nativeUV_wickSign_of_colourBlocks _ _ e b w rfl V.vacuum
  · simpa only [slotEnum_inl] using hb
  · simpa only [slotEnum_inr_inl] using hw
  · intro i
    rw [hrel]
    exact firstTreeOccurrenceRelabel_insertion V.family e _ i

/-- The selected vacuum shape and its Item 5 datum have the same complete
occurrence family after relabelling the fast slots. -/
theorem packet9RouteBVacuumDatum_family_relabel {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    let A := (packet9RouteBVacuumDatum d).family
    ∃ e, selectedPlaneOccurrenceFamily d = firstTreeOccurrenceRelabel A e := by
  obtain ⟨_, _, e, hFamily, _, _, _⟩ := packet9RouteBVacuumDatum_cutSigns d
  exact ⟨e, hFamily⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

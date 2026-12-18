-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
public import TiltedIsing.Impl.RG.CommonSignedTreeStepLattice
public import TiltedIsing.Impl.Reference.PlaneOrientation
import Mathlib.Tactic

/-! # Vacuum field degrees and charge slots of a selected plane shape -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

/-- A plane cut slot indexes exactly one slot in the corresponding empty-retained
Item 5 role fibre. -/
noncomputable def routeBVacuumCutEquiv (d : SelectedP180ScalarShape)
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
theorem routeBVacuumCutEquiv_val (d : SelectedP180ScalarShape)
    {f : Fin (d.r+1) → ℕ} (hfields : ∀ i, f i = d.fields i) (c : Bool) (k : Fin d.q) :
    (routeBVacuumCutEquiv d hfields c k).val =
      jetKernelOneStepInputEnum f
        ((Equiv.sigmaCongrRight (fun i => finCongr (hfields i))).symm
          (d.pick (if c then .inl k else .inr (.inl k)))) := by
  unfold routeBVacuumCutEquiv
  rfl

private theorem vacuumShape_roleCount (d : SelectedP180ScalarShape)
    {f : Fin (d.r+1) → ℕ} (hfields : ∀ i, f i = d.fields i) (c : Bool) :
    firstTreeRoleCount
      (jetKernelOneStepInputRole
        (e := 0) (fun _ => ⟨∅, rfl⟩)
        (fun i k => jetKernelOneStepColorRepresentative
          (d.legs i (Fin.cast (hfields i) k)).1.2))
      (if c then .fastBlack else .fastWhite) = d.q :=
  (Fintype.card_congr (routeBVacuumCutEquiv d hfields c)).symm.trans (Fintype.card_fin _)

private theorem vacuumShape_degree (d : SelectedP180ScalarShape) (i : Fin (d.r+1)) :
    d.fields i - 2 + 2 = d.fields i := by
  obtain ⟨k, hk⟩ := d.fields_even i
  have hp := d.fields_positive i
  omega

/-- A selected vacuum shape has an Item 5 datum with the same complete degrees
and black/white slot colours. In particular, both cut fibres have size (q). -/
noncomputable def routeBVacuumDatum (d : SelectedP180ScalarShape) :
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
theorem routeBVacuumDatum_degree (d : SelectedP180ScalarShape) (i : Fin (d.r+1)) :
    (routeBVacuumDatum d).degree i + 2 = d.fields i := by
  unfold routeBVacuumDatum
  exact vacuumShape_degree d i

/-- The Item 5 number of contractions equals the plane cut size. -/
theorem routeBVacuumDatum_pairs (d : SelectedP180ScalarShape) :
    Packet3.vacuumPairs (routeBVacuumDatum d) = d.q := by
  unfold routeBVacuumDatum
  exact vacuumShape_roleCount d (vacuumShape_degree d) true

/-- The selected plane occurrence family retains every complete word in its
original slot order, including the order within each Wick input. -/
theorem routeBSelectedPlaneFamily_words
    {n m : ℕ} {out : Fin n → SelectedPlaneLeg} (d : SelectedPlaneShape (m := m) out)
    (i : Fin (d.r+1)) :
    (selectedPlaneOccurrenceFamily d).words i =
      List.ofFn (fun k : Fin (d.fields i) => slotEnum d.q n (d.pick.symm ⟨i,k⟩)) := by
  let E := ((slotEnum d.q n).symm.trans d.pick).trans (jetKernelOneStepInputEnum d.fields)
  change (List.ofFn (fun k : Fin (d.fields i) => jetKernelOneStepInputEnum d.fields ⟨i,k⟩)).map
    E.symm = _
  rw [List.map_ofFn]
  congr 1
  funext k
  simp [E]

/-- The complete selected field word aligns with the slot map used by the
routed Fourier comparison. -/
theorem routeBSelectedPlaneFamily_wordSlots
    {n m : ℕ} {out : Fin n → SelectedPlaneLeg} (d : SelectedPlaneShape (m := m) out)
    (i : Fin (d.r+1)) :
    ∃ e : Fin (d.fields i) ≃ Fin ((selectedPlaneOccurrenceFamily d).words i).length,
      ∀ k, ((selectedPlaneOccurrenceFamily d).words i).get (e k) =
        slotEnum d.q n (d.pick.symm ⟨i,k⟩) := by
  rw [routeBSelectedPlaneFamily_words]
  refine ⟨finCongr List.length_ofFn.symm, fun k => ?_⟩
  rw [List.get_ofFn]
  congr 2

/-- The retained slots carry the same vertex in the plane shape and
its Gaussian occurrence family. -/
theorem routeBSelectedPlaneFamily_retainedOwner
    {n m : ℕ} {out : Fin n → SelectedPlaneLeg} (d : SelectedPlaneShape (m := m) out)
    (a : Fin n) :
    (d.pick (.inr (.inr a))).1 =
      (selectedPlaneOccurrenceFamily d).owner (Fin.natAdd (d.q + d.q) a) := by
  let E := ((slotEnum d.q n).symm.trans d.pick).trans (jetKernelOneStepInputEnum d.fields)
  change _ = ((jetKernelOneStepInputEnum d.fields).symm (E _)).1
  have hs : (slotEnum d.q n).symm (Fin.natAdd (d.q + d.q) a) = .inr (.inr a) :=
    (slotEnum d.q n).symm_apply_eq.mpr (slotEnum_inr_inr d.q n a).symm
  simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, hs]

/-- Reindex the plane cut order by the canonical Item 5 role enumeration
without requiring either enumeration to choose the other's order. -/
theorem routeBVacuumCut_canonicalOrder (d : SelectedP180ScalarShape)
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
  let E := routeBVacuumCutEquiv d hfields c
  refine ⟨h, E.trans enum.symm, fun k => ?_⟩
  change (enum (enum.symm (E k))).val = _
  rw [Equiv.apply_symm_apply]
  exact routeBVacuumCutEquiv_val d hfields c k

private theorem occurrenceFamily_eq_of_words_owner
    {r n : ℕ} (A B : GaussianOccurrenceFamily (Fin r) n)
    (hw : A.words = B.words) (ho : A.owner = B.owner) : A = B := by
  cases A
  cases B
  cases hw
  cases ho
  rfl

/-- The selected vacuum shape and its actual Item 5 datum have the same
complete occurrence family after relabelling the fast slots. -/
theorem routeBVacuumDatum_family_relabel (d : SelectedP180ScalarShape) :
    let A := (routeBVacuumDatum d).family
    ∃ e, selectedPlaneOccurrenceFamily d = firstTreeOccurrenceRelabel A e := by
  intro A
  let V := routeBVacuumDatum d
  let f i := V.degree i + 2
  let hf := routeBVacuumDatum_degree d
  let W : JetKernelOneStepInputSlots f ≃ JetKernelOneStepInputSlots d.fields :=
    Equiv.sigmaCongrRight (fun i => finCongr (hf i))
  let P := (slotEnum d.q 0).symm.trans d.pick
  let C := firstTreeBalancedRoleEnum (jetKernelOneStepInputRole V.selection
    (fun i k => jetKernelOneStepColorRepresentative (V.color i k))) V.balanced
  let e := (P.trans W.symm).trans ((jetKernelOneStepInputEnum f).trans C.symm)
  refine ⟨e, occurrenceFamily_eq_of_words_owner _ _ ?_ ?_⟩
  · funext i
    change _ = ((List.ofFn fun k : Fin (f i) =>
      jetKernelOneStepInputEnum f ⟨i,k⟩).map C.symm).map e.symm
    rw [routeBSelectedPlaneFamily_words, List.map_map, List.map_ofFn,
      List.ofFn_congr (hf i)]
    congr 1
    funext k
    simp [e, P, W]
  · funext k
    change ((jetKernelOneStepInputEnum d.fields).symm
        (jetKernelOneStepInputEnum d.fields (P k))).1 =
      ((jetKernelOneStepInputEnum f).symm (C (e k))).1
    simp [e, W]
    rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

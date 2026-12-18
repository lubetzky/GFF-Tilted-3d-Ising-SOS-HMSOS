-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeSeedInitialization
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
import all TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact
import all TiltedIsing.Impl.RG.RouteBReferenceDerivativeSeedLocalMass
import all TiltedIsing.Impl.Reference.PositionKineticAtoms
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import Mathlib.Tactic

/-! # Setwise grouping on the split ordinary seed carrier -/

public section

open MeasureTheory Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

private abbrev L := packet9RouteBDerivativeSeedBase.2
private abbrev I := Packet9RouteBBareSeedIndex ⊕ NativePositionLocalLabel 0

private def tag (i : I) : SelectedScalarInputWord :=
  nativePositionGroupedWordIndex L (packet9RouteB_derivativeSeedBase_directions_le_two 0) i

private def bareWord (b : Packet9RouteBBareSeedIndex) : SelectedScalarInputWord :=
  ⟨⟨b.1.val,b.1.property.2,zero_lt_two.trans_le b.1.property.1⟩,
    fun k => (b.2.2 k,JetMultiIndex.zero)⟩

private theorem tag_bare (b : Packet9RouteBBareSeedIndex) : tag (.inl b) = bareWord b := rfl

private def row (v : NativePositionWords L) (q : SelectedScalarInputWord)
    (i : {i : I // tag i = q}) : VM q.1.val 0 :=
  cast (congrArg (fun y : SelectedScalarInputWord => VM y.1.val 0) i.property) (v 0 i.val)

private theorem bareFibre_hasSum
    (v : NativePositionWords L) (q : SelectedScalarInputWord) (E : Set (Pos q.1.val 0))
    (h : ∀ f (hf : 2 ≤ f) (he : Even f) α (S : Set (Pos f 0)),
      HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,α⟩) S)
        (∑' r : ℕ, v 0 (.inl ⟨⟨f,hf,he⟩,r,α⟩) S)) :
    HasSum (fun i : {b : Packet9RouteBBareSeedIndex // tag (.inl b) = q} =>
      row v q ⟨.inl i.val,i.property⟩ E)
      (if _hz : ∀ k, (q.2 k).2 = JetMultiIndex.zero then
        ∑' r : ℕ, v 0 (.inl ⟨⟨q.1.val,by
          obtain ⟨n, hn⟩ := q.1.property.1
          have := q.1.property.2
          omega,q.1.property.1⟩,r,Prod.fst ∘ q.2⟩) E else 0) := by
  classical
  split_ifs with hz
  · obtain ⟨⟨f,he,hp⟩,β⟩ := q
    have hf : 2 ≤ f := by
      obtain ⟨n,hn⟩ := he
      omega
    have hβ : (fun k => ((β k).1,JetMultiIndex.zero)) = β :=
      funext fun k => Prod.ext rfl (hz k).symm
    let b (r : ℕ) : Packet9RouteBBareSeedIndex := ⟨⟨f,hf,he⟩,r,Prod.fst ∘ β⟩
    have hb (r : ℕ) : tag (.inl (b r)) = ⟨⟨f,he,hp⟩,β⟩ := by
      rw [tag_bare]
      exact congrArg (fun b : Fin f → SelectedPlaneLeg =>
        (⟨⟨f,he,hp⟩,b⟩ : SelectedScalarInputWord)) hβ
    let q' : SelectedScalarInputWord := ⟨⟨f,he,hp⟩,β⟩
    let e : ℕ ≃ {x : Packet9RouteBBareSeedIndex // tag (.inl x) = q'} := {
      toFun r := ⟨b r,hb r⟩
      invFun x := x.val.2.1
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨⟨f',hf',he'⟩,r,α⟩,hx⟩
        change tag (.inl ⟨⟨f',hf',he'⟩,r,α⟩) = (⟨⟨f,he,hp⟩,β⟩ : SelectedScalarInputWord) at hx
        rw [tag_bare] at hx
        have hh := congrArg (fun q : SelectedScalarInputWord => q.1.val) hx
        change f' = f at hh
        subst f'
        have hlegs := (Sigma.mk.inj_iff.mp hx).2.eq
        apply Subtype.ext
        change b r = ⟨⟨f,hf',he'⟩,r,α⟩
        have hα : Prod.fst ∘ β = α := by
          funext k
          exact (congrArg (fun u : Fin f → SelectedPlaneLeg => (u k).1) hlegs).symm
        simp only [b,hα] }
    apply e.hasSum_iff.mp
    exact h f hf he (Prod.fst ∘ β) E
  · let : IsEmpty {b : Packet9RouteBBareSeedIndex // tag (.inl b) = q} := ⟨fun i =>
      hz (by
        rw [← i.property,tag_bare]
        exact fun _ => rfl)⟩
    exact hasSum_empty

private def kinetic (p : Bool × Fin 2) : NativePositionLocalLabel 0 :=
  nativePositionKineticLabel p.1 p.2

private theorem tag_kinetic (p : Bool × Fin 2) :
    tag (.inr (kinetic p)) = ⟨⟨2,even_two,by decide⟩,kineticLegs p.1 p.2⟩ := by
  rcases p with ⟨χ,a⟩
  apply congrArg (fun b : Fin 2 → SelectedPlaneLeg =>
    (⟨⟨2,even_two,by decide⟩,b⟩ : SelectedScalarInputWord))
  funext k
  change Fin 2 at k
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    funext b
    change (if k = 1 then [a] else []).count b =
      (if k = 0 then JetMultiIndex.zero else JetMultiIndex.unit a).val b
    fin_cases k <;> fin_cases a <;> fin_cases b <;> rfl

private theorem kineticLegs_eq_iff (β : ReceiverLegs 2) (χ : Bool) (a : Fin 2) :
    kineticLegs χ a = β ↔
      χ = (β 0).1.1 ∧
      (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 ∧
      selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a] := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,kineticLegs_directions χ a⟩
  · rintro ⟨rfl,hcol,hzero,hunit⟩
    exact (kineticLegs_eq_of_labels β a hcol hzero hunit).symm

private theorem row_atom_apply
    (D : AdaptedInfraredCutoffData) (g : ℝ) (v : NativePositionWords L)
    (l : NativePositionLocalLabel 0)
    (hAtom : v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l))
    (q : SelectedScalarInputWord) (h : tag (.inr l) = q)
    (E : Set (Pos q.1.val 0)) (hE : MeasurableSet E) [Decidable (0 ∈ E)] :
    row v q ⟨.inr l,h⟩ E = if 0 ∈ E then -nativePositionKineticContacts D g 0 0 l else 0 := by
  subst q
  change (v 0 (.inr l)) E = _
  rw [hAtom]
  split_ifs with h0
  · exact VectorMeasure.dirac_apply_of_mem hE h0
  · exact VectorMeasure.dirac_apply_of_notMem h0

private theorem localFibre_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ)
    (v : NativePositionWords L) (q : SelectedScalarInputWord) (E : Set (Pos q.1.val 0))
    (hE : MeasurableSet E)
    (hAtom : ∀ l : NativePositionLocalLabel 0,
      v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) :
    HasSum (fun i : {l : NativePositionLocalLabel 0 // tag (.inr l) = q} =>
      row v q ⟨.inr i.val,i.property⟩ E)
      (prepared D g 0 0 q.1.val 0 q.2 Fin.elim0 E) := by
  classical
  let φ (l : NativePositionLocalLabel 0) : ℂ :=
    if h : tag (.inr l) = q then row v q ⟨.inr l,h⟩ E else 0
  have hSum := hasSum_fintype (fun i : {l : NativePositionLocalLabel 0 // tag (.inr l) = q} =>
    row v q ⟨.inr i.val,i.property⟩ E)
  convert hSum using 1
  symm
  calc
    (∑ i : {l : NativePositionLocalLabel 0 // tag (.inr l) = q},
        row v q ⟨.inr i.val,i.property⟩ E) = ∑ l, φ l := by
      calc
        _ = ∑ i : {l : NativePositionLocalLabel 0 // tag (.inr l) = q}, φ i.val :=
          Finset.sum_congr rfl fun i _ => by simp only [φ,dite_eq_left i.property]
        _ = _ := by
          rw [← Finset.sum_subtype (s := Finset.univ.filter (fun l => tag (.inr l) = q))
            (fun l => by simp) φ]
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl
          have hn : tag (.inr l) ≠ q := by simpa using hl
          simp [φ,hn]
    _ = ∑ p : Bool × Fin 2, φ (kinetic p) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image kinetic)),
        Finset.sum_image (fun (x : Bool × Fin 2) _ (y : Bool × Fin 2) _ (h : kinetic x = kinetic y) =>
          kineticLabel_injective h)]
      intro l _ hl
      by_cases h : tag (.inr l) = q
      · have hz := seedKineticContact_zero_of_not_label D g l (fun p hp =>
          hl (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp.symm⟩))
        rw [show φ l = row v q ⟨.inr l,h⟩ E by simp only [φ,dite_eq_left h],
          row_atom_apply D g v l (hAtom l) q h E hE, hz]
        simp
      · simp [φ,h]
    _ = prepared D g 0 0 q.1.val 0 q.2 Fin.elim0 E := by
      obtain ⟨⟨f,he,hp⟩,β⟩ := q
      by_cases hf : f = 2
      · subst f
        let cond (a : Fin 2) := (fun k => (β k).1) =
          nativePositionLocalPairColors (β 0).1.1 ∧
          selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a]
        have htag (p : Bool × Fin 2) :
            tag (.inr (kinetic p)) = (⟨⟨2,he,hp⟩,β⟩ : SelectedScalarInputWord) ↔
            p.1 = (β 0).1.1 ∧ cond p.2 := by
          rw [tag_kinetic]
          refine Iff.trans ?_ (kineticLegs_eq_iff β p.1 p.2)
          exact ⟨fun h => (Sigma.mk.inj_iff.mp h).2.eq,
            congrArg (fun b : Fin 2 → SelectedPlaneLeg => (⟨⟨2,he,hp⟩,b⟩ : SelectedScalarInputWord))⟩
        simp only [prepared, Pi.zero_apply, smul_zero, zero_sub]
        change (∑ p : Bool × Fin 2, φ (kinetic p)) =
          (-VectorMeasure.dirac 0 (∑ a : Fin 2, if cond a then
            nativePositionKineticContacts D g 0 0 (kinetic ((β 0).1.1,a)) else 0) : VM 2 0) E
        by_cases h0 : 0 ∈ E
        · rw [neg_apply, VectorMeasure.dirac_apply_of_mem hE h0, ← Finset.sum_neg_distrib]
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (β 0).1.1]
          · by_cases hc : cond a
            · have ht := (htag ((β 0).1.1,a)).2 ⟨rfl,hc⟩
              rw [show φ (kinetic ((β 0).1.1,a)) =
                  row v ⟨⟨2,he,hp⟩,β⟩ ⟨.inr (kinetic ((β 0).1.1,a)),ht⟩ E by
                simp only [φ,dite_eq_left ht],
                row_atom_apply D g v _ (hAtom _) _ ht E hE, ite_eq_left h0, ite_eq_left hc]
            · have ht : tag (.inr (kinetic ((β 0).1.1,a))) ≠
                  (⟨⟨2,he,hp⟩,β⟩ : SelectedScalarInputWord) := fun h =>
                hc ((htag _).1 h).2
              simp [φ,ht,hc]
          · intro χ _ hχ
            have ht : tag (.inr (kinetic (χ,a))) ≠
                (⟨⟨2,he,hp⟩,β⟩ : SelectedScalarInputWord) := fun h => hχ ((htag _).1 h).1
            simp [φ,ht]
          · simp
        · rw [neg_apply, VectorMeasure.dirac_apply_of_notMem h0, neg_zero]
          apply Finset.sum_eq_zero
          intro p _
          by_cases ht : tag (.inr (kinetic p)) = (⟨⟨2,he,hp⟩,β⟩ : SelectedScalarInputWord)
          · rw [show φ (kinetic p) = row v ⟨⟨2,he,hp⟩,β⟩ ⟨.inr (kinetic p),ht⟩ E by
                simp only [φ,dite_eq_left ht],
              row_atom_apply D g v _ (hAtom _) _ ht E hE, ite_eq_right h0]
          · simp [φ,ht]
      · have ht (p : Bool × Fin 2) : tag (.inr (kinetic p)) ≠
            (⟨⟨f,he,hp⟩,β⟩ : SelectedScalarInputWord) := by
          rw [tag_kinetic]
          exact fun h => hf (congrArg (fun q : SelectedScalarInputWord => q.1.val) h).symm
        rcases f with _ | _ | _ | f
        all_goals first | omega | simp [φ,ht,prepared]

private theorem preparedZero_eq_zero_of_bare
    (D : AdaptedInfraredCutoffData) (g : ℝ) (q : SelectedScalarInputWord)
    (hz : ∀ k, (q.2 k).2 = JetMultiIndex.zero) :
    prepared D g 0 0 q.1.val 0 q.2 Fin.elim0 = 0 := by
  obtain ⟨⟨f,he,hp⟩,β⟩ := q
  rcases f with _ | _ | _ | f
  all_goals simp [prepared]
  have hd : selectedPlaneDirections (β 1) = [] := by
    have hj : (β 1).2 = JetMultiIndex.zero := hz (1 : Fin 2)
    simp [selectedPlaneDirections,hj,JetMultiIndex.zero]
  simp [hd]

private theorem splitFibre_hasSum {a b : ℂ}
    (v : NativePositionWords L) (q : SelectedScalarInputWord) (E : Set (Pos q.1.val 0))
    (hA : HasSum (fun i : {b : Packet9RouteBBareSeedIndex // tag (.inl b) = q} =>
      row v q ⟨.inl i.val,i.property⟩ E) a)
    (hB : HasSum (fun i : {l : NativePositionLocalLabel 0 // tag (.inr l) = q} =>
      row v q ⟨.inr i.val,i.property⟩ E) b) :
    HasSum (fun i : {l : I // tag l = q} => row v q i E) (a+b) := by
  let e : ({b : Packet9RouteBBareSeedIndex // tag (.inl b) = q} ⊕
      {l : NativePositionLocalLabel 0 // tag (.inr l) = q}) ≃ {i : I // tag i = q} :=
    { toFun := Sum.elim (fun i => ⟨.inl i.val,i.property⟩) (fun i => ⟨.inr i.val,i.property⟩)
      invFun := fun i => match i with
        | ⟨.inl b,h⟩ => .inl ⟨b,h⟩
        | ⟨.inr l,h⟩ => .inr ⟨l,h⟩
      left_inv := by rintro (i | i) <;> rfl
      right_inv := by rintro ⟨i,h⟩; cases i <;> rfl }
  let u (i : {b : Packet9RouteBBareSeedIndex // tag (.inl b) = q}) := row v q ⟨.inl i.val,i.property⟩ E
  let w (i : {l : NativePositionLocalLabel 0 // tag (.inr l) = q}) := row v q ⟨.inr i.val,i.property⟩ E
  have hSum : HasSum (Sum.elim u w) (a+b) := HasSum.sum (f := Sum.elim u w) hA hB
  exact e.hasSum_iff.mp (hSum.congr_fun (by rintro (i | i) <;> rfl))

/-- The bare UV orders and the kinetic atoms on the derivative seed's
actual carrier reconstruct the prepared pinned word setwise. -/
theorem packet9RouteB_splitDerivativeSeed_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin)
    (v : NativePositionWords packet9RouteBDerivativeSeedBase.2)
    (hAtom : ∀ l : NativePositionLocalLabel 0,
      v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l))
    (hBare : ∀ f (hf : 2 ≤ f) (he : Even f) (β : Fin f → Bool × Bool) (E : Set (Pos f 0)),
      HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,β⟩) E)
        (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin) f 0
          (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E))
    (q : SelectedScalarInputWord) (E : Set (Pos q.1.val 0)) (hE : MeasurableSet E) :
    let index := nativePositionGroupedWordIndex packet9RouteBDerivativeSeedBase.2
      (packet9RouteB_derivativeSeedBase_directions_le_two 0)
    HasSum (fun i : {l // index l = q} =>
      (cast (congrArg (fun y : SelectedScalarInputWord => VM y.1.val 0) i.property) (v 0 i.val)) E)
      (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin) q.1.val 0 q.2 Fin.elim0 E) := by
  classical
  intro index
  change HasSum (fun i : {l : I // tag l = q} => row v q i E) _
  have hLocal := localFibre_hasSum D g v q E hE hAtom
  have hBare' := bareFibre_hasSum v q E (fun f hf he β S => by
    have h := hBare f hf he β S
    exact h.tsum_eq ▸ h)
  have h := splitFibre_hasSum v q E hBare' hLocal
  have hf : 2 ≤ q.1.val := by
    obtain ⟨n, hn⟩ := q.1.property.1
    have hp := q.1.property.2
    omega
  by_cases hz : ∀ k, (q.2 k).2 = JetMultiIndex.zero
  · have hβ : (fun k => ((Prod.fst ∘ q.2) k,JetMultiIndex.zero)) = q.2 :=
      funext fun k => Prod.ext rfl (hz k).symm
    rw [dite_eq_left hz, (hBare _ hf q.1.property.1 (Prod.fst ∘ q.2) E).tsum_eq,
      hβ, preparedZero_eq_zero_of_bare D g q hz, zero_apply, add_zero] at h
    exact h
  · have hZ : packet9RouteBReferencePlaneSeed D g c F hfin q.1.val 0 q.2 Fin.elim0 = 0 := by
      rw [packet9RouteBReferencePlaneSeed_apply D g c F hfin hf q.1.property.1, ite_eq_right hz]
    have heq : prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin)
        q.1.val 0 q.2 Fin.elim0 = prepared D g 0 0 q.1.val 0 q.2 Fin.elim0 := by
      unfold prepared
      rw [hZ]
      rfl
    rw [heq]
    simpa only [dite_eq_right hz,zero_add] using h

/-- Setwise uniqueness identifies the ordinary witness of the native
degree-summed grouping with the prepared seed at depth zero. -/
theorem packet9RouteB_groupedDerivativeSeed_eq_prepared
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin)
    (v : NativePositionWords packet9RouteBDerivativeSeedBase.2)
    (hAtom : ∀ l : NativePositionLocalLabel 0,
      v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l))
    (hBare : ∀ f (hf : 2 ≤ f) (he : Even f) (β : Fin f → Bool × Bool) (E : Set (Pos f 0)),
      HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,β⟩) E)
        (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin) f 0
          (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E))
    (U : SelectedPlaneWords) :
    let index := nativePositionGroupedWordIndex packet9RouteBDerivativeSeedBase.2
      (packet9RouteB_derivativeSeedBase_directions_le_two 0)
    let label (i : packet9RouteBDerivativeSeedBase.1 0) : SectorWord 0 :=
      ⟨(index i).1.val,(index i).2,Fin.elim0⟩
    (∀ q E, MeasurableSet E → HasSum (fun i : label ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
        (show label i.val = q from i.property)) (v 0 i.val)) E) (U q.1 0 q.2.1 q.2.2 E)) →
    ∀ (q : SelectedScalarInputWord) (col : Fin 0 → Fin 3),
      U q.1.val 0 q.2 col =
        prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin) q.1.val 0 q.2 col := by
  intro index label hSum q col
  have hc : col = Fin.elim0 := Subsingleton.elim _ _
  subst col
  let p := groupedReceivingLabel (Fin.elim0 : Fin 0 → Fin 3)
  let e : {i // index i = q} ≃ label ⁻¹' {p q} :=
    Equiv.subtypeEquivRight fun i => (groupedReceivingLabel_injective Fin.elim0).eq_iff.symm
  ext E hE
  have h := packet9RouteB_splitDerivativeSeed_hasSum D g c F hfin v hAtom hBare q E hE
  exact (e.hasSum_iff.mpr (hSum (p q) E hE)).unique h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLatticeDatum
import Mathlib.Tactic

/-! # The fibre of the lattice data over the plane data

Step (b4-datum). The lattice datum `planeLatticeDatum K π' hfe` of a plane datum
`(K, π')` determines `K` once `π'` is fixed (`planeLatticeDatum_injective`), and every lattice datum
whose colours are the exchange of the plane colours read through `π'` is of this form
(`exists_planeLatticeDatum`): the retained subset is the image under `π'` of the selection, and its
positivity, parity and balance follow from the exchange of the black and the white role. -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

section Fibre

variable {r : ℕ} {d : Fin (r + 1) → ℕ} {β : ∀ v, Fin (d v + 2) → Bool × Bool}

/-- The role of the slot `(v, x)` of the canonical placement of arbitrary retained slots. -/
theorem placedRole_slots (slots : ∀ v, Finset (Fin (d v + 2))) (v : Fin (r + 1))
    (x : Fin (d v + 2)) :
    referenceUV_torusPlacedRole β (Classical.choice (centeredProjected_placement_exists slots)).val
        (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, x⟩) =
      if x ∈ slots v then .external else if (β v x).2 then .fastBlack else .fastWhite := by
  have hs : (jetKernelOneStepInputEnum (fun v => d v + 2)).symm
      (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, x⟩) = ⟨v, x⟩ :=
    Equiv.symm_apply_apply _ _
  unfold referenceUV_torusPlacedRole
  dsimp only
  rw [hs]
  have h := congrFun (Classical.choice (centeredProjected_placement_exists slots)).property.2 v
  have hmem : x ∈ slots v ↔
      ((Classical.choice (centeredProjected_placement_exists slots)).val v x).isSome = true := by
    rw [← h]
    simp [referenceUV_placedSlots]
  generalize (Classical.choice (centeredProjected_placement_exists slots)).val v x = o at hmem ⊢
  rcases o with _ | a
  · have h' : x ∉ slots v := fun hh => by simpa using hmem.mp hh
    simp [h']
  · have h' : x ∈ slots v := hmem.mpr rfl
    simp [h']

/-- The role of a slot of a lattice datum whose selection and colours are the exchange of the plane
colours read through `π'` is the exchange of the role of the permuted slot of the canonical
placement of the image of the selection. -/
theorem latticeRole_eq_roleSwap (π' : ∀ v, Equiv.Perm (Fin (d v + 2)))
    (slots : ∀ v, Finset (Fin (d v + 2))) {ret : Fin (r + 1) → ℕ}
    (sel : JetKernelOneStepSelections (fun v => d v + 2) ret) (col : ∀ v, Fin (d v + 2) → Bool)
    (hsl : ∀ v y, y ∈ (sel v).val ↔ π' v y ∈ slots v)
    (hcol : ∀ v y, col v y = !(β v (π' v y)).2)
    (j : Fin (Fintype.card (JetKernelOneStepInputSlots (fun v => d v + 2)))) :
    jetKernelOneStepInputRole sel
        (fun i j => jetKernelOneStepColorRepresentative (col i j)) j =
      roleSwap (referenceUV_torusPlacedRole β
        (Classical.choice (centeredProjected_placement_exists slots)).val (planeSlotEquiv π' j)) := by
  obtain ⟨⟨v, y⟩, rfl⟩ := (jetKernelOneStepInputEnum (fun v => d v + 2)).surjective j
  rw [planeSlotEquiv_enum, placedRole_slots]
  have hs : (jetKernelOneStepInputEnum (fun v => d v + 2)).symm
      (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, y⟩) = ⟨v, y⟩ :=
    Equiv.symm_apply_apply _ _
  unfold jetKernelOneStepInputRole
  dsimp only
  rw [hs]
  by_cases h : π' v y ∈ slots v
  · have h1 : y ∈ (sel v).val := (hsl v y).mpr h
    simp [h1, h, roleSwap]
  · have h' : y ∉ (sel v).val := fun hh => h ((hsl v y).mp hh)
    simp only [h', h, ite_false]
    cases hc : (β v (π' v y)).2 <;>
      simp [roleSwap, hcol, hc, jetKernelOneStepColorRepresentative]

/-- Two data with the same degrees are equal if their retained counts, selections and colours
agree. -/
theorem datum_mk_congr {s : ℕ} {e : Fin s → ℕ} {ap : 0 < s} {ret ret' : Fin s → ℕ}
    (sel : JetKernelOneStepSelections (fun v => e v + 2) ret)
    (sel' : JetKernelOneStepSelections (fun v => e v + 2) ret')
    (col col' : ∀ v, Fin (e v + 2) → Bool)
    (bal : firstTreeRoleCount (jetKernelOneStepInputRole sel
      (fun i j => jetKernelOneStepColorRepresentative (col i j))) .fastWhite =
      firstTreeRoleCount (jetKernelOneStepInputRole sel
        (fun i j => jetKernelOneStepColorRepresentative (col i j))) .fastBlack)
    (bal' : firstTreeRoleCount (jetKernelOneStepInputRole sel'
      (fun i j => jetKernelOneStepColorRepresentative (col' i j))) .fastWhite =
      firstTreeRoleCount (jetKernelOneStepInputRole sel'
        (fun i j => jetKernelOneStepColorRepresentative (col' i j))) .fastBlack)
    (nc : 2 ≤ firstTreeRoleCount (jetKernelOneStepInputRole sel
      (fun i j => jetKernelOneStepColorRepresentative (col i j))) .external)
    (nc' : 2 ≤ firstTreeRoleCount (jetKernelOneStepInputRole sel'
      (fun i j => jetKernelOneStepColorRepresentative (col' i j))) .external)
    (ev : ∀ i, Even (e i + 2))
    (hret : ret = ret') (hsel : ∀ v, (sel v).val = (sel' v).val) (hcol : col = col') :
    (⟨ap, e, ret, sel, col, bal, nc, ev⟩ : JetKernelOneStepColorDatum s) =
      ⟨ap, e, ret', sel', col', bal', nc', ev⟩ := by
  subst hret
  subst hcol
  have h : sel = sel' := funext fun v => Subtype.ext (hsel v)
  subst h
  rfl

theorem NativePositionRetainedSubset.ext_slots {f : Fin (r + 1) → ℕ}
    {β' : ∀ i, Fin (f i) → Bool × Bool} {K K' : NativePositionRetainedSubset f β'}
    (h : K.slots = K'.slots) : K = K' := by
  cases K
  cases K'
  simp only at h
  subst h
  rfl

instance finite_nativePositionRetainedSubset {f : Fin (r + 1) → ℕ}
    (β' : ∀ i, Fin (f i) → Bool × Bool) : Finite (NativePositionRetainedSubset f β') :=
  Finite.of_injective NativePositionRetainedSubset.slots fun _ _ h =>
    NativePositionRetainedSubset.ext_slots h

noncomputable instance fintype_nativePositionRetainedSubset {f : Fin (r + 1) → ℕ}
    (β' : ∀ i, Fin (f i) → Bool × Bool) : Fintype (NativePositionRetainedSubset f β') :=
  Fintype.ofFinite _

theorem sel_val_eq_of_heq {s : ℕ} {e : Fin s → ℕ} {ret ret' : Fin s → ℕ}
    (sel : JetKernelOneStepSelections e ret) (sel' : JetKernelOneStepSelections e ret')
    (hret : ret = ret') (h : HEq sel sel') (v : Fin s) : (sel v).val = (sel' v).val := by
  subst hret
  rw [eq_of_heq h]

/-- The lattice datum of a plane datum determines the retained subset once `π'` is fixed. -/
theorem planeLatticeDatum_injective {K K' : NativePositionRetainedSubset (fun v => d v + 2) β}
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2))
    (h : planeLatticeDatum K π' hfe = planeLatticeDatum K' π' hfe) : K = K' := by
  unfold planeLatticeDatum at h
  simp only [JetKernelOneStepColorDatum.mk.injEq, true_and] at h
  refine NativePositionRetainedSubset.ext_slots (funext fun v => ?_)
  have hv := sel_val_eq_of_heq _ _ h.1 h.2.1 v
  simp only [planeLatticeSelection] at hv
  ext x
  have := congrArg (fun S => (π' v).symm x ∈ S) hv
  simpa using this

/-- Every lattice datum whose colours are the exchange of the plane colours read through `π'` is
the lattice datum of a plane datum. -/
theorem exists_planeLatticeDatum (π' : ∀ v, Equiv.Perm (Fin (d v + 2)))
    (hfe : ∀ v, Even (d v + 2)) {ap : 0 < r + 1} {ret : Fin (r + 1) → ℕ}
    (sel : JetKernelOneStepSelections (fun v => d v + 2) ret) (col : ∀ v, Fin (d v + 2) → Bool)
    (bal : firstTreeRoleCount (jetKernelOneStepInputRole sel
      (fun i j => jetKernelOneStepColorRepresentative (col i j))) .fastWhite =
      firstTreeRoleCount (jetKernelOneStepInputRole sel
        (fun i j => jetKernelOneStepColorRepresentative (col i j))) .fastBlack)
    (nc : 2 ≤ firstTreeRoleCount (jetKernelOneStepInputRole sel
      (fun i j => jetKernelOneStepColorRepresentative (col i j))) .external)
    (hcol : ∀ v y, col v y = !(β v (π' v y)).2) :
    ∃ K : NativePositionRetainedSubset (fun v => d v + 2) β,
      planeLatticeDatum K π' hfe = ⟨ap, d, ret, sel, col, bal, nc, hfe⟩ := by
  let slots : ∀ v, Finset (Fin (d v + 2)) := fun v => (sel v).val.map (π' v).toEmbedding
  have hsl : ∀ v y, y ∈ (sel v).val ↔ π' v y ∈ slots v := by
    intro v y
    simp [slots]
  have hrole := latticeRole_eq_roleSwap π' slots sel col hsl hcol
  obtain ⟨hb, hw, he⟩ := roleCount_swap
    (referenceUV_torusPlacedRole β (Classical.choice (centeredProjected_placement_exists slots)).val)
    (jetKernelOneStepInputRole sel (fun i j => jetKernelOneStepColorRepresentative (col i j)))
    (planeSlotEquiv π') hrole
  have hext : firstTreeRoleCount (jetKernelOneStepInputRole sel
      (fun i j => jetKernelOneStepColorRepresentative (col i j))) .external = ∑ v, ret v :=
    jetKernelOneStepInputRole_external_count sel _
  have hcard1 : ∀ v, (slots v).card = ret v := by
    intro v
    simp only [slots, Finset.card_map]
    exact (sel v).property
  have hcard : ∑ v, (slots v).card = ∑ v, ret v :=
    Finset.sum_congr rfl fun v _ => hcard1 v
  have hevenExt : Even (∑ v, ret v) := by
    let Dd : JetKernelOneStepColorDatum (r + 1) := ⟨ap, d, ret, sel, col, bal, nc, hfe⟩
    have h1 : Even Dd.external :=
      jetKernelOneStep_output_even Dd.family (fun i => (congrArg Even (Dd.length i)).mpr (hfe i))
    change Even (firstTreeRoleCount (jetKernelOneStepInputRole sel
      (fun i j => jetKernelOneStepColorRepresentative (col i j))) .external) at h1
    rwa [hext] at h1
  have hpos : 0 < ∑ v, (slots v).card := by
    rw [hcard, ← hext]
    omega
  have hev : Even (∑ v, (slots v).card) := by
    rw [hcard]
    exact hevenExt
  have hbal : firstTreeRoleCount (referenceUV_torusPlacedRole β
      (Classical.choice (centeredProjected_placement_exists slots)).val) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β
      (Classical.choice (centeredProjected_placement_exists slots)).val) .fastBlack :=
    hb.symm.trans (bal.symm.trans hw)
  let K : NativePositionRetainedSubset (fun v => d v + 2) β := ⟨slots, hpos, hev, hbal⟩
  refine ⟨K, ?_⟩
  exact datum_mk_congr (ap := ap) (planeLatticeSelection K π') sel (planeLatticeColor β π') col
    (planeLatticeDatum K π' hfe).balanced bal (planeLatticeDatum K π' hfe).nonconstant nc hfe
    (funext hcard1) (fun v => by ext x; simp [planeLatticeSelection, K, slots])
    (funext fun v => funext fun y => by simp [planeLatticeColor, hcol])

end Fibre

end TiltedIsing.Impl.Reference.Packet7R1

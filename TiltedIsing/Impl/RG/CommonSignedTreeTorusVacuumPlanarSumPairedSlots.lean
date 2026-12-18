-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
public import TiltedIsing.Impl.RG.TorusFirstStepImageInputPhase
import Mathlib.Tactic

/-! # Transport of the original paired vacuum slots to selected patches -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- A planar interaction uses its canonical patch of the chosen split
label. A free-source edge uses the identity patch on its two sites. -/
@[expose] noncomputable def vacuumPlanarInputPatch
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Bool) :
    TorusFirstTreesPlanarInput → Σ n t, SelectedPatchSupport n t
  | .inl p => firstTreeCanonicalInputData L M (p, fat)
  | .inr e => ⟨1, 0, {
      black := fun _ => e.val.1.1
      white := fun _ => e.val.2.1
      black_injective := fun _ _ _ => Subsingleton.elim _ _
      white_injective := fun _ _ _ => Subsingleton.elim _ _
      patch := fun _ => none }⟩

private def vacuumPlanarPatchSite {n t : ℕ} (P : SelectedPatchSupport n t) (c : Bool)
    (i : Fin n) : HexVertex :=
  if c then blackVertex (P.black i) else whiteVertex (P.white i)

private theorem vacuumPlanarPatchSite_injective {n t : ℕ}
    (P : SelectedPatchSupport n t) (c : Bool) :
    Function.Injective (vacuumPlanarPatchSite P c) := by
  intro i j h
  cases c
  · exact P.white_injective (congrArg Prod.fst h)
  · exact P.black_injective (congrArg Prod.fst h)

private theorem vacuumPlanarPatchSite_colour {n t : ℕ} (P : SelectedPatchSupport n t)
    (c : Bool) (i : Fin n) : (vacuumPlanarPatchSite P c i).2 = c := by
  cases c <;> rfl

/-- At each colour the patch enumerates exactly the physical sites of
the original endpoint. -/
private theorem vacuumPlanarInputPatch_range
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Bool)
    (P : TorusFirstTreesPlanarInput) (c : Bool) (x : HexVertex) :
    x ∈ P.support ∧ x.2 = c ↔
      ∃ i, vacuumPlanarPatchSite (vacuumPlanarInputPatch L M fat P).2.2 c i = x := by
  classical
  cases P with
  | inl p =>
    let S := (firstTreeCanonicalInputData L M (p,fat)).2.2
    have h₁ : x ∈ TorusFirstTreesPlanarInput.support (.inl p) ↔
        firstTreePatchVertexEquiv x ∈ firstTreePatchSupport S := by
      rw [firstTreeCanonicalInputData_support]
      constructor
      · intro h
        exact Finset.mem_image.mpr ⟨x,h,rfl⟩
      · intro h
        obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
        exact firstTreePatchVertexEquiv.injective he ▸ ha
    rw [h₁]
    have h₂ : firstTreePatchVertexEquiv x ∈ firstTreePatchSupport S ↔
        (∃ i, blackVertex (S.black i) = x) ∨ (∃ i, whiteVertex (S.white i) = x) := by
      simp only [firstTreePatchSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      change ((∃ i, firstTreePatchVertexEquiv (blackVertex (S.black i)) =
        firstTreePatchVertexEquiv x) ∨ (∃ i, firstTreePatchVertexEquiv (whiteVertex (S.white i)) =
        firstTreePatchVertexEquiv x)) ↔ _
      simp only [Equiv.apply_eq_iff_eq]
    rw [h₂]
    change _ ↔ ∃ i, vacuumPlanarPatchSite S c i = x
    cases c
    · constructor
      · rintro ⟨⟨i, he⟩ | h, hc⟩
        · have hs := congrArg Prod.snd he
          simp [blackVertex, hc] at hs
        · exact h
      · rintro ⟨i, he⟩
        exact ⟨Or.inr ⟨i, he⟩, he ▸ rfl⟩
    · constructor
      · rintro ⟨h | ⟨i, he⟩, hc⟩
        · exact h
        · have hs := congrArg Prod.snd he
          simp [whiteVertex, hc] at hs
      · rintro ⟨i, he⟩
        exact ⟨Or.inl ⟨i, he⟩, he ▸ rfl⟩
  | inr e =>
    have hb : e.val.1 = blackVertex e.val.1.1 := Prod.ext rfl e.property.2
    have hadj := e.property.1
    rw [hb] at hadj
    obtain ⟨i, hi⟩ := (honeycomb_adj_black_iff _ _).mp hadj
    have hw : e.val.2 = whiteVertex e.val.2.1 := Prod.ext rfl (by rw [hi]; rfl)
    change (x ∈ ({e.val.1, e.val.2} : Finset HexVertex) ∧ x.2 = c) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases c
    · change (x = e.val.1 ∨ x = e.val.2) ∧ x.2 = false ↔ ∃ _ : Fin 1, whiteVertex e.val.2.1 = x
      rw [← hw]
      constructor
      · rintro ⟨h | h, hc⟩
        · exact Bool.noConfusion (e.property.2.symm.trans ((congrArg Prod.snd h).symm.trans hc))
        · exact ⟨0,h.symm⟩
      · rintro ⟨_,rfl⟩
        exact ⟨Or.inr rfl, congrArg Prod.snd hw⟩
    · change (x = e.val.1 ∨ x = e.val.2) ∧ x.2 = true ↔ ∃ _ : Fin 1, blackVertex e.val.1.1 = x
      rw [← hb]
      constructor
      · rintro ⟨h | h, hc⟩
        · exact ⟨0,h.symm⟩
        · exact Bool.noConfusion ((congrArg Prod.snd hw).symm.trans ((congrArg Prod.snd h).symm.trans hc))
      · rintro ⟨_,rfl⟩
        exact ⟨Or.inl rfl, e.property.2⟩

private theorem vacuumPlanar_role_colour {N : ℕ} (label : Fin N → HexVertex)
    (s : Finset (Fin N)) (hs : s = Finset.univ) (c : Bool) (j : Fin N) :
    firstTreeChoiceRole (fun l => !(label l).2) s j =
      (if c then FirstTreeFieldRole.fastWhite else .fastBlack) ↔ (label j).2 = c := by
  rw [hs]
  cases hc : (label j).2 <;> cases c <;> simp [firstTreeChoiceRole, hc]

/-- The role fibre of each physical colour is identified with the
disjoint union of the corresponding patch sites, retaining the input
owner and the absolute site. Lean's black covariance role is the
physical white site in the first argument of the pairing. -/
private theorem vacuumPlanar_roleFibrePatch
    {k : ℕ} (P : Fin k → TorusFirstTreesPlanarInput) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (fat : Fin k → Bool)
    (s : Finset (Fin (Fintype.card (FirstTreeInputSlot (vacuumBarePlanarWords P)))))
    (hs : s = Finset.univ) (c : Bool) :
    let words := vacuumBarePlanarWords P
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => !(label l).2) s
    let patch v := vacuumPlanarInputPatch L M (fat v) (P v)
    ∃ E : {j // role j = (if c then .fastWhite else .fastBlack)} ≃ (Σ v, Fin (patch v).1),
      ∀ j, (E j).1 = a.owner j.val ∧
        vacuumPlanarPatchSite (patch (E j).1).2.2 c (E j).2 = label j.val := by
  classical
  intro words a label role patch
  let X := {j // role j = (if c then .fastWhite else .fastBlack)}
  let Y := Σ v, Fin (patch v).1
  let f (j : X) := (a.owner j.val, label j.val)
  let g (z : Y) := (z.1, vacuumPlanarPatchSite (patch z.1).2.2 c z.2)
  have hf : Function.Injective f := (firstTreeInputWordFamily_position_injective words (vacuumPlanar_bareWords_nodup P)).comp
      Subtype.val_injective
  have hg : Function.Injective g := by
    rintro ⟨v,i⟩ ⟨w,j⟩ h
    have hv : v = w := congrArg Prod.fst h
    subst w
    exact congrArg (Sigma.mk v) (vacuumPlanarPatchSite_injective _ _ (congrArg Prod.snd h))
  have hfg : Set.range f = Set.range g := by
    apply Set.Subset.antisymm
    · rintro _ ⟨j,rfl⟩
      have hmem : label j.val ∈ words (a.owner j.val) := List.get_mem _ _
      have hc := (vacuumPlanar_role_colour label s hs c j.val).mp j.property
      obtain ⟨i,hi⟩ := (vacuumPlanarInputPatch_range L M (fat (a.owner j.val)) _ c _).mp
        ⟨(vacuumPlanar_bareWords_mem_iff_support P _ _).mp hmem, hc⟩
      exact ⟨⟨a.owner j.val,i⟩, Prod.ext rfl hi⟩
    · rintro _ ⟨⟨v,i⟩,rfl⟩
      let x := vacuumPlanarPatchSite (patch v).2.2 c i
      have hx := (vacuumPlanarInputPatch_range L M (fat v) (P v) c x).mpr ⟨i,rfl⟩
      obtain ⟨l,hl⟩ := List.get_of_mem ((vacuumPlanar_bareWords_mem_iff_support P v x).mpr hx.1)
      let j := (firstTreeInputSlotEnum words).symm ⟨v,l⟩
      have ho : a.owner j = v := congrArg Sigma.fst ((firstTreeInputSlotEnum words).apply_symm_apply _)
      have hlabel : label j = x := by
        unfold label firstTreeInputSlotLabel j
        rw [Equiv.apply_symm_apply]
        exact hl
      have hj := (vacuumPlanar_role_colour label s hs c j).mpr (hlabel ▸ hx.2)
      exact ⟨⟨j,hj⟩, Prod.ext ho hlabel⟩
  let E : X ≃ Y := (Equiv.ofInjective f hf).trans
    ((Set.equivOfEq hfg).trans (Equiv.ofInjective g hg).symm)
  refine ⟨E, fun j => ?_⟩
  have h : g (E j) = f j := congrArg Subtype.val
    ((Equiv.ofInjective g hg).apply_symm_apply (Set.equivOfEq hfg (Equiv.ofInjective f hf j)))
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The two ordered blocks of every fully retained original choice
are indexed by the actual selected white and black patch sites. -/
theorem vacuumPlanar_bbfPairedSlots
    {k : ℕ} (P : Fin k → TorusFirstTreesPlanarInput) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (fat : Fin k → Bool)
    (i : VacuumBarePlanarHistory P) :
    let words := vacuumBarePlanarWords P
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => !(label l).2) i.1.val
    let h := i.1.property
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h)
    let patch v := vacuumPlanarInputPatch L M (fat v) (P v)
    let q := firstTreeRoleCount role .fastBlack
    ∃ (white black : Fin q ≃ Σ v, Fin (patch v).1),
      (∀ j, (white j).1 = f.blackVertex j ∧
        whiteVertex ((patch (white j).1).2.2.white (white j).2) =
          label (firstTreeRoleBlackSlot role h j)) ∧
      (∀ j, (black j).1 = f.whiteVertex j ∧
        blackVertex ((patch (black j).1).2.2.black (black j).2) =
          label (firstTreeRoleWhiteSlot role h j)) := by
  classical
  intro words a label role h f patch q
  have hall := vacuumPlanar_bbfVacuumChoice_eq_univ i
  obtain ⟨ew,hw⟩ := vacuumPlanar_roleFibrePatch P L M fat i.1.val hall false
  obtain ⟨eb,hb⟩ := vacuumPlanar_roleFibrePatch P L M fat i.1.val hall true
  let W := firstTreeRoleFibreEnum role .fastBlack rfl
  let B := firstTreeRoleFibreEnum role .fastWhite h
  have hW (j : Fin q) : (W j).val = firstTreeRoleBlackSlot role h j := by
    simp [W, firstTreeRoleBlackSlot, firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv,
      Equiv.sigmaFiberEquiv]
  have hB (j : Fin q) : (B j).val = firstTreeRoleWhiteSlot role h j := by
    simp only [firstTreeRoleWhiteSlot, firstTreeBalancedRoleEnum, Equiv.trans_apply,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Sum.map_inl, Sum.map_inr]
    rfl
  refine ⟨W.trans ew, B.trans eb, fun j => ?_, fun j => ?_⟩
  · change (ew (W j)).1 = a.owner (firstTreeRoleBlackSlot role h j) ∧ _
    simpa only [Equiv.trans_apply, vacuumPlanarPatchSite, Bool.false_eq_true, ite_false, hW]
      using hw (W j)
  · change (eb (B j)).1 = a.owner (firstTreeRoleWhiteSlot role h j) ∧ _
    simpa only [Equiv.trans_apply, vacuumPlanarPatchSite, ite_true, hB] using hb (B j)

/-- Both colours of the selected patch lie on the actual endpoint. -/
theorem vacuumPlanarInputPatch_mem_support
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Bool) (P : TorusFirstTreesPlanarInput)
    (i : Fin (vacuumPlanarInputPatch L M fat P).1) :
    whiteVertex ((vacuumPlanarInputPatch L M fat P).2.2.white i) ∈ P.support ∧
      blackVertex ((vacuumPlanarInputPatch L M fat P).2.2.black i) ∈ P.support :=
  ⟨((vacuumPlanarInputPatch_range L M fat P false _).mpr ⟨i,rfl⟩).1,
    ((vacuumPlanarInputPatch_range L M fat P true _).mpr ⟨i,rfl⟩).1⟩

end TiltedIsing.Impl.RG.Packet3


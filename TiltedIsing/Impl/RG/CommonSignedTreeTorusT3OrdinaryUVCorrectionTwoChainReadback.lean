-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainConcat
import Mathlib.Tactic

/-! # Read the two-compensator label group from its production address -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem whiteTwoCompensator_referenceRetained :
    (Finset.univ.filter fun j : Fin 4 =>
      4 ≤ (whiteTwoCompensatorBase (Fin.castAdd 4 j)).val).card = 3 ∧
    (Finset.univ.filter fun j : Fin 2 =>
      4 ≤ (whiteTwoCompensatorBase (Fin.natAdd 4 (Fin.castAdd 2 j))).val).card = 0 ∧
    (Finset.univ.filter fun j : Fin 2 =>
      4 ≤ (whiteTwoCompensatorBase (Fin.natAdd 4 (Fin.natAdd 2 j))).val).card = 1 := by
  decide

private theorem card_filter_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : B → Prop) [DecidablePred P] :
    (Finset.univ.filter (P ∘ e)).card = (Finset.univ.filter P).card := by
  have h : (Finset.univ.filter (P ∘ e)).map e.toEmbedding = Finset.univ.filter P := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Function.comp_apply]
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha,
      fun hx => ⟨e.symm x, (e.apply_symm_apply x).symm ▸ hx, e.apply_symm_apply x⟩⟩
  rw [← h, Finset.card_map]

/-- The retained count distinguishes the primitive, the middle
compensator and the last compensator in a native address. -/
theorem physicalT3_whiteTwoCompensator_retained
    (k : WhiteTwoCompensatorOrder) (leg : Fin 8 → JetLeg)
    (hB : ∀ j : Fin 8, j.val < 2 → (leg j).1.val % 2 = 0)
    (hW : ∀ j : Fin 8, 2 ≤ j.val → j.val < 4 → (leg j).1.val % 2 ≠ 0)
    (i : Fin 3) :
    (physicalT3WhiteTwoCompensatorDatum k leg hB hW).val.retained i =
      (![3,0,1] : Fin 3 → ℕ) (whiteTwoCompensatorChildRole k.1 k.2.1 i) := by
  change (Finset.univ.filter (fun j : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2) =>
    4 ≤ (whiteTwoCompensatorOrderedSlots k ⟨i,j⟩).val)).card = _
  let role := whiteTwoCompensatorChildRole k.1 k.2.1
  change _ = (![3,0,1] : Fin 3 → ℕ) (role i)
  have hcase : role i = 0 ∨ role i = 1 ∨ role i = 2 := by
    generalize role i = j
    fin_cases j <;> decide
  rcases hcase with hi | hi | hi
  · let x : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2) ≃ Fin 4 :=
      finCongr (by simp [whiteTwoCompensatorDegree, ← show role =
        whiteTwoCompensatorChildRole k.1 k.2.1 from rfl, hi])
    let keep (j : Fin 4) := 4 ≤ (whiteTwoCompensatorBase (Fin.castAdd 4 j)).val
    simp only [whiteTwoCompensatorOrderedSlots_quartic k i hi]
    change (Finset.univ.filter (keep ∘ x.trans k.2.2.1)).card = _
    rw [card_filter_equiv]
    exact whiteTwoCompensator_referenceRetained.1.trans (by rw [hi]; rfl)
  · let x : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2) ≃ Fin 2 :=
      finCongr (by simp [whiteTwoCompensatorDegree, ← show role =
        whiteTwoCompensatorChildRole k.1 k.2.1 from rfl, hi])
    let keep (j : Fin 2) := 4 ≤ (whiteTwoCompensatorBase (Fin.natAdd 4 (Fin.castAdd 2 j))).val
    simp only [whiteTwoCompensatorOrderedSlots_first k i hi]
    change (Finset.univ.filter (keep ∘ x.trans k.2.2.2.1)).card = _
    rw [card_filter_equiv]
    exact whiteTwoCompensator_referenceRetained.2.1.trans (by rw [hi]; rfl)
  · let x : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2) ≃ Fin 2 :=
      finCongr (by simp [whiteTwoCompensatorDegree, ← show role =
        whiteTwoCompensatorChildRole k.1 k.2.1 from rfl, hi])
    let keep (j : Fin 2) := 4 ≤ (whiteTwoCompensatorBase (Fin.natAdd 4 (Fin.natAdd 2 j))).val
    simp only [whiteTwoCompensatorOrderedSlots_second k i hi]
    change (Finset.univ.filter (keep ∘ x.trans k.2.2.2.2)).card = _
    rw [card_filter_equiv]
    exact whiteTwoCompensator_referenceRetained.2.2.trans (by rw [hi]; rfl)

private theorem whiteTwoCompensator_black_owner_injective :
    Function.Injective (whiteTwoCompensatorReferenceOwner ∘
      Fin.castAdd 4 ∘ (Fin.castAdd 2 : Fin 2 → Fin 4)) := by
  decide

private theorem whiteTwoCompensator_white_owner_injective :
    Function.Injective (whiteTwoCompensatorReferenceOwner ∘
      Fin.castAdd 4 ∘ (Fin.natAdd 2 : Fin 2 → Fin 4)) := by
  decide

/-- Once the child roles are read from the datum, each contracted
label is determined by its original colour and owner. The native
receiving permutation determines the other four labels. -/
theorem physicalT3_whiteTwoCompensatorOrder_eq_of_native
    {q t : ℕ} {a : GaussianOccurrenceFamily (Fin 3) (q+q+t)}
    (k l : WhiteTwoCompensatorOrder)
    (hrole : whiteTwoCompensatorChildRole k.1 k.2.1 = whiteTwoCompensatorChildRole l.1 l.2.1)
    (e f : Fin (q+q+t) ≃ Fin 8)
    (hke : ∀ j, a.owner j = ((whiteTwoCompensatorOrderedSlots k).symm (e j)).1)
    (hlf : ∀ j, a.owner j = ((whiteTwoCompensatorOrderedSlots l).symm (f j)).1)
    (σ σ' τ τ' : Fin q ≃ Fin 2)
    (π : Fin t ≃ Fin 4)
    (heB : ∀ i, e (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd 4 (Fin.castAdd 2 (σ i)))
    (hfB : ∀ i, f (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd 4 (Fin.castAdd 2 (σ' i)))
    (heW : ∀ i, e (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd 4 (Fin.natAdd 2 (τ i)))
    (hfW : ∀ i, f (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd 4 (Fin.natAdd 2 (τ' i)))
    (heE : ∀ i, e (Fin.natAdd (q+q) i) = Fin.natAdd 4 (π i))
    (hfE : ∀ i, f (Fin.natAdd (q+q) i) = Fin.natAdd 4 (π i))
    (he : List.ofFn (e ∘ gaussianOccurrencePermutation _ a.partition) =
      List.ofFn (whiteTwoCompensatorOrder k))
    (hf : List.ofFn (f ∘ gaussianOccurrencePermutation _ a.partition) =
      List.ofFn (whiteTwoCompensatorOrder l)) :
    k = l := by
  have howner (j : Fin (q+q+t)) :
      whiteTwoCompensatorReferenceOwner (e j) = whiteTwoCompensatorReferenceOwner (f j) := by
    apply (whiteTwoCompensatorChildRole l.1 l.2.1).symm.injective
    have he' := (hke j).trans (physicalT3_whiteTwoCompensatorOrderedSlots_owner k (e j))
    have hf' := (hlf j).trans (physicalT3_whiteTwoCompensatorOrderedSlots_owner l (f j))
    rw [hrole] at he'
    exact he'.symm.trans hf'
  have heq : e = f := by
    apply Equiv.ext
    intro j
    refine Fin.addCases (m := q+q) (n := t) ?_ ?_ j
    · intro k
      refine Fin.addCases (m := q) (n := q) ?_ ?_ k
      · intro i
        have h := howner (Fin.castAdd t (Fin.castAdd q i))
        rw [heB, hfB] at h ⊢
        exact congrArg (Fin.castAdd 4 ∘ (Fin.castAdd 2 : Fin 2 → Fin 4))
          (whiteTwoCompensator_black_owner_injective h)
      · intro i
        have h := howner (Fin.castAdd t (Fin.natAdd q i))
        rw [heW, hfW] at h ⊢
        exact congrArg (Fin.castAdd 4 ∘ (Fin.natAdd 2 : Fin 2 → Fin 4))
          (whiteTwoCompensator_white_owner_injective h)
    · intro i
      rw [heE, hfE]
  rw [heq] at he
  exact whiteTwoCompensatorOrder_injective
    (Equiv.ext (congrFun (List.ofFn_injective (he.symm.trans hf))))

private theorem whiteTwoCompensatorCount_injective :
    Function.Injective (![3,0,1] : Fin 3 → ℕ) := by
  decide

/-- The retained counts of an identical native datum recover the same
role at each child. -/
theorem physicalT3_whiteTwoCompensator_roles_eq_of_datum_eq
    (k l : WhiteTwoCompensatorOrder) (leg : Fin 8 → JetLeg)
    (hB : ∀ j : Fin 8, j.val < 2 → (leg j).1.val % 2 = 0)
    (hW : ∀ j : Fin 8, 2 ≤ j.val → j.val < 4 → (leg j).1.val % 2 ≠ 0)
    (h : (physicalT3WhiteTwoCompensatorDatum k leg hB hW).val =
      (physicalT3WhiteTwoCompensatorDatum l leg hB hW).val) :
    whiteTwoCompensatorChildRole k.1 k.2.1 = whiteTwoCompensatorChildRole l.1 l.2.1 := by
  apply Equiv.ext
  intro i
  apply whiteTwoCompensatorCount_injective
  rw [← physicalT3_whiteTwoCompensator_retained k leg hB hW,
    ← physicalT3_whiteTwoCompensator_retained l leg hB hW, h]

/-- The three-child, four-receiving-slot part of the native correction
branch, restricted by the same complete internal cut. -/
abbrev WhiteTwoCompensatorBranchAddress (F : PhysicalT3PlaneShellCutoff) :=
  Σ d : {d : JetKernelOneStepColorDatum 3 //
      (⟨1,d⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ F.branch ∧ d.external = 4},
    PhysicalT3ProductionVertex d.val.family [] (F.internal d.val.pairs)

/-- The original labels read from a native address before evaluating
the leg-and-site assignments. -/
@[expose] def WhiteTwoCompensatorBranchAddress.Labels {F : PhysicalT3PlaneShellCutoff}
    (v : WhiteTwoCompensatorBranchAddress F) (k : WhiteTwoCompensatorOrder) : Prop :=
  let d := v.1.val
  let π := v.2.2.1.trans (finCongr v.1.property.2)
  ∃ (e : Fin (d.pairs+d.pairs+d.external) ≃ Fin 8) (σ τ : Fin d.pairs ≃ Fin 2),
    (∀ j, d.family.owner j = ((whiteTwoCompensatorOrderedSlots k).symm (e j)).1) ∧
    (∀ i, e (Fin.castAdd d.external (Fin.castAdd d.pairs i)) =
      Fin.castAdd 4 (Fin.castAdd 2 (σ i))) ∧
    (∀ i, e (Fin.castAdd d.external (Fin.natAdd d.pairs i)) =
      Fin.castAdd 4 (Fin.natAdd 2 (τ i))) ∧
    (∀ i, e (Fin.natAdd (d.pairs+d.pairs) i) = Fin.natAdd 4 (π i)) ∧
    List.ofFn (e ∘ gaussianOccurrencePermutation _ d.family.partition) =
      List.ofFn (whiteTwoCompensatorOrder k)

/-- No two label orders of a fixed physical chain have the same
native branch address, even for coincident physical leg positions. -/
theorem WhiteTwoCompensatorBranchAddress.labels_unique
    {F : PhysicalT3PlaneShellCutoff}
    (b : WhiteTwoCompensatorBranchAddress F)
    (k l : WhiteTwoCompensatorOrder) (leg : Fin 8 → JetLeg)
    (hB : ∀ j : Fin 8, j.val < 2 → (leg j).1.val % 2 = 0)
    (hW : ∀ j : Fin 8, 2 ≤ j.val → j.val < 4 → (leg j).1.val % 2 ≠ 0)
    (hk : b.1.val = (physicalT3WhiteTwoCompensatorDatum k leg hB hW).val)
    (hl : b.1.val = (physicalT3WhiteTwoCompensatorDatum l leg hB hW).val)
    (hbk : b.Labels k) (hbl : b.Labels l) :
    k = l := by
  obtain ⟨e, σ, τ, hoe, heB, heW, heE, he⟩ := hbk
  obtain ⟨f, σ', τ', hof, hfB, hfW, hfE, hf⟩ := hbl
  have hrole := physicalT3_whiteTwoCompensator_roles_eq_of_datum_eq k l leg hB hW (hk.symm.trans hl)
  exact physicalT3_whiteTwoCompensatorOrder_eq_of_native k l hrole e f hoe hof σ σ' τ τ'
    _ heB hfB heW hfW heE hfE he hf

end TiltedIsing.Impl.RG.Packet3

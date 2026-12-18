-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistorySectors
public import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # Color compatibility of the retained Wick sectors -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- The complete word mask forces an internal black occurrence to have
a black field label, and an internal white occurrence to have a white
field label. Retained occurrences keep their own labels
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem JetKernelOneStepColorDatum.mask_internal_color
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (root : Fin r)
    (u : Fin (d.family.words root).length) (α : Fin (d.family.words root).length → JetLeg)
    (hmask : d.mask root α) :
    (∀ i : Fin d.pairs, (d.family.words root).get u = sourceBlackBlock d.pairs d.external i →
        (α u).1.val % 2 = 0) ∧
    (∀ i : Fin d.pairs, (d.family.words root).get u = sourceWhiteBlock d.pairs d.external i →
        (α u).1.val % 2 ≠ 0) := by
  let u' := Fin.cast (d.length root) u
  let role := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let en := firstTreeBalancedRoleEnum role d.balanced
  let v := (d.family.words root).get u
  have hv : en v = jetKernelOneStepInputEnum _ ⟨root, u'⟩ := by
    simp only [v, JetKernelOneStepColorDatum.family, jetKernelOneStepColorFamily,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputWords,
      List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    change en (en.symm (jetKernelOneStepInputEnum _ ⟨root, u'⟩)) = _
    exact en.apply_symm_apply _
  have hrole : role (en v) =
      if u' ∈ (d.selection root).val then .external
      else if d.color root u' then .fastBlack else .fastWhite := by
    rw [hv]
    unfold role jetKernelOneStepInputRole
    rw [Equiv.symm_apply_apply]
    have hc : (jetKernelOneStepColorRepresentative (d.color root u')).1.val % 2 = 0 ↔
        d.color root u' = true := by
      cases d.color root u' <;> decide
    change (if u' ∈ (d.selection root).val then .external
      else if (jetKernelOneStepColorRepresentative (d.color root u')).1.val % 2 = 0
        then .fastBlack else FirstTreeFieldRole.fastWhite) = _
    simp only [hc]
  constructor
  · intro i hi
    have hb : role (en v) = .fastBlack :=
      (congrArg (role ∘ en) hi).trans (firstTreeBalancedRoleEnum_black _ _ i)
    apply (hmask u).mpr
    change d.color root u' = true
    rw [hrole] at hb
    split_ifs at hb with hret hcolor <;> simp_all
  · intro i hi hblack
    have hw : role (en v) = .fastWhite :=
      (congrArg (role ∘ en) hi).trans (firstTreeBalancedRoleEnum_white _ _ i)
    have hc : d.color root u' = true := (hmask u).mp hblack
    rw [hrole, hc] at hw
    split_ifs at hw <;> simp_all

/-- A branching history of the ordered mixed-color word falls into a
two-contracted sector or one of the two one-retained sectors. The blocks
and the marked slots are those of the actual canonical color datum
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.markedBilinear_wickSector
    {r : ℕ} (hr : 0 < r) (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (root : Fin (r + 1)) (order : Fin 2 ≃ Fin (d.family.words root).length)
    (α : Fin (d.family.words root).length → JetLeg)
    (hmask : d.mask root α) (hb : (α (order 0)).1.val % 2 = 0)
    (hw : (α (order 1)).1.val % 2 ≠ 0) :
    let first := (d.family.words root).get (order 0)
    let second := (d.family.words root).get (order 1)
    (∃ i l : Fin d.pairs,
      first = sourceBlackBlock d.pairs d.external i ∧
      second = sourceWhiteBlock d.pairs d.external l) ∨
    (∃ (i : Fin d.pairs) (slot : Fin d.external),
      first = sourceBlackBlock d.pairs d.external i ∧
      second = sourceRetainedBlock d.pairs d.external slot) ∨
    (∃ (slot : Fin d.external) (l : Fin d.pairs),
      first = sourceRetainedBlock d.pairs d.external slot ∧
      second = sourceWhiteBlock d.pairs d.external l) := by
  intro first second
  have internal (u : Fin (d.pairs + d.pairs + d.external)) (hu : u.val < d.pairs + d.pairs) :
      (∃ i : Fin d.pairs, u = sourceBlackBlock d.pairs d.external i) ∨
      (∃ i : Fin d.pairs, u = sourceWhiteBlock d.pairs d.external i) := by
    by_cases h : u.val < d.pairs
    · exact Or.inl ⟨⟨u.val, h⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨⟨u.val - d.pairs, by omega⟩, Fin.ext ?_⟩
      change u.val = d.pairs + (u.val - d.pairs)
      omega
  have black (hf : first.val < d.pairs + d.pairs) :
      ∃ i : Fin d.pairs, first = sourceBlackBlock d.pairs d.external i := by
    obtain h | ⟨i, hi⟩ := internal first hf
    · exact h
    · exact ((d.mask_internal_color root (order 0) α hmask).2 i hi hb).elim
  have white (hs : second.val < d.pairs + d.pairs) :
      ∃ l : Fin d.pairs, second = sourceWhiteBlock d.pairs d.external l := by
    obtain ⟨i, hi⟩ | h := internal second hs
    · exact (hw ((d.mask_internal_color root (order 1) α hmask).1 i hi)).elim
    · exact h
  rcases sourceRGBilinearHistory_retention_cases hr d.family h root order with
    ⟨hf, hs⟩ | ⟨hf, slot, hs⟩ | ⟨hs, slot, hf⟩
  · obtain ⟨i, hi⟩ := black hf
    obtain ⟨l, hl⟩ := white hs
    exact Or.inl ⟨i, l, hi, hl⟩
  · obtain ⟨i, hi⟩ := black hf
    exact Or.inr (Or.inl ⟨i, slot, hi, hs⟩)
  · obtain ⟨l, hl⟩ := white hs
    exact Or.inr (Or.inr ⟨slot, l, hf, hl⟩)

end TiltedIsing.Impl.RG

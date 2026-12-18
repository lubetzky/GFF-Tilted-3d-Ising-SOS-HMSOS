-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredAddressTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredTrimAddress

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredCarryAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteCarry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear
import Mathlib.Tactic

/-! # Translation of prescribed singleton children on the common cutoff -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private def sourceCheckLegs : Fin 2 → JetLeg :=
  fun i => ((![jetBlackLabel 0, jetWhiteLabel 0] : Fin 2 → Fin 4) i, JetMultiIndex.zero)

/-- Read the actual carry and its fresh source mark on the ordered on-site
bilinear. Translating its labeled edge changes the very schedule entry
used by both addresses. -/
theorem item5_localCarry_coefficients (D : KernelChart) (j : ℕ) (hj : j ≠ 0)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : CoefficientRgEdge) :
    let l : Fin 2 → JetLeg :=
      fun i => ((![jetBlackLabel 0, jetWhiteLabel 0] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
    let slot : Item5RemainderSlot := ⟨[e], 2, l, fun _ => anchor e⟩
    Item5CarryPart.coefficient (Item5CenteredState.localState D) H Γ slot (.inr ()) = Γ e 0 0 ∧
    Item5CarryMark.coefficient (Item5CenteredState.localState D) (Item5CenteredState.localState D)
      H H' Γ Γ' slot (.inr (.inr ())) = Γ' e 0 0 - Γ e 0 0 := by
  intro l slot
  have hs :
      ∀ (h : Hist j) γ, (Item5CenteredState.localState D).prepared h γ
        slot.word slot.degree slot.legs slot.positions = γ e 0 0 := by
    intro h γ
    simp only [slot, Item5CenteredState.prepared, Item5CenteredState.localState,
      KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize, and_true, mul_zero, zero_add]
    rw [ite_eq_left hj]
    simpa only [l, Pi.zero_apply, zero_add, ite_true] using
      item5_sourceLocal_coefficient e (γ e) 0 0 0
  exact ⟨hs H Γ, congrArg₂ (· - ·) (hs H' Γ') (hs H Γ)⟩

private theorem sourceCheck_prepared {D : KernelChart} (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (e : CoefficientRgEdge) :
    B.jointFiniteInput F 1 [e] 2 sourceCheckLegs (fun _ => anchor e) =
      B.source 1 e 0 0 := by
  have ha : jetWordOrder sourceCheckLegs = 0 := by
    simp [sourceCheckLegs, jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
  have hzero := B.jointFiniteSource_singleton_order_zero F 0 e sourceCheckLegs (fun _ => anchor e) ha
  simp only [Item5PrimitivePrefix.jointFiniteInput, KernelChart.sourceInput,
    sourceRGRawAdd, sourceRGRawNormalize, hzero, mul_zero, zero_add, and_true]
  rw [ite_eq_left Nat.one_ne_zero]
  unfold sourceCheckLegs
  simpa only [Pi.zero_apply, zero_add, ite_true] using
    item5_sourceLocal_coefficient e (B.source 1 e) 0 0 0

private theorem sourceCheck_complete {D : KernelChart} (B : Item5PrimitivePrefix D)
    (e : CoefficientRgEdge) :
    B.sourcePrepared 1 [e] 2 sourceCheckLegs (fun _ => anchor e) = B.source 1 e 0 0 := by
  rw [show B.sourcePrepared 1 [e] 2 sourceCheckLegs (fun _ => anchor e) =
    sourceLocal e (B.source 1 e) 2 sourceCheckLegs (fun _ => anchor e) from
      B.sourcePrepared_succ_zero_bilinear 0 e ![jetBlackLabel 0, jetWhiteLabel 0] _]
  unfold sourceCheckLegs
  simpa only [Pi.zero_apply, zero_add, ite_true] using
    item5_sourceLocal_coefficient e (B.source 1 e) 0 0 0

/-- The prescribed-admissibility class allows size-bounded source schedules
supported at a single anchor. On an actual prepared recursive child, such a
schedule gives a positive norm at the origin and zero at its translate,
both before and after restricting to any common cutoff. The example
works on any chart and uses no sampler restriction. -/
theorem Item5PrescribedExpansion.exists_admissible_singleton_child_norm_ne_translate
    {D : KernelChart} (X : Item5PrescribedExpansion D)
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ}
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η 1) (hCs : 0 < Cs) (hη : 0 ≤ η) :
    ∃ Y : Item5PrescribedExpansion D, Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η 1 ∧
      ∃ (e f : CoefficientRgEdge) (t : Pt) (l : Fin 2 → JetLeg),
        f.2 = e.2 ∧ anchor f = anchor e + t ∧
        ‖Y.toPrimitive.sourcePrepared 1 [e] 2 l (fun _ => anchor e)‖ = Cs ∧
        ‖Y.toPrimitive.sourcePrepared 1 [f] 2 l (fun _ => anchor e + t)‖ = 0 ∧
        ∀ F : Item5JointWindow,
          ‖Y.toPrimitive.jointFiniteInput F 1 [e] 2 l (fun _ => anchor e)‖ = Cs ∧
          ‖Y.toPrimitive.jointFiniteInput F 1 [f] 2 l (fun _ => anchor e + t)‖ = 0 := by
  classical
  let Y : Item5PrescribedExpansion D :=
    { X with source := fun j e _ _ => if j = 1 ∧ anchor e = 0 then (Cs : ℂ) else 0 }
  have hadd : Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η 1 := by
    obtain ⟨h0, ho, hl, hsym, htrans, hm, h⟩ := hX
    refine ⟨h0, ho, hl, hsym, htrans, hm, ?_⟩
    intro j hj
    obtain ⟨hh, hz, hout, _, hp⟩ := h j hj
    refine ⟨hh, hz, hout, ?_, hp⟩
    intro e v w
    have hpow : 1 ≤ (2 : ℝ) ^ (η * (j : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hη (Nat.cast_nonneg _))
    change ‖(if j = 1 ∧ anchor e = 0 then (Cs : ℂ) else 0)‖ ≤ _
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCs]
      exact le_mul_of_one_le_right hCs.le hpow
    · rw [norm_zero]
      positivity
  let t : Pt := (1, 0)
  let e := item5SourceAt 0 0
  let f := item5SourceAt t 0
  have he : anchor e = 0 := item5SourceAt_anchor _ _
  have hf : anchor f = t := item5SourceAt_anchor _ _
  have ht : t ≠ 0 := by decide
  have hshift : anchor e + t = anchor f := by rw [he, hf, zero_add]
  have hleft : ‖Y.toPrimitive.source 1 e 0 0‖ = Cs := by
    simp [Item5PrescribedExpansion.toPrimitive, Y, he, Real.norm_eq_abs, abs_of_pos hCs]
  have hright : ‖Y.toPrimitive.source 1 f 0 0‖ = 0 := by
    simp [Item5PrescribedExpansion.toPrimitive, Y, hf, ht]
  refine ⟨Y, hadd, e, f, t, sourceCheckLegs, rfl, hshift.symm, ?_, ?_, ?_⟩
  · rw [sourceCheck_complete]
    exact hleft
  · rw [hshift, sourceCheck_complete]
    exact hright
  · intro F
    rw [hshift, sourceCheck_prepared, sourceCheck_prepared]
    exact ⟨hleft, hright⟩

/-- Selection of source-trim columns depends only on the source count.
The absolute anchor and the field locations do not enter the cutoff. -/
theorem Item5SourceTrimAddress.window_eq_of_tail_empty_iff
    (Z : Item5SamplingWindow) (u v : PosWord) (n : ℕ)
    (h : u.2 = [] ↔ v.2 = []) : window Z u n = window Z v n := by
  simp only [window, h]

/-- The actual singleton bilinear trim uses the same sampler column
under simultaneous translation of the source edge and the fields.
The query positions shift with the anchor. -/
theorem Item5SourceTrimAddress.bilinearProbe_translate
    (D : KernelChart) (k : ℕ) (e f : CoefficientRgEdge) (t : Pt)
    (h : anchor f = anchor e + t)
    (a : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2))
    (b : Unit ⊕ ((Fin 2 → Pt) × Fin 2 × Fin 2 × Pt)) :
    let old := bilinearProbe D k e a x π b
    let new := bilinearProbe D k f a (fun i => x i + t) π b
    new.weight = old.weight ∧ ∃ hd : new.slot.degree = old.slot.degree, ∀ i : Fin new.slot.degree,
      new.slot.positions i = old.slot.positions (Fin.cast hd i) + t := by
  cases b with
  | inl _ => exact ⟨rfl, rfl, fun _ => rfl⟩
  | inr u =>
    constructor
    · simp only [bilinearProbe, h, add_sub_add_right_eq_sub]
    · refine ⟨rfl, fun i => ?_⟩
      simp only [bilinearProbe, h, add_assoc]
      rfl

private theorem allocated_map {r : ℕ} (f : CoefficientRgEdge → CoefficientRgEdge)
    (e : SourceWord) (owner : Fin e.length → Fin r) (i : Fin r) :
    subword (e.map f) (fun j => owner (Fin.cast (List.length_map (as := e) f) j)) i =
      (subword e owner i).map f := by
  unfold subword
  rw [List.map_filterMap]
  have hlist :
      (List.ofFn fun j : Fin (e.map f).length =>
        (owner (Fin.cast (List.length_map (as := e) f) j), (e.map f).get j)) =
      (List.ofFn fun j : Fin e.length => (owner j, e.get j)).map
        (fun z => (z.1, f z.2)) := by
    rw [List.map_ofFn]
    refine (List.ofFn_congr (List.length_map (as := e) f) _).trans ?_
    congr 1
    funext j
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, List.get_eq_getElem,
      List.getElem_map]
    rfl
  rw [hlist, List.filterMap_map]
  apply congrArg (fun a => List.filterMap a (List.ofFn fun j : Fin e.length => (owner j, e.get j)))
  funext z
  by_cases hz : z.1 = i <;> simp [hz]

/-- For the marked Wick window, translating the edges of the entire
labeled source word and the internal and external centers preserves
selection on the same relative cutoff. The distinguished occurrence and
all allocation slots survive the translation. -/
theorem Item5FieldRootAddress.translate_sources_mem_window
    {n : ℕ} {e : SourceWord} (D : KernelChart) (j : ℕ) (F : LatticeWindow)
    (x : Fin n → Pt) (t : Pt) (i : Item5FieldRootAddress n e) :
    let shift := fun f : CoefficientRgEdge => item5SourceAt (anchor f + t) f.2
    let a := i.2.translate t
    let u : Item5FieldRootAddress n (e.map shift) :=
      ⟨i.1, (fun k => a.1 (Fin.cast (List.length_map (as := e) shift) k)), a.2⟩
    u ∈ window D j F (fun k => x k + t) ↔ i ∈ window D j F x := by
  classical
  intro shift a u
  have ht := i.translate_mem_window D j F x t
  refine Iff.trans ?_ ht
  rw [window, window, Finset.mem_sigma, Finset.mem_sigma]
  apply and_congr_right
  intro _
  let d := i.1.datum
  let Z := F.internalAt (fun k : Fin d.external => x (Fin.cast i.1.external_eq k) + t) d.pairs
  let v : Item5CenteredAddress d.family (e.map shift) := u.2
  change v ∈ Item5CenteredAddress.window (a := d.family) (e := e.map shift) Z
      (Item5CenteredState.selection D j) ↔
    a ∈ Item5CenteredAddress.window (a := d.family) (e := e) Z
      (Item5CenteredState.selection D j)
  have hv := Item5CenteredAddress.mem_window (r := i.1.siblings) (q := d.pairs)
    (n := d.external) (a := d.family) Z (Item5CenteredState.selection D j) v
  have ha := Item5CenteredAddress.mem_window (r := i.1.siblings) (q := d.pairs)
    (n := d.external) (a := d.family) Z (Item5CenteredState.selection D j) a
  refine hv.trans (Iff.trans ?_ ha.symm)
  simp only [Item5CenteredAddress.selected, v, u, allocated_map, Item5CenteredState.selection,
    List.map_eq_nil_iff]

private theorem sum_map_get {α β : Type} (l : List α) (f : α → β) (w : β → ℝ) :
    (∑ i : Fin (l.map f).length, w ((l.map f).get i)) =
      ∑ i : Fin l.length, w (f (l.get i)) := by
  apply Fintype.sum_equiv (finCongr (List.length_map (as := l) f))
  intro i
  simp only [List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast]

/-- The same tagged restriction and the same absolute segment costs
apply when all the recorded segments of an occurrence are translated.
The shell of each Wick line is retained. -/
theorem Item5AddressFamily.allSegmentsWeight_translate
    (D : KernelChart) (τ : ℝ) (keep : List (Option ℕ) → Prop) (tags : List (Option ℕ))
    (lines : List Item5WickLink) (edges : List (Pt × Pt)) (t : Pt) :
    allSegmentsWeight D τ keep tags
        (lines.map fun l => ⟨l.shell, l.black + t, l.white + t⟩)
        (edges.map fun l => (l.1 + t, l.2 + t)) =
      allSegmentsWeight D τ keep tags lines edges := by
  have h (s : ℝ) (x y : Pt) :
      conditionalRGScaledEdgeLength s (x + t) (y + t) = conditionalRGScaledEdgeLength s x y := by
    simp only [conditionalRGScaledEdgeLength, Prod.fst_add, Prod.snd_add, Int.cast_add,
      add_sub_add_right_eq_sub]
  have hlines := sum_map_get lines (fun l => (⟨l.shell, l.black + t, l.white + t⟩ : Item5WickLink))
    (fun l => conditionalRGScaledEdgeLength (infraredScale D.shell l.shell) l.black l.white)
  have hedges := sum_map_get edges (fun l => (l.1 + t, l.2 + t))
    (fun l => conditionalRGScaledEdgeLength (infraredScale D.shell 0) l.1 l.2)
  simp only [allSegmentsWeight, hlines, hedges, h]

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioCutoffMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchOccurrenceArity

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceProbe
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass
import Mathlib.Tactic

/-! # Coverage of the fresh unary ratio fibres on the original cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5CenteredAddress Item5RemainderSlot

variable {D : KernelChart}

private theorem unaryRatioChild_eq_of_requests
    (P Q : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (i : (P.addressRemainder j (k.predecessor.atAnchor 0)).Ix) :
    let r := k.parent
    let d := k.color
    let π := k.parentPermutation
    let a := sourceUnaryAt h (r.atAnchor 0).word k.centers
    let l := r.2.2 ∘ π ∘ Fin.cast k.degree_eq
    let x := r.2.1.1 ∘ π ∘ Fin.cast k.degree_eq
    let H : Hist j := fun t => P.history t.val
    let K : Hist j := fun t => Q.history t.val
    let s := a.childSlot l x 0
    let hs : k.predecessor.atAnchor 0 = s := r.unaryInput_atAnchor_zero d k.degree_eq π h k.centers
    ∀ {L R M : ℂ}
      (hr : a.childRequests (D := D) H K (P.source j) (Q.source j) d.datum.mask l x 0 =
        unarySelectedRequests s L R M),
      let E := a.unarySelectedChildEquiv (D := D) H K (P.source j) (Q.source j) d.datum.mask
        (P.paired j).value (Q.paired j).value l x (P.addressRemainder j) (Q.addressRemainder j)
        (P.addressRemainderChange Q j) rfl hr
      P.unaryRatioChild Q j k h i =
        E.symm ⟨1, Equiv.cast (congrArg (fun p => (P.addressRemainder j p).Ix) hs) i⟩ := by
  intro r d π a l x H K s hs L R M hr E
  let hex := a.exists_unarySelectedRequests (D := D) H K (P.source j) (Q.source j) d.datum.mask l x rfl
  let v := Equiv.cast (congrArg (fun p => (P.addressRemainder j p).Ix) hs) i
  let repl (L' R' M' : ℂ) (hf :
      a.childRequests (D := D) H K (P.source j) (Q.source j) d.datum.mask l x 0 =
        unarySelectedRequests s L' R' M') :=
    (a.unarySelectedChildEquiv (D := D) H K (P.source j) (Q.source j) d.datum.mask
      (P.paired j).value (Q.paired j).value l x (P.addressRemainder j) (Q.addressRemainder j)
      (P.addressRemainderChange Q j) rfl hf).symm ⟨1, v⟩
  have congr (L' R' M' : ℂ) (hf : a.childRequests (D := D) H K (P.source j) (Q.source j)
      d.datum.mask l x 0 = unarySelectedRequests s L' R' M') :
      repl L' R' M' hf = repl L R M hr := by
    have he := hf.symm.trans hr
    simp only [unarySelectedRequests, List.cons.injEq, Item5ChildRequest.localTerm.injEq,
      Item5ChildRequest.oldRemainder.injEq, Item5ChildRequest.markedRemainder.injEq,
      true_and, and_true] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    rfl
  exact congr _ _ _ hex.choose_spec.choose_spec.choose_spec

private theorem unaryRatio_original_repack
    (P Q : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (i : (P.addressRemainder j (k.predecessor.atAnchor 0)).Ix) :
    let I := fieldMarksIx P Q j (P.addressRemainder j) (Q.addressRemainder j)
      (P.addressRemainderChange Q j)
    P.unaryRatioOriginal Q j k h i =
      (⟨k.parent, ⟨k.parentPermutation, Equiv.cast
        (congrArg I (k.parent.exteriorProbe_atAnchor_zero_slot D k.parentPermutation).symm)
        ⟨ratioLabelAddress k h, P.unaryRatioChild Q j k h i⟩⟩⟩ :
        Σ s : Item5RelativeSourceSlot m, (P.sourceWickAddresses Q j true (s.atAnchor 0)).Ix) :=
  rfl

/-- A nonzero canonical child row at an absolute anchor is restored
from the same relative old-remainder occurrence. -/
theorem exists_unaryRatioChild_of_probe_ne_zero
    (X Y : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let P := X.replaceBefore Y j
    let Q := X.replaceBefore Y (j + 1)
    let p := ratioLabelSlot k
    let a := ratioLabelAddress k h
    ∀ b : fieldMarksChildIx P Q j (P.addressRemainder j) (Q.addressRemainder j)
        (P.addressRemainderChange Q j) p a,
      P.sourceWickProbeMass Q F j true (p.translateSources u)
          (translateFieldMarksFiber P Q j u p (P.translateRemainder u j)
            (Q.translateRemainder u j) (P.translateRemainderChange Q u j) ⟨a, b⟩) w W ≠ 0 →
      ∃ i, b = P.unaryRatioChild Q j k h i := by
  intro P Q p a b hb
  let r := k.parent
  let d := k.color
  let π := k.parentPermutation
  let l := r.2.2 ∘ π ∘ Fin.cast k.degree_eq
  let x := r.2.1.1 ∘ π ∘ Fin.cast k.degree_eq
  let v := sourceUnaryAt h (r.atAnchor 0).word k.centers
  let H : Hist j := fun t => P.history t.val
  let K : Hist j := fun t => Q.history t.val
  let Γ := P.source j
  let Γ' := Q.source j
  let g := (P.paired j).value
  let g' := (Q.paired j).value
  let old := P.addressRemainder j
  let new := Q.addressRemainder j
  let marked := P.addressRemainderChange Q j
  let ho := P.translateRemainder u j
  let hn := Q.translateRemainder u j
  let hm := P.translateRemainderChange Q u j
  let v' := (translateWord u) v
  let x' := fun t => x t + u
  let s := v.childSlot l x 0
  let s' := v'.childSlot l x' 0
  have hs : k.predecessor.atAnchor 0 = s := r.unaryInput_atAnchor_zero d k.degree_eq π h k.centers
  have hs' : s' = s.translateSources u := v.childSlot_translateWord u l x 0
  have he : (r.atAnchor 0).word ≠ [] := by rw [r.atAnchor_zero]; exact List.cons_ne_nil _ _
  have he' : ((r.atAnchor 0).word.map (item5TranslateSource u)) ≠ [] :=
    fun h => he (List.map_eq_nil_iff.mp h)
  have hr := v.childRequests_selectedPositiveUnary_eq (D := D) he d H K Γ Γ' l x rfl rfl
  have hr' := v'.childRequests_selectedPositiveUnary_eq (D := D) he' d H K Γ Γ' l x' rfl rfl
  dsimp only at hr hr'
  let z (G : Hist j) := if d.datum.mask 0 s.legs then (1 + KernelChart.z G)⁻¹ ^ (s.degree / 2) else 0
  let z' (G : Hist j) := if d.datum.mask 0 s'.legs then (1 + KernelChart.z G)⁻¹ ^ (s'.degree / 2) else 0
  have ha : v.childRequests (D := D) H K Γ Γ' d.datum.mask l x 0 =
      unarySelectedRequests s 0 (z K - z H) (z K) := hr
  have htmp : v'.childRequests (D := D) H K Γ Γ' d.datum.mask l x' 0 =
      unarySelectedRequests s' 0 (z' K - z' H) (z' K) := hr'
  have hc : v'.childRequests (D := D) H K Γ Γ' d.datum.mask l x' 0 =
      unarySelectedRequests (s.translateSources u) 0 (z' K - z' H) (z' K) :=
    htmp.trans (congrArg (fun t => unarySelectedRequests t 0 (z' K - z' H) (z' K)) hs')
  let E := v.unarySelectedChildEquiv (D := D) H K Γ Γ' d.datum.mask g g' l x old new marked rfl ha
  let E' := v'.unarySelectedChildEquiv (D := D) H K Γ Γ' d.datum.mask g g' l x' old new marked rfl hc
  let T := v.translateChildAddresses (D := D) u H K Γ Γ' d.datum.mask g g' l x ho hn hm
  have hgate₀ := P.sourceWickProbeMass_translate_le_childMass Q F j true u p a b w W
  let b' := a.2.translateChildAddresses (D := D) (j := j) u (fun k => P.history k.val)
    (fun k => Q.history k.val) (P.source j) (Q.source j) a.1.datum.mask
    (P.paired j).value (Q.paired j).value (fun k => p.legs (Fin.cast a.1.external_eq k))
    (fun k => p.positions (Fin.cast a.1.external_eq k)) ho hn hm b
  have hindex : HEq b' (T b) := HEq.rfl
  have hfamily := fieldMarksChildren_translate P Q j p a u
  have hmass := trimOccurrenceMass_eq_of_heq hfamily F w W hindex
  have join {p q r : ENNReal} (h : p ≤ q) (he : q = r) : p ≤ r := h.trans_eq he
  have hgate := join hgate₀ hmass
  have hmoved := v'.unaryBirthChildMass_cases (D := D) H K Γ Γ' d.datum.mask g g' l x' old new marked rfl hc
    (X.coefficient_addressRemainderChange_eq_zero_at_birth Y j (s.translateSources u)) F w W (T b)
  rcases hmoved with hmoved | ⟨i', hi', -⟩
  · exfalso
    apply hb
    have join {a b : ENNReal} (h : a ≤ b) (hz : b = 0) : a = 0 :=
      le_antisymm (h.trans_eq hz) zero_le
    change _ ≤ trimOccurrenceMass
      (v'.addressChildren (D := D) H K Γ Γ' d.datum.mask g g' l x' old new marked) F w W (T b) at hgate
    exact join hgate hmoved
  · let i := (ho s).symm i'
    have hi := v.unarySelectedChildEquiv_translate_ratio (D := D) u H K Γ Γ' d.datum.mask g g' l x
      ho hn hm rfl ha hc i
    have htranslate : E' (T (E.symm ⟨1, i⟩)) = ⟨1, i'⟩ :=
      hi.trans (congrArg (Sigma.mk (1 : Fin 3)) ((ho s).apply_symm_apply i'))
    have heq : b = E.symm ⟨1, i⟩ := T.injective (E'.injective (hi'.trans htranslate.symm))
    let i₀ := (Equiv.cast (congrArg (fun t => (old t).Ix) hs)).symm i
    have halign := P.unaryRatioChild_eq_of_requests Q j k h i₀ ha
    have hrest :=
      (Equiv.cast (congrArg (fun t => (old t).Ix) hs)).apply_symm_apply i
    have hd : P.unaryRatioChild Q j k h i₀ = E.symm ⟨1, i⟩ :=
      halign.trans (congrArg (fun i : (old s).Ix => E.symm ⟨1, i⟩) hrest)
    exact ⟨i₀, heq.trans hd.symm⟩

private theorem exists_inl_of_child_mark {I J K : Type} (m : I ⊕ (J ⊕ K))
    (h : WickMarkKind.ofSum m = .child) : ∃ i, m = .inl i := by
  rcases m with i | (k | k)
  · exact ⟨i, rfl⟩
  · cases h
  · cases h

/-- On the original common cutoff every selected-child unary birth row
is bounded by the fibre of its exterior ratio columns. The same map works
for every weight on the original tags and scale-labelled segments. -/
theorem sourceWickUnary_ratio_row_le_exterior_fibre
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let P := X.replaceBefore Y j
    let Q := X.replaceBefore Y (j + 1)
    let A := P.sourceWickAddresses Q j true
    let T := D.item5PositiveAddressTransport.wick P Q j true m
    let J := Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix
    let map := P.unaryRatioCutoffMap Q j m
    ∀ (u : Pt) (a : J),
      let row := item5RelativeOccurrenceRow A T F w κ b s t u
      (if P.sourceWickMarkKind Q j true (a.1.atAnchor 0) a.2 = .child then row a else 0) ≤
        ∑' c : {c // map c = some a}, (map c.val).elim 0 row := by
  intro P Q A T J map u a row
  rcases a with ⟨r, π, v⟩
  let a : J := ⟨r, ⟨π, v⟩⟩
  let p := ((r.atAnchor 0).exteriorProbe D π).slot
  let W := r.weight κ b s t u
  change (if WickMarkKind.ofSum v.1.2.2.2.2.2 = .child then row a else 0) ≤
    ∑' c : {c // map c = some a}, (map c.val).elim 0 row
  by_cases hmark : WickMarkKind.ofSum v.1.2.2.2.2.2 = .child
  · simp only [ite_eq_left hmark]
    by_cases hz : row a = 0
    · rw [hz]
      exact zero_le
    have hrow := P.relativeWickOccurrenceRow_eq_anchorZeroProbe Q j m true r u F w κ b s t π v
    have hmem : v.1 ∈ (Item5FieldRootAddress.window D j (F.1.lattice j) p.positions).filter
        (fun i => decide (i.1.siblings = 0) = true) := by
      by_contra hmiss
      have hm := P.sourceWickProbeMass_translate_eq_zero_of_not_mem Q F j true u p v hmiss w W
      have join {x y z : ENNReal} (h : x = y * z) (hz : z = 0) : x = 0 := by rw [h, hz, mul_zero]
      apply hz
      with_reducible exact join hrow hm
    have hchild := exists_inl_of_child_mark _ hmark
    have hcover := P.exists_unaryRatioLabel_of_selected Q j m F r π v hmem hchild
    rcases hcover with ⟨k, h, l, hl⟩
    let I := fieldMarksIx P Q j (P.addressRemainder j) (Q.addressRemainder j)
      (P.addressRemainderChange Q j)
    let p' := ratioLabelSlot k
    let hslot := k.parent.exteriorProbe_atAnchor_zero_slot D k.parentPermutation
    let vl : I p' := ⟨ratioLabelAddress k h, l⟩
    let vl₀ := Equiv.cast (congrArg I hslot.symm) vl
    let al : J := ⟨k.parent, ⟨k.parentPermutation, vl₀⟩⟩
    have hal : al = a := hl
    have hrow' := P.relativeWickOccurrenceRow_eq_anchorZeroProbe Q j m true
      k.parent u F w κ b s t k.parentPermutation vl₀
    let W' := k.parent.weight κ b s t u
    have hslotMass := P.sourceWickProbeMass_translate_eq_of_slot Q j u hslot vl F w W'
    have hnonzero :
      P.sourceWickProbeMass Q F j true (p'.translateSources u)
        (translateFieldMarksFiber P Q j u p' (P.translateRemainder u j) (Q.translateRemainder u j)
          (P.translateRemainderChange Q u j) vl) w W' ≠ 0 := by
      intro hzero
      apply hz
      have join {x y v z : ENNReal} (h : x = y * v) (hs : v = z) (hz : z = 0) : x = 0 := by
        rw [h, hs, hz, mul_zero]
      have he : row al = 0 := by with_reducible exact join hrow' hslotMass hzero
      exact (congrArg row hal).symm.trans he
    obtain ⟨i, hi⟩ := X.exists_unaryRatioChild_of_probe_ne_zero Y j k h u F w W' l hnonzero
    have hrestore := P.unaryRatio_original_repack Q j k h i
    have hrestore' : P.unaryRatioOriginal Q j k h i = a := by
      rw [hrestore, ← hi]
      exact hal
    have hf : map (k.column i) = some a :=
      (P.unaryRatioCutoffMap_column Q j k h i).trans (congrArg some hrestore')
    let c : {c // map c = some a} := ⟨k.column i, hf⟩
    have hsum := ENNReal.le_tsum (f := fun c : {c // map c = some a} =>
      (map c.val).elim 0 row) c
    change (map (k.column i)).elim 0 row ≤ _ at hsum
    simpa only [hf, Option.elim] using hsum
  · exact (ite_eq_right hmark).trans_le zero_le

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

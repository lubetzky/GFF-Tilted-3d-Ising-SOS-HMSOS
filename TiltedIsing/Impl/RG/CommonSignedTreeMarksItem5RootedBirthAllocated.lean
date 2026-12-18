-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthFixedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedAdmissible

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySlices
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthPositiveSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthLocalActivity

/-! # Child-marked births from the predecessor arrays at a positive shell -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5InputComponent (birthLocalSize)

/-- Activity of the selected or untouched component of an allocated birth
child, in the original predecessor weights. A component absent from the
actual selection contributes zero. -/
@[expose] noncomputable def birthChildComponentCap
    {D : KernelChart} {r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ b R Cs Cd M : ℝ) (keep : List (Option ℕ) → Prop)
    (k i : Fin r) (c : Item5InputComponent) (l : ℕ) (pred : ENNReal) : ENNReal :=
  let t := j + 1
  let s := infraredScale D.shell t
  let Z := if i < k then Y else X
  let H : Hist t := fun u => X.history u.val
  let K : Hist t := fun u => Y.history u.val
  let ζ := 1 + KernelChart.z H
  let ξ := 1 + KernelChart.z K
  let ξi := 1 + KernelChart.z (fun u : Fin (t + 1) => Z.history u.val)
  if c ∈ Item5CenteredState.selection D t (List.replicate l (0, 0)) then
    if l = 0 then
      if i = k then
        let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
          2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
        (if keep [] then ENNReal.ofReal (C * birthLocalSize H K) else 0) +
          (if c = .regular then ENNReal.ofReal (18 * ‖ξ - ζ‖) *
            Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s else 0)
      else
        inheritedChildLabelCap Z Z j F κ τ b R Cs keep k i c 0 pred
    else
      let singleton C := (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C))
      if i = k then ENNReal.ofReal (18 * ‖ξ - ζ‖) * pred +
        ‖ζ‖ₑ * (if l = 1 ∧ keep [] then singleton Cd else 0)
      else pred + ‖ξi‖ₑ * (if l = 1 ∧ keep [] then singleton Cs else 0)
  else 0

private theorem birth_selection_of_allocated {D : KernelChart} {r m : ℕ}
    (t : ℕ) (owner : Fin m → Fin r) (i : Fin r) (e : {p // owner p = i} → CoefficientRgEdge) :
    Item5CenteredState.selection D t ((item5AllocationSlots owner i).map e) =
      Item5CenteredState.selection D t (List.replicate (item5AllocationSlots owner i).length (0, 0)) := by
  have he (l l' : SourceWord) (h : l.length = l'.length) : (l = []) = (l' = []) := by
    simp only [← List.length_eq_zero_iff, h]
  have hm : ((item5AllocationSlots owner i).map e).length =
      (List.replicate (item5AllocationSlots owner i).length ((0, 0) : CoefficientRgEdge)).length := by
    rw [List.length_map, List.length_replicate]
  unfold Item5CenteredState.selection
  simp only [he _ _ hm]

/-- The original child-marked branch birth at a positive shell, on one
ordered allocation and component tuple. The tagged product includes
each possible provider, including an untouched sibling. -/
theorem birthFixedAllocation_env_of_predecessorRows
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : (d : JetKernelOneStepColorDatum (r + 2)) → (i : Fin (r + 2)) →
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin (r + 2)) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M Cs Cd : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (pred : Bool → Fin (r + 2) → ENNReal) :
    let t := j + 1
    let X := P.replaceBefore Q t
    let Y := P.replaceBefore Q (t + 1)
    let s := infraredScale D.shell t
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let l i := (item5AllocationSlots owner i).length
    let B tag i := birthChildComponentCap X Y j F κ τ b (M * s) Cs Cd M
      (keep tag) k i (c i) (l i) (pred tag i)
    let cap := ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (c₁ / cΓ) ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1))
    (95 / 96 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 97 / 96 → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 →
    ‖(K (Fin.last t)).1‖ ≤ 1 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 →
    D.item5ShellControl t (X.paired t) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    (∀ e v w, ‖X.source t e v w‖ ≤ Cs) →
    (∀ e v w, ‖Y.source t e v w‖ ≤ Cs) →
    (∀ e v w, ‖Y.source t e v w - X.source t e v w‖ ≤ Cd) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag,
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s < ⊤) →
    (∀ tag i, 0 < l i → pred tag i < ⊤) →
    (∀ tag o, l k = o + 1 →
      Env (item5RelativeOccurrenceRow (X.addressRemainder t)
        (D.item5PositiveAddressTransport.remainder X t o) F (w tag) κ b s s) (pred tag k)) →
    (∀ tag i o, l i = o + 1 → i ≠ k →
      Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder t) (Y.addressRemainder t) (decide (i < k)))
        (siblingRelativeTransport X Y t (decide (i < k)) o) F (w tag) κ b s s) (pred tag i)) →
    Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := t)
      (pivot := pivot) (owner := owner) (c := c) (k := k) F κ τ b (keep false))
      (cap * ∏ i, B false i) ∧
    Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := t)
      (pivot := pivot) (owner := owner) (c := c) (k := k) F κ τ b (keep true))
      (cap * ∑ p, ∏ i, B (i == p) i) := by
  intro t X Y s H K ζ ξ keep w l B cap hlo hhi hlo' hhi' hK hreserve hg hCs hCs' hCd hOrd hFinite hSel hSib
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hlo)
  have hξ : ξ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hlo')
  let R := M * s
  have hR : 0 ≤ R := mul_nonneg hM hs.le
  have hchild (tag : Bool) (i : Fin (r + 2)) :
      ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
        (∑' n, ∑ α, A n α) < ⊤ ∧ (∑' n, ∑ α, A n α) ≤ B tag i ∧
        ∀ (d : JetKernelOneStepColorDatum (r + 2)),
          let a := d.family
          let Z p := Item5ChildAllocation (L := JetLeg) a (pivot d) owner p
          let n := (a.words i).length
          let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (l i))
          ∃ U U' : Z i → ENNReal,
            (∑' z, U' z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ *
              (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) *
                ∑ α, if jetKernelOneStepWordColorMask (d.color i) α then A (d.degree i) α else 0) ∧
            ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
              (z : ∀ p, Z p) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
              let α p := (jetKernelOneStepRelativeOccurrence a (pivot d) (fun p => (z p).1) p).1
              let v : Item5BranchRootedLabel a m (pivot d) := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
              let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
              let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
                (X.source t) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
                (fun p => (α p, 0))).1
              ((∀ p, c p ∈ Item5CenteredState.selection D t ((item5AllocationSlots owner p).map (z p).2)) →
                Env (fun u p => e * rootedRequestMass X Y t d (pivot d) v F κ τ i (keep tag) u p) (U (z i))) ∧
                ENNReal.ofReal (L.elim 1 (fun _ => R)) * U (z i) ≤ U' (z i) := by
    by_cases hc : c i ∈ Item5CenteredState.selection D (j + 1) (List.replicate (l i) (0, 0))
    · by_cases he : l i = 0
      · have he' : item5AllocationSlots owner i = [] := List.length_eq_zero_iff.mp he
        by_cases hik : i = k
        · subst i
          let A := emptyBirthSelectedLabelMass X H K F κ τ b R (keep tag) (c k)
          have hsum := emptyBirthSelectedLabelMass_sum_le X H K F κ τ b R M hb hR hM
            (hhi.trans (by norm_num)) ((by norm_num : (1 / 2 : ℝ) ≤ 95 / 96).trans hlo') hK
            (keep tag) (c k) le_rfl (hOrd X (Or.inl rfl) tag)
          have hle : (∑' n, ∑ α, A n α) ≤ B tag k := by
            unfold B birthChildComponentCap
            rw [ite_eq_left hc, ite_eq_left he, ite_eq_left rfl]
            simpa only [A, R, add_sub_add_left_eq_sub] using hsum
          refine ⟨A, hsum.trans_lt ?_, hle, ?_⟩
          · apply ENNReal.add_lt_top.mpr
            constructor
            · split
              · exact ENNReal.ofReal_lt_top
              · exact ENNReal.zero_lt_top
            · split
              · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hOrd X (Or.inl rfl) tag)
              · exact ENNReal.zero_lt_top
          · intro d
            obtain ⟨U, U', hU, hrow⟩ := emptyBirthSelectedLabelSlices_of_regularMass
              P Q j d (pivot d) owner k he' c F κ τ b R hb hR (keep tag) hlo hlo' hhi
              (hOrd X (Or.inl rfl) tag)
            exact ⟨U, U', hU, fun π h z x => ⟨fun _ => (hrow π h z x).1, (hrow π h z x).2⟩⟩
        · let Z := if i < k then Y else X
          have hZ : Z = X ∨ Z = Y := by unfold Z; split <;> simp
          have hZlo : (95 / 96 : ℝ) ≤ ‖1 + (Z.history t).2‖ := by
            rcases hZ with hZ | hZ
            · rw [hZ]; exact hlo
            · rw [hZ]; exact hlo'
          have hZhi : ‖1 + (Z.history t).2‖ ≤ 97 / 96 := by
            rcases hZ with hZ | hZ
            · rw [hZ]; exact hhi
            · rw [hZ]; exact hhi'
          have hreg : Item5OrdinaryRow.mass
              (Z.inheritedOrdinaryRegularRows Z t F τ (keep tag) k i) κ b s s < ⊤ := by
            have hr : Z.inheritedOrdinaryRegularRows Z t F τ (keep tag) k i =
                emptyBirthPredecessorRows Z t F τ (keep tag) := by
              funext v
              simp only [Item5PrimitivePrefix.inheritedOrdinaryRegularRows, emptyBirthPredecessorRows,
                hik, ite_false, ite_self]
            rw [hr]
            exact hOrd Z hZ tag
          have hTaylor (hD : D.loc = .taylor) :
              Item5OrdinaryRow.mass (fun v => Z.inheritedTaylorChild Z t F τ (keep tag) k i
                (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
            rw [Z.inheritedTaylorChild_mass Z t F κ b τ (keep tag) k i]
            refine ENNReal.add_lt_top.mpr ⟨hreg, ?_⟩
            split
            · let G : Hist t := fun u => (if i < k then Z else Z).history u.val
              have hG : ‖1 + KernelChart.z G‖ ≤ 2 := by
                change ‖1 + ((if i < k then Z else Z).history t).2‖ ≤ 2
                rw [ite_self]
                exact hZhi.trans (by norm_num)
              exact (D.item5TaylorOldLocal_joined_le hD G κ b hG).trans_lt ENNReal.ofReal_lt_top
            · exact ENNReal.zero_lt_top
          let A := emptyChildLabelMass Z Z j F κ τ b R (keep tag) k i (c i)
          have hc' : c i ∈ Item5CenteredState.selection D (j + 1) [] := by
            simpa only [he, List.replicate_zero] using hc
          have hle : (∑' n, ∑ α, A n α) = B tag i := by
            unfold B birthChildComponentCap
            rw [ite_eq_left hc, ite_eq_left he, ite_eq_right hik]
            simp only [inheritedChildLabelCap, hc', ite_true, A, R, Z]
          have hcap := inheritedChildLabelCap_le_allocatedBudget Z Z j F κ τ b R Cs hb (keep tag)
            k i 0 (pred tag i) (c i) (fun _ => hreg) (fun _ => hTaylor)
          have hnorm : ‖1 + ((if i < k then Z else Z).history t).2‖ ≤ 2 := by
            simpa only [ite_self] using hZhi.trans (by norm_num : (97 / 96 : ℝ) ≤ 2)
          have hfin := inheritedEmptyChildBudget_lt_top_of_regularMass Z Z j F κ τ b R (max 1 M)
            hb hR (le_max_left ..) (mul_le_mul_of_nonneg_right (le_max_right ..) hs.le)
            (keep tag) k i hnorm hreg
          have hB : B tag i < ⊤ := by
            have hh := hcap.trans_lt (show inheritedAllocatedChildBudget Z Z j F κ τ b R Cs
                (keep tag) k i 0 (pred tag i) < ⊤ by
              simpa only [inheritedAllocatedChildBudget, ite_true] using hfin)
            unfold B birthChildComponentCap
            rw [ite_eq_left hc, ite_eq_left he, ite_eq_right hik]
            exact hh
          refine ⟨A, hle.trans_lt hB, hle.le, ?_⟩
          intro d
          obtain ⟨U, U', hU, hrow⟩ := emptyBirthSiblingLabelSlices_of_regularMass
            X Y j d (pivot d) owner k i hik he' c hc' F κ τ b R hb hR (keep tag)
            hζ hZlo hZhi hhi hreg
          exact ⟨U, U', hU, fun π h z x => ⟨fun _ => (hrow π h z x).1, (hrow π h z x).2⟩⟩
      · obtain ⟨o, ho⟩ := Nat.exists_eq_succ_of_ne_zero he
        by_cases hik : i = k
        · subst i
          obtain ⟨A, hA, hrows⟩ := positiveBirthChildLabelSlices_of_predecessor
            P Q t owner k ho F τ (keep tag) κ b Cd hb.le (pred tag k) hlo hlo' hhi hCd
            (hSel tag o ho)
          have hle : (∑' n, ∑ α, A n α) ≤ B tag k := by
            unfold B birthChildComponentCap
            rw [ite_eq_left hc, ite_eq_right he, ite_eq_left rfl]
            by_cases hs : o = 0 ∧ keep tag []
            · simpa only [ho, Nat.succ_inj, add_sub_add_left_eq_sub, hs, ite_true] using hA
            · simpa only [ho, Nat.succ_inj, add_sub_add_left_eq_sub, hs, ite_false] using hA
          have hB : B tag k < ⊤ := by
            simp only [B, birthChildComponentCap, hc, he, ite_true, ite_false]
            apply ENNReal.add_lt_top.mpr
            refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFinite tag k (Nat.pos_of_ne_zero he)),
              ENNReal.mul_lt_top enorm_lt_top ?_⟩
            split
            · exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
                (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
            · exact ENNReal.zero_lt_top
          exact ⟨A, hle.trans_lt hB, hle, fun d => by
            obtain ⟨U, hU, hrow⟩ := hrows d (pivot d) c R
            exact ⟨U, U, hU, hrow⟩⟩
        · let Z := if i < k then Y else X
          have hZlo : (95 / 96 : ℝ) ≤ ‖1 + (Z.history t).2‖ := by
            unfold Z; split <;> first | exact hlo' | exact hlo
          have hZsrc : ∀ e v w, ‖Z.source t e v w‖ ≤ Cs := by
            unfold Z; split <;> assumption
          obtain ⟨A, hA, hrows⟩ := positiveBirthSiblingLabelSlices_of_predecessor
            X Y t owner k i hik ho F τ (keep tag) κ b Cs hb.le (pred tag i)
            hζ hZlo hhi hZsrc (hSib tag i o ho hik)
          have hle : (∑' n, ∑ α, A n α) ≤ B tag i := by
            unfold B birthChildComponentCap
            rw [ite_eq_left hc, ite_eq_right he, ite_eq_right hik]
            by_cases hs : o = 0 ∧ keep tag []
            · simpa only [ho, Nat.succ_inj, hs, ite_true] using hA
            · simpa only [ho, Nat.succ_inj, hs, ite_false] using hA
          have hB : B tag i < ⊤ := by
            simp only [B, birthChildComponentCap, hc, he, hik, ite_true, ite_false]
            apply ENNReal.add_lt_top.mpr
            refine ⟨hFinite tag i (Nat.pos_of_ne_zero he), ENNReal.mul_lt_top enorm_lt_top ?_⟩
            split
            · exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
                (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
            · exact ENNReal.zero_lt_top
          exact ⟨A, hle.trans_lt hB, hle, fun d => by
            obtain ⟨U, hU, hrow⟩ := hrows d (pivot d) c R
            exact ⟨U, U, hU, hrow⟩⟩
    · refine ⟨fun _ _ => 0, by simp, by simp only [Finset.sum_const_zero, tsum_zero]; exact zero_le, ?_⟩
      intro d
      refine ⟨fun _ => 0, fun _ => 0, by simp, ?_⟩
      intro π h z x
      refine ⟨fun ok => ?_, by simp⟩
      exact (hc ((birth_selection_of_allocated t owner i (z i).2) ▸ ok i)).elim
  choose A hfinite hsum hrows using hchild
  obtain ⟨hall, htag⟩ := birthFixedAllocation_env_of_childLabelSlices X Y t word hw pivot owner c k F tags
    hκ hτ hb hc₁ hcΓ hM hg (by norm_num : 0 ≤ (17 / 16 : ℝ)) A hfinite hζ hreserve
    (fun d tag i => hrows tag i d)
  refine ⟨hall.of_le (fun _ _ => le_rfl) ?_, htag.of_le (fun _ _ => le_rfl) ?_⟩
  · exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hsum false i) cap
  · exact mul_le_mul_right (Finset.sum_le_sum fun p _ =>
      Finset.prod_le_prod fun i _ => hsum (i == p) i) cap

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

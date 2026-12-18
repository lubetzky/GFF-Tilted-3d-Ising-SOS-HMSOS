-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceEmptyColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovariancePositiveColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrdinaryBudget

/-! # The new-side child activity at an arbitrary allocated word -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- At a positive birth shell, construct a complete label array before
choosing the color. An empty allocation contributes the new-side ordinary
predecessor and the allowed prescribed local. A positive allocation uses
the new-side predecessor with the singleton local charged only at order one. -/
theorem covarianceChildLabelSlices_of_predecessor
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (κ τ b M C activity : ℝ) (hb : 1 ≤ b) (hM : 0 ≤ M)
    (hC : ∀ e v w, ‖Y.source (j + 1) e v w‖ ≤ C)
    (keep : List (Option ℕ) → Prop) (ord pred : ENNReal) (hord : ord < ⊤)
    (hζ : 1 + (Y.history (j + 1)).2 ≠ 0) (hζle : ‖1 + (Y.history (j + 1)).2‖ ≤ 2)
    (hsmall : max ‖(Y.history (j + 1)).1‖ ‖(Y.history (j + 1)).2‖ ≤ 1)
    (hact : keep [some (j + 1)] →
      max ‖(Y.history (j + 1)).1‖ ‖(Y.history (j + 1)).2‖ ≤ activity) :
    let t := j + 1
    let s := infraredScale D.shell t
    let H : Hist t := fun k => Y.history k.val
    let ζ := 1 + KernelChart.z H
    let l := (item5AllocationSlots owner i).length
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let P := Y.addressRemainder t
    let T := D.item5PositiveAddressTransport.remainder Y t
    let emptyCap := ord + if keep [some t] then
      ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * activity) else 0
    let positiveCap := pred + ‖ζ‖ₑ *
      (if l = 1 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0)
    (l = 0 → Item5OrdinaryRow.mass (fun p => (P p.slot).cutoffMass F w) κ b s s ≤ ord) →
    (∀ o, l = o + 1 → Env (item5RelativeOccurrenceRow P (T o) F w κ b s s) pred) →
    ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ α, B n α) ≤ (if l = 0 then emptyCap else positiveCap) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ k, Fin (d.family.words k).length),
        let a := d.family
        let Z k := Item5ChildAllocation (L := JetLeg) a pivot owner k
        let n := (a.words i).length
        let g := b ^ n / n.factorial * s ^ (-engineeringDimension n l)
        ∃ U V : Z i → ENNReal,
          (∑' z, V z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ *
            (∑ α, if jetKernelOneStepWordColorMask (d.color i) α then B (d.degree i) α else 0) ∧
          ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
            (z : ∀ k, Z k) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
            (mark : Fin h.1.val.toList.length ⊕
              (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
            let α k := (jetKernelOneStepRelativeOccurrence a pivot (fun k => (z k).1) k).1
            let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
            let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
            let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
              (Y.source t) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
              (fun k => (α k, 0))).1
            ((∀ k, c k ∈ Item5CenteredState.selection D t ((item5AllocationSlots owner k).map (z k).2)) →
              Env (fun u p => e * rootedRequestMass X Y t d pivot v F κ τ i keep u p) (U (z i))) ∧
              ENNReal.ofReal (L.elim 1 (fun _ => M * s)) * U (z i) ≤ V (z i) := by
  intro t s H ζ l w P T emptyCap positiveCap hOrd hPos
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  by_cases hl : l = 0
  · let k : Fin (r + 2) := if i = 0 then 1 else 0
    have hik : i ≠ k := by
      by_cases hi : i = 0
      · simp [k, hi]
      · rw [show k = 0 from ite_eq_right hi]
        exact hi
    have hi : item5AllocationSlots owner i = [] := List.length_eq_zero_iff.mp hl
    rw [ite_eq_left hl]
    by_cases hc : c i ∈ Item5CenteredState.selection D t []
    · have hG : Item5OrdinaryRow.mass
          (Y.inheritedOrdinaryRegularRows Y t F τ keep k i) κ b s s ≤ ord := by
        have hrow : Y.inheritedOrdinaryRegularRows Y t F τ keep k i =
            fun u => (P u.slot).cutoffMass F w := by
          unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
          rw [ite_eq_right hik]
          by_cases hlt : i < k <;> simp only [hlt, ite_true, ite_false, P, w]
        rw [hrow]
        exact hOrd hl
      have hTaylor (hD : D.loc = .taylor) :
          Item5OrdinaryRow.mass (fun v => Y.inheritedTaylorChild Y t F τ keep k i
            (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
        rw [Y.inheritedTaylorChild_mass Y t F κ b τ keep k i]
        refine ENNReal.add_lt_top.mpr ⟨hG.trans_lt hord, ?_⟩
        have hsame : (fun u : Fin (t + 1) => (if i < k then Y else Y).history u.val) = H := by
          simp only [ite_self, H]
        rw [hsame]
        split
        · exact (D.item5TaylorOldLocal_joined_le hD H κ b hζle).trans_lt ENNReal.ofReal_lt_top
        · exact ENNReal.zero_lt_top
      let B := emptyChildLabelMass Y Y j F κ τ b (M * s) keep k i (c i)
      have hB : (∑' n, ∑ α, B n α) ≤ emptyCap := by
        have hsum := emptyChildLabelMass_sum_components Y Y j F κ τ b (M * s) hb'
          keep k i (hG.trans_lt hord) hTaylor
        have hcap := inheritedEmptyChildBudget_le_of_history Y Y j F κ τ b M hb hM rfl keep k i
          activity hζle hsmall (fun h => hact h.2) ord hG
        refine (Finset.single_le_sum (f := fun c => ∑' n, ∑ l,
          emptyChildLabelMass Y Y j F κ τ b (M * s) keep k i c n l)
          (fun _ _ => zero_le) hc).trans ?_
        rw [hsum]
        have hkeep : (i ≠ k ∧ keep [some (j + 1)]) ↔ keep [some (j + 1)] :=
          and_iff_right hik
        change _ ≤ ord + (if keep [some (j + 1)] then
          ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * activity) else 0)
        simpa only [inheritedEmptyChildBudget, hkeep] using hcap
      refine ⟨B, hB, ?_⟩
      intro d pivot a Z n g
      obtain ⟨U, V, hU, hV⟩ := rootedRequestMass_emptyCovariance_env_and_colorSum_of_regularMass
        X Y j d pivot owner k i hik hi c hc F κ τ b (M * s) hb' (mul_nonneg hM hs.le) keep
        hζ (hG.trans_lt hord) hTaylor
      refine ⟨U, V, hV, ?_⟩
      intro π h z x mark α v e L
      have he : e = ENNReal.ofReal (sineBranchDegreeWeight b s n *
          s ^ jetWordOrder (α ∘ (a.words i).get)) := by
        unfold e g sineBranchDegreeWeight engineeringDimension
        rw [hl]
        ring_nf
      have hL : L = (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
          (Y.source t) [] (c i)) i (fun k => (α k, 0))).1 := by simp only [L, hi, List.map_nil]
      rw [he, hL]
      exact ⟨fun _ => (hU π h z x mark).1, (hU π h z x mark).2⟩
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d pivot a Z n g
      refine ⟨fun _ => 0, fun _ => 0, by simp, ?_⟩
      intro π h z x mark α v e L
      refine ⟨fun hsel => ?_, by simp⟩
      exact (hc (by simpa only [hi, List.map_nil] using hsel i)).elim
  · rw [ite_eq_right hl]
    obtain ⟨o, ho⟩ := Nat.exists_eq_succ_of_ne_zero hl
    by_cases hc : c i = .regular
    · obtain ⟨B, hB, hU⟩ := positiveCovarianceColorSlices_of_predecessor X Y t owner i ho F τ keep
        κ b C hb'.le hC pred hζ (hPos o ho)
      have he : (o = 0 ∧ keep []) ↔ (l = 1 ∧ keep []) := by rw [ho, Nat.succ.injEq]
      refine ⟨B, hB.trans_eq ?_, ?_⟩
      · change pred + ‖ζ‖ₑ * (if o = 0 ∧ keep [] then
            (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) =
          pred + ‖ζ‖ₑ * (if l = 1 ∧ keep [] then
            (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0)
        rw [if_congr he rfl rfl]
      · intro d pivot a Z n g
        obtain ⟨U, hmass, hpoint⟩ := hU d pivot c hc
        refine ⟨U, U, hmass, ?_⟩
        intro π h z x mark α v e L
        have hL : L = none := by
          simp only [L, hc, Item5CenteredState.component, item5CenteredChild]
        exact ⟨fun _ => hpoint π h z x mark, by rw [hL, Option.elim_none, ENNReal.ofReal_one, one_mul]⟩
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d pivot a Z n g
      refine ⟨fun _ => 0, fun _ => 0, by simp, ?_⟩
      intro π h z x mark α v e L
      refine ⟨fun hsel => ?_, by simp⟩
      have hword : ((item5AllocationSlots owner i).map (z i).2) ≠ [] := by
        intro hnil
        exact hl (by simpa only [List.length_map, List.length_nil] using congrArg List.length hnil)
      exact (hc (by simpa [Item5CenteredState.selection, hword] using hsel i)).elim

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEmptyColorSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveColorSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAllocationBudget

/-! # Inherited vacuum child slices from the previous shell -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- For every inherited vacuum child, choose a label array before the
complete vacuum color. The empty allocation uses the ordinary rows, the
marked positive allocation uses the increment rows, and the untouched
positive allocation uses the corresponding side and local coefficient. -/
theorem inheritedChild_labelSlices_of_predecessors {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (hH : Y.history (j + 1) = X.history (j + 1))
    (hΓ : Y.source (j + 1) = X.source (j + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (k i : Fin (r + 1)) (F : Item5Cutoff) (κ τ b R C : ℝ)
    (hb : 0 < b) (hR : 0 ≤ R)
    (hC : ∀ e v w, ‖X.source (j + 1) e v w‖ ≤ C)
    (keep : List (Option ℕ) → Prop) (pred : ENNReal) :
    let J := j + 1
    let s := infraredScale D.shell J
    let ζ := 1 + (X.history J).2
    let l := (item5AllocationSlots owner i).length
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ζ ≠ 0 →
    (l = 0 → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y J F τ keep k i) κ b s s < ⊤) →
    (l = 0 → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild Y J F τ keep k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ o, l = o + 1 → i = k →
      Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y J)
        (D.item5PositiveAddressTransport.marked X Y J o) F w κ b s s) pred) →
    (∀ o, l = o + 1 → i ≠ k →
      Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder J) (Y.addressRemainder J) (decide (i < k)))
        (siblingRelativeTransport X Y J (decide (i < k)) o) F w κ b s s) pred) →
    ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, A n l) ≤ inheritedChildLabelCap X Y j F κ τ b R C keep k i (c i) l pred ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family) (u : Pt),
        let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
        ∃ U V : Z i → ENNReal,
          (∑' z, V z) ≤ ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
            (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
          ∀ (z : ∀ t, Z t), c i ∈ Item5CenteredState.selection D J
              ((item5AllocationSlots owner i).map (z i).2) →
            (∀ (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
              let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
              let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
              childRequestWeight S b s * childMass X Y J d u v F κ τ i keep ≤ U (z i)) ∧
            ENNReal.ofReal ((parentOrientations X J d owner z c i).elim 1 (fun _ => R)) * U (z i) ≤ V (z i) := by
  intro J s ζ l w hζ hreg hTaylor hmarked hsibling
  let selected : Prop := c i ∈ Item5CenteredState.selection D J []
  have hzeta : 1 + KernelChart.z (fun a : Fin (J + 1) => X.history a.val) = ζ := rfl
  by_cases hl : l = 0
  · have hnil : item5AllocationSlots owner i = [] := List.length_eq_zero_iff.mp hl
    by_cases hc : selected
    · refine ⟨emptyChildLabelMass X Y j F κ τ b R keep k i (c i), ?_, ?_⟩
      · exact le_of_eq (by rw [inheritedChildLabelCap, ite_eq_left hl, ite_eq_left hc])
      · intro d h u Z
        obtain ⟨U, V, hp, hsum⟩ := inheritedEmptyChild_labelSlices_of_regularMass
          X Y j hH hΓ d owner k i hnil c hc F κ τ b R hb hR keep
          (by rwa [hzeta]) (hreg hl) (hTaylor hl)
        refine ⟨U, V, ?_, ?_⟩
        · dsimp only at hsum
          rw [d.length, hzeta] at hsum
          exact hsum
        · intro z _
          let x₀ : {x : Fin (r + 1) → Pt // x (owner 0) = 0} := ⟨0, rfl⟩
          exact ⟨fun x => (hp h u z x).1, (hp h u z x₀).2⟩
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d h u Z
      refine ⟨fun _ => 0, fun _ => 0, by simp, fun z hs => ?_⟩
      exact False.elim (hc (by simpa only [hnil, List.map_nil] using hs))
  · obtain ⟨o, ho⟩ := Nat.exists_eq_succ_of_ne_zero hl
    by_cases hc : c i = .regular
    · obtain ⟨A, hA, henv⟩ := inheritedPositiveChild_labelSlices_of_predecessor
        X Y J owner k i ho hH hΓ F κ τ b C hb.le hC keep
        (by rwa [hzeta]) (hmarked o ho) (hsibling o ho)
      refine ⟨A, ?_, ?_⟩
      · rw [inheritedChildLabelCap, ite_eq_right hl, ite_eq_left hc, ho]
        simpa only [show o + 1 = 1 ↔ o = 0 by omega, hzeta, mul_zero, ite_mul] using hA
      · intro d h u Z
        obtain ⟨U, hsum, hpoint⟩ := henv d
        refine ⟨U, U, ?_, ?_⟩
        · simpa only [hzeta] using hsum
        · intro z _
          have hL : parentOrientations X J d owner z c i = none := by
            unfold parentOrientations
            rw [hc]
            rfl
          refine ⟨fun x => hpoint h c hc u z x, ?_⟩
          simp only [hL, Option.elim_none, ENNReal.ofReal_one, one_mul, le_rfl]
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d h u Z
      refine ⟨fun _ => 0, fun _ => 0, by simp, fun z hs => ?_⟩
      have hword : ((item5AllocationSlots owner i).map (z i).2) ≠ [] := by
        intro hp
        apply hl
        simpa only [l, List.length_map, List.length_nil] using congrArg List.length hp
      exact False.elim (hc (by simpa [Item5CenteredState.selection, hword] using hs))

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

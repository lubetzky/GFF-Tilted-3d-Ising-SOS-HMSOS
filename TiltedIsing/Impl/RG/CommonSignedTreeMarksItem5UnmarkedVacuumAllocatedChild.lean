-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumColorSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumPositiveChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumEmptyChild

/-! # One label array for an arbitrary allocated child of the scalar -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Choose the normalized label array of an arbitrary original child
before the parent color. At an empty allocation the ordinary child
radius is paid against the corresponding sine component. At a
positive allocation the source-pinned array has no displaced leaf. -/
theorem unmarkedVacuumChild_labelSlices_of_predecessors {D : KernelChart} {r m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (F : Item5Cutoff) (b M C : ℝ) (hb : 0 < b) (hM : 0 ≤ M)
    (hC : ∀ e v w, ‖X.source (j + 1) e v w‖ ≤ C) (pred : ENNReal) :
    let J := j + 1
    let s := infraredScale D.shell J
    let ζ := 1 + (X.history J).2
    let l := (item5AllocationSlots owner i).length
    let k := owner 0
    let empty (n : ℕ) (a : Fin (n + 2) → JetLeg) :=
      Item5BranchPlacementLabel.emptyChildLabelMass X X j F 0 0 b (M * s) (fun _ => True) k i (c i) n a
    let localCap := (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C))
    let cap :=
      if l = 0 then
        if c i ∈ Item5CenteredState.selection D J [] then ∑' n, ∑ a, empty n a else 0
      else if c i = .regular then pred + ‖ζ‖ₑ * (if l = 1 then localCap else 0) else 0
    ζ ≠ 0 →
    (l = 0 → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows X J F 0 (fun _ => True) k i) 0 b s s < ⊤) →
    (l = 0 → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild X J F 0 (fun _ => True) k i (v.1 + 1) v.2.1 v.2.2.val) 0 b s s < ⊤) →
    (∀ o, l = o + 1 →
      Env (item5RelativeOccurrenceRow (X.addressRemainder J)
        (D.item5PositiveAddressTransport.remainder X J o) F (fun _ _ _ => 1) 0 b s s) pred) →
    ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ a, A n a) ≤ cap ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)) (_h : ChannelIx d.family) (u : Pt),
        let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
        ∃ U V : Z i → ENNReal,
          (∑' z, V z) ≤ ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
            (∑ a, if jetKernelOneStepWordColorMask (d.color i) a then A (d.degree i) a else 0) ∧
          ∀ (z : ∀ t, Z t), c i ∈ Item5CenteredState.selection D J
              ((item5AllocationSlots owner i).map (z i).2) →
            (∀ (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
              let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
              Item5VacuumRootedLabel.childRequestWeight S b s *
                X.unmarkedVacuumChildMass J d owner c z u x F i ≤ U (z i)) ∧
            ENNReal.ofReal ((Item5VacuumRootedLabel.parentOrientations X J d owner z c i).elim
              1 (fun _ => M * s)) * U (z i) ≤ V (z i) := by
  intro J s ζ l k empty localCap cap hζ hreg hTaylor hpred
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hzeta : 1 + KernelChart.z (fun a : Fin (J + 1) => X.history a.val) = ζ := rfl
  by_cases hl : l = 0
  · have hnil : item5AllocationSlots owner i = [] := List.length_eq_zero_iff.mp hl
    by_cases hc : c i ∈ Item5CenteredState.selection D J []
    · refine ⟨empty, by simp only [cap, hl, hc, ite_true, le_rfl], ?_⟩
      intro d h u Z
      obtain ⟨U, V, hpoint, hsum⟩ := Item5VacuumRootedLabel.inheritedEmptyChild_labelSlices_of_regularMass
        X X j rfl rfl d owner k i hnil c hc F 0 0 b (M * s) hb (mul_nonneg hM hs.le)
        (fun _ => True) (by rwa [hzeta]) (hreg hl) (hTaylor hl)
      refine ⟨U, V, ?_, ?_⟩
      · dsimp only at hsum
        rw [d.length, hzeta] at hsum
        exact hsum
      · intro z _
        let x₀ : {x : Fin (r + 1) → Pt // x (owner 0) = 0} := ⟨0, rfl⟩
        have hL := (hpoint h u z x₀).2
        refine ⟨fun x => ?_, hL⟩
        have he := X.unmarkedVacuumEmptyChild_eq_diagonalSibling J d owner h c i hnil u z x F
        exact (mul_le_mul_right he.le _).trans (hpoint h u z x).1
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d h u Z
      refine ⟨fun _ => 0, fun _ => 0, by simp, fun z hsel => ?_⟩
      exact (hc (by simpa only [hnil, List.map_nil] using hsel)).elim
  · obtain ⟨o, ho⟩ := Nat.exists_eq_succ_of_ne_zero hl
    by_cases hc : c i = .regular
    · obtain ⟨A, hA, hpoint⟩ := X.unmarkedVacuumPositiveChild_labelSlices_of_predecessor
        J owner i ho F b C hb.le hC (by rwa [hzeta]) (hpred o ho)
      refine ⟨A, ?_, ?_⟩
      · simpa only [cap, hl, hc, ite_false, ite_true, ho, Nat.succ_ne_zero, hzeta, localCap,
          show o + 1 = 1 ↔ o = 0 by omega] using hA
      · intro d h u Z
        obtain ⟨U, hsum, hbound⟩ := hpoint d
        refine ⟨U, U, ?_, ?_⟩
        · simpa only [hzeta] using hsum
        · intro z _
          have hL : Item5VacuumRootedLabel.parentOrientations X J d owner z c i = none := by
            unfold Item5VacuumRootedLabel.parentOrientations
            rw [hc]
            rfl
          refine ⟨fun x => ?_, by simp only [hL, Option.elim_none, ENNReal.ofReal_one, one_mul, le_rfl]⟩
          simpa only [unmarkedVacuumChildMass, hc, true_and] using hbound u z x
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d h u Z
      refine ⟨fun _ => 0, fun _ => 0, by simp, fun z hsel => ?_⟩
      have hword : ((item5AllocationSlots owner i).map (z i).2) ≠ [] := by
        intro he
        apply hl
        simpa only [l, List.length_map, List.length_nil] using congrArg List.length he
      exact (hc (by simpa [Item5CenteredState.selection, hword] using hsel)).elim

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

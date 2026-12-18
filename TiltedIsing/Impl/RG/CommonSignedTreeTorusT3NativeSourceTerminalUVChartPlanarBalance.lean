-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSlots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVEmittingBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingBalance
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPositiveExterior
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartDiscSum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical

private theorem sum_bareWord_colour (p : TorusFirstTreesPlanarInput) (c : Bool) :
    ∑ i : Fin ((p.edges.toList.flatMap fun (a : HexVertex × HexVertex) => [a.1, a.2]).length),
      (if ((p.edges.toList.flatMap fun (a : HexVertex × HexVertex) => [a.1, a.2]).get i).2 = c then 1 else 0 : ℕ)
      = p.edges.toList.length := by
  let l : List (HexVertex × HexVertex) := p.edges.toList
  have he : ∀ a ∈ l, a.1.2 = true ∧ a.2.2 = false := by
    intro a ha
    have h := p.edges_spec (Finset.mem_toList.mp ha)
    refine ⟨h.2.1, ?_⟩
    rcases h.1 with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩
    · exact hy
    · exact (Bool.false_ne_true (hy.symm.trans h.2.1)).elim
  have hList (w : List HexVertex) :
      (∑ i : Fin w.length, if (w.get i).2 = c then 1 else 0 : ℕ) =
        (w.map fun x => if x.2 = c then 1 else 0).sum := by
    induction w with
    | nil => simp
    | cons x xs ih =>
      show (∑ i : Fin (xs.length+1), if ((x :: xs).get i).2 = c then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, List.map_cons, List.sum_cons]
      congr 1
  change (∑ i : Fin ((l.flatMap fun (a : HexVertex × HexVertex) => [a.1, a.2]).length),
    if ((l.flatMap fun (a : HexVertex × HexVertex) => [a.1, a.2]).get i).2 = c then 1 else 0) = l.length
  rw [hList]
  clear_value l
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hb, hw⟩ := he a (by simp)
    have hTail := ih fun b hb => he b (List.mem_cons_of_mem _ hb)
    cases c <;> simp [hb, hw, hTail, Nat.add_comm]

private theorem barePlanarHistory_emitter_colour_balance
    {r : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput} (h : UVPlaneFastTupleHistory P) :
    (Finset.univ.filter fun i : Fin h.degree => (h.emitter i).2.2 = false).card =
    (Finset.univ.filter fun i : Fin h.degree => (h.emitter i).2.2 = true).card := by
  let words := vacuumBarePlanarWords P
  let col j := !(firstTreeInputSlotLabel words j).2
  have hNot (b c : Bool) : ((!b) = c) ↔ b = !c := by
    cases b <;> cases c <;> decide
  have hCount (c : Bool) : (Finset.univ.filter fun j => col j = c).card =
      ∑ v, (P v).edges.toList.length := by
    rw [Finset.card_filter]
    have hSum := (firstTreeInputSlotEnum words).sum_comp
      (fun i => if (!((words i.1).get i.2).2) = c then (1 : ℕ) else 0)
    change (∑ j, if col j = c then 1 else 0) = _ at hSum
    rw [hSum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [hNot]
    unfold words vacuumBarePlanarWords
    exact sum_bareWord_colour (P v) (!c)
  have hExt := uvExternalBlock_colour_card_eq col h.1.val h.1.property
    ((hCount true).trans (hCount false).symm)
  have hE (i : Fin h.degree) : col (firstTreeRoleExternalSlot
      (firstTreeChoiceRole col h.1.val) h.1.property i) = !(h.emitter i).2.2 := rfl
  have hFilter (c : Bool) :
      (Finset.univ.filter fun i : Fin h.degree =>
        col (firstTreeRoleExternalSlot (firstTreeChoiceRole col h.1.val) h.1.property i) = c) =
      (Finset.univ.filter fun i : Fin h.degree => (h.emitter i).2.2 = !c) := by
    apply Finset.filter_congr
    intro i _
    rw [hE]
    exact hNot _ c
  exact (congrArg Finset.card (hFilter true)).symm.trans
    (hExt.trans (congrArg Finset.card (hFilter false)))

/-- Every retained bare planar history has equal black and white charge in its
smooth chart. The slot restriction precedes exterior projection. -/
theorem physicalFieldBarePlanarSmoothChart_decode_unbalanced
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m l n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (src : Fin l → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (k : ℕ) (a : Fin (k+2) → JetLeg)
    (x : Fin (k+2) → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)
    (ha : ¬ InfraredBalancedLabels (fun i => (a i).1)) :
    sourcedJetChartDecode (torusFirstStepModePeriodLattice T) src 2 κ ρ s
      (physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs)
      k a x = 0 := by
  rw [physicalFieldBarePlanarSmoothChart_eq_slottedWord, sourcedJetChartOfDegree_decode]
  by_cases hnk : n = k
  · subst k
    let η := finCongr hn
    let label (i : Fin (n+2)) := physicalT3UVSlotLabels (if (h.emitter (η i)).2.2 then 0 else 1)
    let slot (v : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
      fun i => (label i (v i), JetMultiIndex.zero)
    have hMissing : ¬ ∃ v, slot v = a := by
      rintro ⟨v, rfl⟩
      apply ha
      let b (i : Fin h.degree) : JetLeg :=
        (physicalT3UVSlotLabels (if (h.emitter i).2.2 then 0 else 1) (v (η.symm i)),
          JetMultiIndex.zero)
      have hEven (i : Fin h.degree) : (b i).1.val % 2 = 0 ↔ (h.emitter i).2.2 = false := by
        cases hc : (h.emitter i).2.2 <;>
          simp [b, hc, physicalT3UVSlotLabels, jetWhiteLabel, jetBlackLabel]
      have hOdd (i : Fin h.degree) : (b i).1.val % 2 = 1 ↔ (h.emitter i).2.2 = true := by
        cases hc : (h.emitter i).2.2 <;>
          simp [b, hc, physicalT3UVSlotLabels, jetWhiteLabel, jetBlackLabel]
      have hb : InfraredBalancedLabels (fun i => (b i).1) := by
        unfold InfraredBalancedLabels
        simp only [hEven, hOdd]
        exact barePlanarHistory_emitter_colour_balance h
      rw [jetKernelOneStep_balanced_iff_charge] at hb ⊢
      have hSlot : slot v = b ∘ η := by
        funext i
        simp only [slot, label, b, Function.comp_apply, Equiv.symm_apply_apply]
      rw [hSlot]
      change (∑ i, (jetKernelOneStepColorCharge ∘ b) (η i)) = 0
      rwa [Equiv.sum_comp]
    simp only [sourcedJetRowsOfDegree, dite_true]
    apply mul_eq_zero.mpr
    right
    exact Function.extend_apply' (f := slot) _ (fun _ => 0) a hMissing
  · simp only [sourcedJetRowsOfDegree, dite_eq_right hnk, Pi.zero_apply]

/-- The convergent zero-image restart preserves the charge of the bare planar histories. -/
theorem physicalFieldBarePlanarSmoothChart_zeroImageSeed_decode_unbalanced
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {m : ℕ}
    (src : Fin m → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {R B : ℝ} (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ R) :
    let Γ := torusFirstStepModePeriodLattice T
    let I (l : ℕ) (e : Fin (l+1) → E) :=
      Σ (k : ℕ) (owner : Fin (l+1) → Fin (k+1)) (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let row (i : PhysicalT3RootedSourceIndex E I) :=
      physicalFieldBarePlanarSmoothChart D β ξ w G S O (Subtype.val ∘ i.2.1)
        i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val (Nat.sub_add_cancel i.2.2.2.2.2.property) src κ ρ s hρ hs
    let keep : Set (PhysicalT3RootedSourceIndex E I) := {i | i.2.2.2.2.1.val.2 = 0}
    let carry := sourcedJetHalfCarry Γ src 2 κ ρ s hκ hρ hs
    let seed := sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs)
      (carry (∑' i : keep, physicalT3RootedSourceTerm row X i.val))
    PhysicalT3RootedSourceBudget R B row →
    ∀ n (a : Fin (n+2) → JetLeg) x, ¬ InfraredBalancedLabels (fun i => (a i).1) → sourcedJetChartDecode Γ src 2 κ ρ (s/2) seed n a x = 0 := by

  intro Γ I row keep carry seed hBudget n a x ha
  let term (i : keep) := physicalT3RootedSourceTerm row X i.val
  have hSum : Summable term :=
    ((physicalT3_rootedSourceTerm_summable_norm_of_budget row hBudget hX).subtype keep).of_norm
  change sourcedJetChartDecode Γ src 2 κ ρ (s/2)
    (sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs) (carry (∑' i, term i))) n a x = 0
  rw [carry.map_tsum hSum]
  refine (sourcedJetChartAlternating_decode_tsum Γ src 2 κ ρ (s/2) hρ (half_pos hs)
    (fun i : keep => carry (term i)) (carry.hasSum hSum.hasSum).summable a x).trans ?_
  refine (tsum_congr (g := fun _ : keep => (0 : ℂ)) ?_).trans tsum_zero
  intro i
  dsimp only
  apply sourcedJetChartAlternating_decode_unbalanced Γ src 2 κ ρ (s/2) hρ (half_pos hs)
    _ ?_ a x ha
  intro b z hb
  dsimp only [carry]
  rw [sourcedJetHalfCarry_decode]
  change sourcedJetChartDecode Γ src 2 κ ρ s
    ((∏ v, X (i.val.2.1 v)) • row i.val) n b z = 0
  simp only [sourcedJetChartDecode, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  change (∏ v, X (i.val.2.1 v)) * sourcedJetChartDecode Γ src 2 κ ρ s (row i.val) n b z = 0
  rw [physicalFieldBarePlanarSmoothChart_decode_unbalanced D β ξ w G S O
    (Subtype.val ∘ i.val.2.1) i.val.2.2.2.1 i.val.2.2.2.2.1 i.val.2.2.2.2.2.val
    (Nat.sub_add_cancel i.val.2.2.2.2.2.property) src κ ρ s hρ hs n b z hb, mul_zero]

end TiltedIsing.Impl.RG.Packet3

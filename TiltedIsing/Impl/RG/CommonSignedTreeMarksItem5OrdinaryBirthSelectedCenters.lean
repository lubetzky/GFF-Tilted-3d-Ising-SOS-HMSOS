-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChannelSum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySlopeSlice
import Mathlib.Tactic

/-! # Summing the complete Wick factor of an ordinary selected child -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (emptyBirthRelativeMass)

/-- At one ordered relative label, varying the child centers integrates
the complete signed Wick factor on the old pairing. The new history
contributes only to the child amplitudes of a selected-child mark. -/
theorem item5_ordinaryBirthSelected_factor_tsum_le_of_shell
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n j : ℕ}
    {κ τ c₁ cΓ M : ℝ} (hκ : 0 ≤ κ + τ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j [])
    (k root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot) :
    let s := infraredScale D.shell j
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let R := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : R) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm
      (y, x)).val
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let L i := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
      (X.source j) [] (c i)) i (fun u => (α u, 0))).1
    let f := jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.castAdd q) +
      jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
    (∑' x : R,
      let addr := Item5CenteredAddress.ordinaryInheritedAt h c k (z x)
      let l := Prod.fst ∘ z x ∘ Fin.natAdd (q + q)
      let v := Prod.snd ∘ z x ∘ Fin.natAdd (q + q)
      ‖addr.wickFactor (D := D) H K (X.source j) (Y.source j) mask
        (X.paired j).value (Y.paired j).value l v‖ₑ *
        ∏ i, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
          (wickLineSites h.2.val (Prod.snd ∘ z x) i).1
          (wickLineSites h.2.val (Prod.snd ∘ z x) i).2))) ≤
      ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
        ENNReal.ofReal (((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
          ((∏ i, (L i).elim 1 (fun _ => M * s)) * s ^ f)) := by
  intro s H K R z α L f
  let g := X.paired j
  let B (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let W (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let weight (x : R) i := Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ z x) i).1
    (wickLineSites h.2.val (Prod.snd ∘ z x) i).2)
  let M₀ (x : R) : Matrix (Fin q) (Fin q) ℂ :=
    fun i u => sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W u))
      (α (B i), (z x (B i)).2) (α (W u), (z x (W u)).2)
  let row (x : R) := ‖renormalizedVertexBBFChannel a (M₀ x) h.1.val h.2.val‖ * ∏ i, weight x i
  have haxes : D.loc = .sine ∧ 0 < j ∨
      (∀ i, (wickSineAxis L ∘ B) i = none) ∧ (∀ i, (wickSineAxis L ∘ W) i = none) := by
    by_cases hd : D.loc = .sine ∧ 0 < j
    · exact Or.inl hd
    · have hn : ¬ (D.loc = .sine ∧ j ≠ 0 ∧ True) :=
        fun he => hd ⟨he.1, Nat.pos_of_ne_zero he.2.1⟩
      have hr (i : Fin (r + 1)) : c i = .regular := by
        simpa only [Item5CenteredState.selection, ite_eq_right hn, Finset.mem_singleton] using hc i
      have hL (i : Fin (r + 1)) : L i = none := by
        unfold L
        rw [hr i]
        rfl
      refine Or.inr ⟨fun i => ?_, fun i => ?_⟩
      all_goals simp only [Function.comp_apply, wickSineAxis, hL, Option.bind_none]
  have hsum := item5_rootedCenteredChannel_sum_le_of_shell j g hκ hΓ hM hg a h root pivot y
    (wickSineAxis L ∘ B) (wickSineAxis L ∘ W) (α ∘ B) (α ∘ W) haxes
  change Summable row ∧ (∑' x, row x) ≤ _ at hsum
  let N := ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a
  have point (x : R) :
      let addr := Item5CenteredAddress.ordinaryInheritedAt h c k (z x)
      let l := Prod.fst ∘ z x ∘ Fin.natAdd (q + q)
      let v := Prod.snd ∘ z x ∘ Fin.natAdd (q + q)
      ‖addr.wickFactor (D := D) H K (X.source j) (Y.source j) mask g.value
        (Y.paired j).value l v‖ₑ * (∏ i, ENNReal.ofReal (weight x i)) =
        ‖N‖ₑ * ENNReal.ofReal (row x) := by
    intro addr l v
    have ho : jetKernelOneStepOccurrences addr.2.2.1 l v = z x := by
      funext u
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) u
      · simp only [jetKernelOneStepOccurrences, addr, Item5CenteredAddress.ordinaryInheritedAt,
          Fin.append_left, Function.comp_apply]
      · simp only [jetKernelOneStepOccurrences, l, v, Fin.append_right, Function.comp_apply]
    have hα : Prod.fst ∘ z x = α := by
      funext i
      have he := jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x i
      have hlegs := congrArg (fun u : JetLeg × Pt => u.1) he
      exact hlegs
    have he := addr.wickFactor_ordinary_inherited_eq_channel (D := D) H K (X.source j) (Y.source j)
      mask g.value (Y.paired j).value l v k rfl
    dsimp only at he
    rw [ho] at he
    have hL (i : Fin (r + 1)) :
        (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
          (X.source j) [] (c i)) i (z x)).1 = L i :=
      item5_centeredChild_orientation_of_labels_eq a mask _ i _ _ hα
    change _ = N * renormalizedVertexBBFChannel a (item5CenteredCovariance g.value
      (fun i => (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
        (X.source j) [] (c i)) i (z x)).1) (z x)) h.1.val h.2.val at he
    rw [he, funext hL, enorm_mul, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    have hM₀ : item5CenteredCovariance g.value L (z x) = M₀ x := by
      funext i u
      have hl (t : Fin (q + q + n)) : (z x t).1 = α t := congrFun hα t
      change sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W u))
        (z x (B i)) (z x (W u)) =
        sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W u))
          (α (B i), (z x (B i)).2) (α (W u), (z x (W u)).2)
      rw [← hl (B i), ← hl (W u)]
    rw [hM₀, mul_assoc]
    unfold row
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  refine (le_of_eq (tsum_congr point)).trans ?_
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := row)
    (fun _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _))) hsum.1]
  apply ENNReal.ofReal_le_ofReal
  have hcost := item5CenteredLegCost_product L (M * s) s (α ∘ B) (α ∘ W)
  dsimp only [Function.comp_apply] at hcost
  exact hsum.2.trans_eq (congrArg (((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) * ·) hcost)

end TiltedIsing.Impl.RG.Packet3

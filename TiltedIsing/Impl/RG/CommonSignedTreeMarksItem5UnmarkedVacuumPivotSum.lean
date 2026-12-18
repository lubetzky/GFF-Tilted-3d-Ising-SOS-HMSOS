-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedNormalized

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum

/-! # Integration of free pivots at a one-sided vacuum label -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Integrate every free pivot of the original one-sided vacuum
cutoff at once. Each child majorant depends only on its relative
request and the parent carries the complete signed sine factor. -/
theorem tsum_vacuumLabelRows_cutoffMass_le_of_rootedChildren {D : KernelChart} {r m : ℕ}
    (B : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (u : Pt) (F : Item5Cutoff) {c₁ cΓ M : ℝ} (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (B.paired j) 0 c₁ cΓ M)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j
      ((item5AllocationSlots owner i).map (z i).2))
    (A : Fin (r + 1) → ENNReal) :
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let v (x : P) : Item5UnmarkedVacuumRootedLabel d m := ⟨owner, ⟨h, c⟩, z, x⟩
    let a (x : P) := (item5UnmarkedVacuumRootedLabelEquiv d u).symm (v x)
    let H : Hist j := fun t => B.history t.val
    let p (x : P) := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
    let S (x : P) i := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let s := infraredScale D.shell j
    let q := vacuumPairs d
    let L := Item5VacuumRootedLabel.parentOrientations B j d owner z c
    let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
    let black (i : Fin q) := Fin.castAdd _ (Fin.castAdd q i)
    let white (i : Fin q) := Fin.castAdd _ (Fin.natAdd q i)
    (∀ x i, ‖(Item5CenteredState.localState D).childPart H (B.source j)
        (S x i).word (c i) d.family d.mask i (p x).1 (.inr ())‖ₑ +
      (if c i = .regular ∧ d.mask i (S x i).legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ ((S x i).degree / 2)‖ₑ *
          (B.addressRemainder j (S x i)).cutoffMass F (fun _ _ _ => 1) else 0) ≤ A i) →
    (∑' x : P, (B.vacuumLabelRows j (item5VacuumPinnedWord (a x).1) ⟨r, d⟩ (a x).2).cutoffMass
      F (fun _ _ _ => 1)) ≤
      (‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
          ((∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (black i)) (α (black i))) *
            ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (white i)) (α (white i))))) *
      ∏ i, A i := by
  intro P v a H p S s q L α black white hA
  let marked (x : P) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl 0⟩, z, x⟩
  have hShell : D.item5ShellControl j (B.paired j) (0 * Real.sqrt (Real.sqrt 2)) c₁ cΓ M := by
    rw [zero_mul]
    exact hg
  have hParent := Item5VacuumRootedLabel.parentMass_inherited_tsum_le_of_shell B B j d
    owner h z c 0 le_rfl hΓ hM hShell u
    (Item5VacuumRootedLabel.parentOrientations_none_of_selected B j d owner z c hc)
  calc
    _ ≤ ∑' x : P, Item5VacuumRootedLabel.parentMass B B j d u (marked x) 0 * ∏ i, A i := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      rw [B.vacuumLabelRows_cutoffMass_rooted_eq j d u (v x) F]
      exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hA x i) _
    _ = _ * ∏ i, A i := ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul' hParent le_rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

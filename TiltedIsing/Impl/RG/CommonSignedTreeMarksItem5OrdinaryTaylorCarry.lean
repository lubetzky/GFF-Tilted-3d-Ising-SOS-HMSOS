-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedStep

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelOrdinaryInput
import Mathlib.Tactic

/-! # The prescribed onsite Taylor carry in the original ordinary trim -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem ordinaryBasis_isOnsite (p : Fin 2 → ℝ × ℝ)
    (i : Item5OrdinaryRow) (hi : ∀ a b, i.2.2.val a = i.2.2.val b) :
    (i.basis p).IsOnsite := by
  classical
  intro n l x hx
  change jetAntisymmetrize (jetRestoreRelative p
    (fun k a y => if (⟨k, (a, y)⟩ : Item5OrdinaryRow) = i then 1 else 0)) n l x = 0
  have hv (π : Equiv.Perm (Fin n)) :
      jetRestoreRelative p (fun k a y =>
        if (⟨k, (a, y)⟩ : Item5OrdinaryRow) = i then 1 else 0) n (l ∘ π) (x ∘ π) = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      have hn : (⟨n, (l ∘ π, ⟨fun i => (x ∘ π) i - (x ∘ π) 0, sub_self _⟩)⟩ : Item5OrdinaryRow) ≠ i := by
        rintro rfl
        apply hx
        intro a b
        have he := hi (π.symm a) (π.symm b)
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, sub_left_inj] using he
      rw [jetRestoreRelative]
      split
      · exact zero_mul _
      · rfl
  simp [jetAntisymmetrize, hv]

private theorem taylor_onsiteColumn_eq_zero (D : KernelChart) (hD : D.loc = .taylor)
    (j : ℕ) (i : Item5OrdinaryRow) (hi : ∀ a b, i.2.2.val a = i.2.2.val b) :
    i.correction D j = JetKernel.zero D.p := by
  letI sampler : JetSamplingKernel := D.sampler
  let K := i.basis D.p
  have hK := ordinaryBasis_isOnsite D.p i hi
  have ht : K.trim D.shell (j + 1) = K.retainIrrelevant := by
    rw [JetKernel.trim, JetKernel.ofRelative_eq_zero D.p _ (hK.trimRelativeCoefficients_eq_zero D.shell (j + 1))]
    apply JetKernel.ext_value
    funext n a x
    exact add_zero _
  unfold Item5OrdinaryRow.correction KernelChart.rem
  rw [hD]
  change (K.trim D.shell (j + 1)).add (K.retainIrrelevant.smul (-1)) = _
  rw [ht]
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.add, JetKernel.smul, JetKernel.zero]

private theorem taylor_ordinaryLocal_support {D : KernelChart} (hD : D.loc = .taylor)
    (X : Item5PrimitivePrefix D) (j : ℕ) (keep : List (Option ℕ) → Prop)
    (i : Item5OrdinaryRow) (hi : X.ordinaryLocalCarryMass j keep i ≠ 0) :
    (∀ a b, i.2.2.val a = i.2.2.val b) ∧ ¬ jetIrrelevantWord i.2.1 := by
  classical
  let H : Hist j := fun k => X.history k.val
  have hj : j ≠ 0 := by
    intro h
    apply hi
    simp [Item5PrimitivePrefix.ordinaryLocalCarryMass, h]
  let c := (H (Fin.last j)).1
  let s := infraredScale D.shell j
  let ζ := 1 + KernelChart.z H
  let L := JetKernel.localize D.p s ⟨c.1, c.2.1, 0⟩
  let Q := jetLocalQuartic D.p c.2.2
  have hp : (Item5CenteredState.localState D).prepared H (X.source j) [] =
      ((L.normalize ζ).add Q).value := by
    funext n a x
    simp only [Item5CenteredState.prepared, Item5CenteredState.ordinaryInput,
      Item5CenteredState.localState, KernelChart.sourceInput, KernelChart.input,
      KernelChart.oldLocal, KernelChart.embed, hD, hj, ite_false, JetKernel.add,
      JetKernel.smul, JetKernel.normalize, JetKernel.zero, add_zero, neg_one_mul,
      add_neg_cancel_right, L, Q, c, s, ζ]
  have hn : i.read ((L.normalize ζ).add Q) ≠ 0 := by
    intro h
    apply hi
    unfold Item5PrimitivePrefix.ordinaryLocalCarryMass
    split
    · rfl
    · change ‖(Item5CenteredState.localState D).prepared H (X.source j) []
        (i.1 + 1) i.2.1 i.2.2.val‖ₑ = 0
      rw [hp]
      exact (congrArg (fun z : ℂ => ‖z‖ₑ) h).trans enorm_zero
  constructor
  · by_contra h
    apply hn
    have hL := JetKernel.localize_isOnsite D.p s ⟨c.1, c.2.1, 0⟩
    have hQ := jetLocalQuartic_isOnsite D.p c.2.2
    simp only [Item5OrdinaryRow.read, JetKernel.add, JetKernel.normalize,
      hL _ _ _ h, hQ _ _ _ h, mul_zero, add_zero, L, Q]
  · intro h
    apply hn
    have hL := retain_normalize_of_retain_zero L ζ
      (JetKernel.localize_retainIrrelevant_eq_zero ..)
    have hQ : Q.retainIrrelevant = JetKernel.zero D.p := by
      unfold Q jetLocalQuartic
      apply JetKernel.retainIrrelevant_onsite_eq_zero
      intro hh
      have hh' := hh.2.2 rfl
      simp [jetWordOrder, jetQuarticWord, JetMultiIndex.order, JetMultiIndex.zero] at hh'
    have hK : ((L.normalize ζ).add Q).retainIrrelevant = JetKernel.zero D.p := by
      rw [JetKernel.retainIrrelevant_add, hL, hQ]
      apply JetKernel.ext_value
      funext n a x
      exact add_zero _
    have he := congrArg (fun K : JetKernel D.p => i.read K) hK
    simpa only [Item5OrdinaryRow.read, JetKernel.retainIrrelevant, h, ite_true, JetKernel.zero] using he

/-- Every selected Taylor column of the prescribed local identity is zero
already on its original address. The direct irrelevant column is also zero. -/
theorem Item5PrimitivePrefix.ordinaryLocalCarry_probeMass_taylor_eq_zero
    {D : KernelChart} (X : Item5PrimitivePrefix D) (hD : D.loc = .taylor)
    (j : ℕ) (F : Item5Cutoff) (keep : List (Option ℕ) → Prop) (r : Item5OrdinaryRow) :
    Item5OrdinaryTrimAddress.probeMass D F.1 j (X.ordinaryLocalCarryMass j keep) r = 0 := by
  classical
  rw [Item5OrdinaryTrimAddress.probeMass_eq]
  have hd : (if jetIrrelevantWord r.2.1 then X.ordinaryLocalCarryMass j keep r else 0) = 0 := by
    split
    · by_contra h
      exact (taylor_ordinaryLocal_support hD X j keep r h).2 ‹_›
    · rfl
  rw [hd, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : X.ordinaryLocalCarryMass j keep i = 0
  · rw [hi, mul_zero]
  · rw [taylor_onsiteColumn_eq_zero D hD j i (taylor_ordinaryLocal_support hD X j keep i hi).1]
    simp [Item5OrdinaryRow.read, JetKernel.zero]

end TiltedIsing.Impl.RG.Packet3

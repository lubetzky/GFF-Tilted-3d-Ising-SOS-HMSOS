-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellChildShift

/-! # Recovering the bulk anchor shifts on a mixed lift -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Once an absolute lift of the complete word is fixed, the bulk anchor
conditions determine one period per bulk child. The sourced children keep
their independent shifts, with the sourced root fixed. -/
@[expose] noncomputable def sourcedMixedShiftEquiv (Γ : AddSubgroup (ℤ × ℤ)) {r : ℕ}
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (hroot : m root ≠ 0)
    (b : Fin (r + 1) → Γ) :
    ((i : Fin (r + 1)) → SourcedShiftSlot Γ root m i) ≃
      {η : Fin (r + 1) → Γ // η root = 0 ∧ ∀ i, m i = 0 → η i = b i} where
  toFun ξ := ⟨fun i => if m i = 0 then b i else (ξ i).val, by
    refine ⟨?_, ?_⟩
    · simpa only [if_neg hroot] using (ξ root).property (Or.inl rfl)
    · intro i hi
      simp [hi]⟩
  invFun η i := ⟨if m i = 0 then 0 else η.val i, by
    rintro (rfl | hi)
    · rw [if_neg hroot, η.property.1]
    · rw [if_pos hi]⟩
  left_inv ξ := by
    funext i
    apply Subtype.ext
    by_cases hi : m i = 0
    · simp only [hi, if_true]
      exact ((ξ i).property (Or.inr hi)).symm
    · simp only [hi, if_false]
  right_inv η := by
    apply Subtype.ext
    funext i
    by_cases hi : m i = 0
    · simpa only [hi, if_true] using (η.property.2 i hi).symm
    · simp only [hi, if_false]

/-- Replacing forced bulk shifts by zero leaves the complete input
product intact in the periodic gauge. Bulk translation invariance is
used only for the children with no sources. -/
theorem sourcedMixedShift_inputProduct (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (hroot : m root ≠ 0)
    (hbulk : ∀ i, m i = 0 → ∀ β (x : Fin (a.words i).length → ℤ × ℤ) t,
      K i β (fun j => x j + t) = K i β x)
    (b : Fin (r + 1) → Γ) (ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i)
    (v : Fin N → L × (ℤ × ℤ)) :
    jetKernelOneStepInputProduct a K
        (sourcedChildShift Γ a (-((sourcedMixedShiftEquiv Γ root m hroot b ξ).val)) v) =
      jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v) := by
  unfold jetKernelOneStepInputProduct
  apply Finset.prod_congr rfl
  intro i _
  have howner (j : Fin (a.words i).length) : a.owner ((a.words i).get j) = i := by
    have hp : (⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩ :
        Σ k, Fin (a.words k).length) = ⟨i, j⟩ :=
      a.word_slots_bijective.1 (a.get_wordSlot ((a.words i).get j))
    exact congrArg Sigma.fst hp
  simp only [sourcedChildShift, Pi.neg_apply, howner]
  by_cases hi : m i = 0
  · have hξ : (ξ i).val = 0 := (ξ i).property (Or.inr hi)
    rw [hξ, neg_zero, AddSubgroup.coe_zero]
    simp only [add_zero]
    exact hbulk i hi _ _ _
  · simp only [sourcedMixedShiftEquiv, Equiv.coe_fn_mk, if_neg hi]

/-- After translating the whole tree lift, a pin on the input bulk child
forces its shift at the pivot. The sum over all shifts then reduces to the
sum over the sourced shifts used in the child-shift score. -/
theorem sourcedMixedShift_anchoredInput_tsum (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*}
    {r N : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (hroot : m root ≠ 0)
    (hbulk : ∀ i, m i = 0 → ∀ β (x : Fin (a.words i).length → ℤ × ℤ) t,
      K i β (fun j => x j + t) = K i β x)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (base : Fin (r + 1) → ℤ × ℤ) (b : Fin (r + 1) → Γ)
    (v : Fin N → L × (ℤ × ℤ))
    (hbase : ∀ i, m i = 0 →
      (v ((a.words i).get (pivot i))).2 = base i + (b i).val) :
    let K₀ i β x := if m i = 0 ∧ x (pivot i) ≠ base i then 0 else K i β x
    (∑' η : {η : Fin (r + 1) → Γ // η root = 0},
      jetKernelOneStepInputProduct a K₀ (sourcedChildShift Γ a (-η.val) v)) =
      ∑' ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i,
        jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v) := by
  intro K₀
  let H := {η : Fin (r + 1) → Γ // η root = 0}
  let S : Set H := {η | ∀ i, m i = 0 → η.val i = b i}
  let F (η : H) := jetKernelOneStepInputProduct a K₀ (sourcedChildShift Γ a (-η.val) v)
  have hp (η : H) (i : Fin (r + 1)) (hi : m i = 0) :
      (sourcedChildShift Γ a (-η.val) v ((a.words i).get (pivot i))).2 = base i ↔
        η.val i = b i := by
    have hslot : (⟨a.owner ((a.words i).get (pivot i)),
        a.wordSlot ((a.words i).get (pivot i))⟩ : Σ k, Fin (a.words k).length) = ⟨i, pivot i⟩ :=
      a.word_slots_bijective.1 (a.get_wordSlot ((a.words i).get (pivot i)))
    have ho : a.owner ((a.words i).get (pivot i)) = i := congrArg Sigma.fst hslot
    simp only [sourcedChildShift, Pi.neg_apply, AddSubgroup.coe_neg, ho, hbase i hi,
      add_assoc]
    constructor
    · intro h
      have hz : (b i).val + -(η.val i).val = 0 :=
        add_left_cancel (h.trans (add_zero _).symm)
      exact Subtype.ext (add_neg_eq_zero.mp hz).symm
    · intro h
      rw [h, add_neg_cancel, add_zero]
  have hsupport : Function.support F ⊆ S := by
    intro η hη
    intro i hi
    by_contra hne
    apply hη
    unfold F jetKernelOneStepInputProduct
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    dsimp only [K₀]
    rw [if_pos ⟨hi, fun h => hne ((hp η i hi).mp h)⟩]
  let e : ((i : Fin (r + 1)) → SourcedShiftSlot Γ root m i) ≃ S :=
    (sourcedMixedShiftEquiv Γ root m hroot b).trans
      { toFun := fun η => ⟨⟨η.val, η.property.1⟩, η.property.2⟩
        invFun := fun η => ⟨η.val.val, η.val.property, η.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  change (∑' η, F η) = _
  rw [← tsum_subtype_eq_of_support_subset hsupport, ← e.tsum_eq]
  apply tsum_congr
  intro ξ
  let η := (e ξ).val
  have hη : η ∈ S := (e ξ).property
  change F η = _
  have heq : F η =
      jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-η.val) v) := by
    unfold F jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [K₀]
    rw [if_neg (fun h => h.2 ((hp η i h.1).mpr (hη i h.1)))]
  rw [heq]
  exact sourcedMixedShift_inputProduct Γ a K root m hroot hbulk b ξ v

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchUnits
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedLocalBudget

import Mathlib.Tactic

/-! # Old-unit label activities of the ordinary local siblings -/

@[expose] public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5InputComponent

/-- The local label slices entering the ordinary inherited arity
count. The displacement radius is charged to the original slope
leaf. The regular component is counted from the recursive remainder. -/
noncomputable def oldUnitLabelSlice (D : KernelChart) {j : ℕ}
    (H : Hist (j + 1)) (κ R : ℝ) (kind : Item5InputComponent)
    {n : ℕ} (l : Fin n → JetLeg) : ℝ :=
  let s := infraredScale D.shell (j + 1)
  let c := (H (Fin.last (j + 1))).1
  let z := KernelChart.z H
  match kind with
  | .regular => 0
  | .mass w => wickChildLabelBudget
      (jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.1 w)) κ s l
  | .oldSlope w a => R * wickSineSlopeLabelSlice w (c.2.1 w a + z * D.unitJet w a) l
  | .kinetic w a => R * wickSineSlopeLabelSlice w (-(z * D.unitJet w a)) l
  | .quartic => wickChildLabelBudget (jetLocalQuartic D.p ((1 + z) ^ 2 * c.2.2)) κ s l

/-- The dimensionless activities of the local siblings in the
complete-label count are bounded by the existing old-unit budget.
This pays the radius of each moved slope from the primitive bound
(R \le M s), with separate old-local and kinetic entries. -/
theorem oldUnitLabelSlice_activity_le_of_radius (D : KernelChart) {j : ℕ}
    (H : Hist (j + 1)) (κ b R M : ℝ) (hb : 0 < b) (hr : 0 ≤ R) (hm : 1 ≤ M) :
    let s := infraredScale D.shell (j + 1)
    let c := (H (Fin.last (j + 1))).1
    let z := KernelChart.z H
    R ≤ M * s →
      (∑ k ∈ Item5InputComponent.all,
        wickSineLabelActivity b s (fun _ l => oldUnitLabelSlice D H κ R k l)) ≤
        ENNReal.ofReal (M * D.oldUnitWeightedLocalCost b c z) := by
  intro s c z hR
  let roots : KernelRoots D.p := ⟨Empty, Empty.elim, Empty.elim⟩
  have h := D.sineInputActivity_sum_le_of_joined H roots κ b R M hb hr hm hR
    (fun i => Empty.elim i)
  let A (k : Item5InputComponent) :=
    wickSineLabelActivity b s (fun _ l => oldUnitLabelSlice D H κ R k l)
  let Q := ({.regular, .quartic} : Finset Item5InputComponent)
  let B := (Finset.univ : Finset (Fin 2)).image Item5InputComponent.mass
  let C := (Finset.univ : Finset (Fin 2 × Fin 2)).image (fun wa =>
    Item5InputComponent.oldSlope wa.1 wa.2)
  let K := (Finset.univ : Finset (Fin 2 × Fin 2)).image (fun wa =>
    Item5InputComponent.kinetic wa.1 wa.2)
  have hB : Disjoint Q B := by
    refine Finset.disjoint_left.mpr ?_
    intro k hq hb
    rcases Finset.mem_image.mp hb with ⟨w, _, rfl⟩
    simp [Q] at hq
  have hC : Disjoint (Q ∪ B) C := by
    refine Finset.disjoint_left.mpr ?_
    intro k hq hc
    rcases Finset.mem_image.mp hc with ⟨wa, _, rfl⟩
    simp [Q, B, Finset.mem_image] at hq
  have hK : Disjoint (Q ∪ B ∪ C) K := by
    refine Finset.disjoint_left.mpr ?_
    intro k hq hk
    rcases Finset.mem_image.mp hk with ⟨wa, _, rfl⟩
    simp [Q, B, C, Finset.mem_image] at hq
  have hzero : A .regular = 0 := by simp [A, oldUnitLabelSlice, wickSineLabelActivity]
  change (∑ k ∈ Q ∪ B ∪ C ∪ K, A k) ≤ _
  rw [Finset.sum_union hK, Finset.sum_union hC, Finset.sum_union hB]
  have hQ : (∑ k ∈ Q, A k) = A .quartic := by
    simp [Q, Finset.sum_insert, hzero]
  have hMass : (∑ k ∈ B, A k) = ∑ w, A (.mass w) := by
    unfold B
    exact Finset.sum_image (fun w _ w' _ he => Item5InputComponent.mass.inj he)
  have hOld : (∑ k ∈ C, A k) = ∑ wa : Fin 2 × Fin 2, A (.oldSlope wa.1 wa.2) := by
    unfold C
    exact Finset.sum_image (fun w _ w' _ he => Prod.ext
      (Item5InputComponent.oldSlope.inj he).1 (Item5InputComponent.oldSlope.inj he).2)
  have hKin : (∑ k ∈ K, A k) = ∑ wa : Fin 2 × Fin 2, A (.kinetic wa.1 wa.2) := by
    unfold K
    exact Finset.sum_image (fun w _ w' _ he => Prod.ext
      (Item5InputComponent.kinetic.inj he).1 (Item5InputComponent.kinetic.inj he).2)
  rw [hQ, hMass, hOld, hKin]
  let S (i : Unit ⊕ Unit ⊕ Unit ⊕ roots.Ix) :=
    ∑ a : sineAddressComponents i, D.sineInputActivity H roots i a κ b s R
  have hq : S (.inl ()) = A .quartic := by
    change (∑ a : Unit, D.sineInputActivity H roots (.inl ()) a κ b s R) = _
    rw [Fintype.sum_unique]
    simp only [KernelChart.sineInputActivity, KernelChart.sineComponentLabelBudget, A,
      oldUnitLabelSlice, KernelChart.sineInputComponent, KernelChart.sineInputSlopeComponent,
      Option.isSome_none, Bool.false_eq_true, ite_false, one_mul, s]
  have hk : S (.inr (.inl ())) = ∑ wa : Fin 2 × Fin 2, A (.kinetic wa.1 wa.2) := by
    change (∑ wa : Fin 2 × Fin 2, D.sineInputActivity H roots (.inr (.inl ())) wa κ b s R) = _
    simp only [KernelChart.sineInputActivity, KernelChart.sineComponentLabelBudget, A,
      oldUnitLabelSlice, KernelChart.sineInputSlopeComponent, Option.isSome_some, ite_true]
  have hl : S (.inr (.inr (.inl ()))) =
      (∑ w, A (.mass w)) + ∑ wa : Fin 2 × Fin 2, A (.oldSlope wa.1 wa.2) := by
    change (∑ a : Fin 2 ⊕ (Fin 2 × Fin 2),
      D.sineInputActivity H roots (.inr (.inr (.inl ()))) a κ b s R) = _
    rw [Fintype.sum_sum_type]
    simp only [KernelChart.sineInputActivity, KernelChart.sineComponentLabelBudget, A,
      oldUnitLabelSlice, KernelChart.sineInputComponent, KernelChart.sineInputSlopeComponent,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false, ite_true, one_mul, s]
  have hEmpty : (∑' i : roots.Ix, S (.inr (.inr (.inr i)))) = 0 := tsum_empty
  have he : (∑' i, S i) = S (.inl ()) + (S (.inr (.inl ())) + S (.inr (.inr (.inl ())))) := by
    simp only [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype (f := fun u : Unit => _),
      Fintype.sum_unique, hEmpty, add_zero]
  change (∑' i, S i) ≤ (∑' i : Empty, wickJoinedNormAt (roots.term i) κ b s) + _ at h
  rw [he, tsum_empty, zero_add, hq, hk, hl] at h
  exact (le_of_eq (by ac_rfl)).trans h

end TiltedIsing.Impl.RG.Packet3.Item5InputComponent

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The actual local sibling can supply the required tag at its shell.
Its activity is paid from the mixed prescribed endpoint budget, with
no additional factor of ordinary smallness. -/
theorem mixed_sineLocalActivity_le_of_tag {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (cursor j : ℕ) (κ R : ℝ)
    {κWide b ρ Cend Cz Cs c₁ cΓ M δ η q : ℝ} {J : ℕ} {tags : Set (Option ℕ)}
    (hb : 1 ≤ b) (hr : 0 ≤ R) (hm : 1 ≤ M)
    (hSmall : max δ (Cz * δ ^ 2) ≤ 1)
    (hX : X.Admissible κWide b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hx : X.OrdinaryEndpointBudget κWide b J tags q)
    (hy : Y.OrdinaryEndpointBudget κWide b J tags q) (hj : j + 1 ≤ J)
    (htag : some (j + 1) ∈ tags) :
    let s := infraredScale D.shell (j + 1)
    let P := X.toPrimitive.replaceBefore Y.toPrimitive cursor
    let H : Hist (j + 1) := fun i => P.history i.val
    R ≤ M * s →
      (∑ k ∈ Item5InputComponent.all, wickSineLabelActivity b s
        (fun _ l => Item5InputComponent.oldUnitLabelSlice D H κ R k l)) ≤
        ENNReal.ofReal (M * ((b ^ 4 * (10 +
          2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)) * q)) := by
  intro s P H hR
  refine (Item5InputComponent.oldUnitLabelSlice_activity_le_of_radius
    D H κ b R M (zero_lt_one.trans_le hb) hr hm hR).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mixed_oldUnitWeightedLocalCost_le_of_tag X Y cursor hb hSmall hX hY hx hy hj htag)
    (zero_le_one.trans hm))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

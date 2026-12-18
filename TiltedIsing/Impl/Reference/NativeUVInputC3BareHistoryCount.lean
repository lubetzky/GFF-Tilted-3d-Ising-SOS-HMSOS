-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockCount
public import TiltedIsing.Impl.RG.ReferenceUVTorusSelections
import Mathlib.Tactic

/-! # Retained subset counts for the polarized bare action -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private noncomputable def retainedAtVertex {r q f : ℕ}
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (i : Fin (r+q)) :
    Finset (Fin (referenceUV_bareDegree r q i)) :=
  Finset.univ.filter fun l =>
    (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)) ⟨i,l⟩ ∈ s.val

private theorem retainedAtVertex_injective {r q f : ℕ} :
    Function.Injective (retainedAtVertex (r := r) (q := q) (f := f)) := by
  intro s t h
  apply Subtype.ext
  ext l
  let en := jetKernelOneStepInputEnum (referenceUV_bareDegree r q)
  obtain ⟨⟨i,z⟩,rfl⟩ := en.surjective l
  have he := Finset.ext_iff.mp (congrFun h i) z
  simpa only [retainedAtVertex, Finset.mem_filter, Finset.mem_univ, true_and] using he

private theorem retainedAtVertex_card {r q f : ℕ}
    (s : {s // s ∈ referenceUV_bareSelections r q f}) :
    ∑ i, (retainedAtVertex s i).card = f := by
  classical
  let F := referenceUV_bareDegree r q
  let en := jetKernelOneStepInputEnum F
  have he : (Finset.univ.filter (fun i => referenceUV_bareRole s.val i = .external)) = s.val := by
    ext l
    by_cases hl : l ∈ s.val
    · simp [referenceUV_bareRole, hl]
    · simp [referenceUV_bareRole, hl]
      split <;> decide
  have hf := (Finset.mem_filter.mp s.property).2.2
  unfold firstTreeRoleCount at hf
  rw [Fintype.card_subtype, he] at hf
  simp only [retainedAtVertex, Finset.card_filter]
  calc
    _ = ∑ z : JetKernelOneStepInputSlots F, (if en z ∈ s.val then 1 else 0 : ℕ) :=
      (Fintype.sum_sigma (fun z => if en z ∈ s.val then 1 else 0)).symm
    _ = ∑ l, (if l ∈ s.val then 1 else 0 : ℕ) :=
      en.sum_comp (fun l => if l ∈ s.val then 1 else 0)
    _ = _ := by rw [Finset.sum_boole]; simpa using hf

/-- Regrouping the bare retained occurrences by their original vertex
puts the compatible BBF counts inside the same retained-subset budget
used by the integer-shell estimates. Each polarized source and
interaction vertex retains its own label. -/
theorem nativeUVC3TopBareHistoryCount_le
    {r q f : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (j : Fin f ⊕ Fin q) (Γ : ℝ) (η : ℝ≥0∞) :
    (∑ s : {s // s ∈ referenceUV_bareSelections r q f},
      let A := referenceUV_bareSelectedCoefficient L v χ s j
      (∑ S ∈ wickSpanningTrees,
        ((compatibleContractionHistories S.toList A.occurrences.blackVertex
          A.occurrences.whiteVertex).card : ℝ≥0∞)) *
        η^(r+q-1) * ENNReal.ofReal (Γ^(A.contractedPairs-(r+q-1)))) ≤
      referenceUV_torusRetainedSubsetBudget (referenceUV_bareDegree r q) f Γ η := by
  classical
  let F := referenceUV_bareDegree r q
  let U := {s // s ∈ referenceUV_bareSelections r q f}
  let cap (a : ∀ i, Finset (Fin (F i))) i := F i - (a i).card
  let D (a : ∀ i, Finset (Fin (F i))) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (cap a)) : ℝ≥0∞) *
      η^(r+q-1) * ENNReal.ofReal (Γ^((∑ i, cap a i)/2-(r+q-1)))
  have hbudget (s : U) :
      let A := referenceUV_bareSelectedCoefficient L v χ s j
      (∑ S ∈ wickSpanningTrees,
        ((compatibleContractionHistories S.toList A.occurrences.blackVertex
          A.occurrences.whiteVertex).card : ℝ≥0∞)) *
        η^(r+q-1) * ENNReal.ofReal (Γ^(A.contractedPairs-(r+q-1))) ≤
        D (retainedAtVertex s) := by
    intro A
    let en := jetKernelOneStepInputEnum F
    let β (i : Fin (r+q)) (l : Fin (F i)) : Bool × Bool := (false, l.val % 2 = 0)
    let place (i : Fin (r+q)) (l : Fin (F i)) : Option (Fin 1) :=
      if en ⟨i,l⟩ ∈ s.val then some 0 else none
    have hrole : referenceUV_torusPlacedRole β place = referenceUV_bareRole s.val := by
      funext l
      obtain ⟨⟨i,k⟩,rfl⟩ := en.surjective l
      have he : (jetKernelOneStepInputEnum F).symm (en ⟨i,k⟩) = ⟨i,k⟩ := en.symm_apply_apply _
      by_cases hk : en ⟨i,k⟩ ∈ s.val
      <;> simp [referenceUV_torusPlacedRole, referenceUV_bareRole, F, he, place, β, hk]
    have hbal : firstTreeRoleCount (referenceUV_torusPlacedRole β place) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β place) .fastBlack := by
      rw [hrole]
      exact (Finset.mem_filter.mp s.property).2.1
    have hplace : referenceUV_placedSlots place = retainedAtVertex s := by
      funext i
      ext l
      by_cases hl : en ⟨i,l⟩ ∈ s.val
      <;> simp [referenceUV_placedSlots, retainedAtVertex, place, en, F, hl]
    have hc (i : Fin (r+q)) :
        Nat.card {l // Sum.elim A.occurrences.blackVertex A.occurrences.whiteVertex l = i} =
          cap (retainedAtVertex s) i := by
      let Balanced := {role : ReferenceUVBareSlot r q → FirstTreeFieldRole //
        firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack}
      let capacity (R : Balanced) :=
        let m := firstTreeRoleCount R.val .fastBlack
        let X := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F)
          (firstTreeBalancedRoleEnum R.val R.property)
        Nat.card {l : Fin m ⊕ Fin m // Sum.elim X.blackVertex X.whiteVertex l = i}
      have h : capacity ⟨referenceUV_torusPlacedRole β place, hbal⟩ =
          F i - (referenceUV_placedSlots place i).card :=
        referenceUV_torusPlaced_capacity β place hbal i
      have hEq : (⟨referenceUV_torusPlacedRole β place,hbal⟩ : Balanced) =
          ⟨referenceUV_bareRole s.val,(Finset.mem_filter.mp s.property).2.1⟩ := Subtype.ext hrole
      rw [hEq,hplace] at h
      exact h
    have hpairs : ∑ i, cap (retainedAtVertex s) i = 2 * A.contractedPairs := by
      have h := referenceUV_torusPlaced_sum_capacity β place hbal
      rw [hplace, hrole] at h
      exact h
    have hh := jetKernelOneStep_wick_histories_sum_le_assigned
      A.occurrences.blackVertex A.occurrences.whiteVertex
    simp_rw [hc] at hh
    have hcount : (∑ S ∈ wickSpanningTrees,
        ((compatibleContractionHistories S.toList A.occurrences.blackVertex
          A.occurrences.whiteVertex).card : ℝ≥0∞)) ≤
          (Nat.card (JetKernelOneStepAssignedWickTrees (cap (retainedAtVertex s))) : ℝ≥0∞) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hh
    unfold D
    rw [hpairs, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact mul_le_mul' (mul_le_mul' hcount le_rfl) le_rfl
  refine (Finset.sum_le_sum fun s _ => hbudget s).trans ?_
  unfold referenceUV_torusRetainedSubsetBudget
  change (∑ s : U, D (retainedAtVertex s)) ≤
    ∑ a ∈ Finset.univ.filter (fun a => (∑ i, (a i).card) = f), D a
  let image := (Finset.univ : Finset U).image retainedAtVertex
  calc
    _ = ∑ a ∈ image, D a := by
      symm
      exact Finset.sum_image (fun _ _ _ _ h => retainedAtVertex_injective h)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro a ha
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, retainedAtVertex_card s⟩

end TiltedIsing.Impl.Reference

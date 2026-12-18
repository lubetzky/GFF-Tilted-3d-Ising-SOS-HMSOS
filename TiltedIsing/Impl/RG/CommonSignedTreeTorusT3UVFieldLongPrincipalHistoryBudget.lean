-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalOwnerLayout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalOrderSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPermutationMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLengthDomain
import Mathlib.Tactic

/-! # Reindexing the physical principal chart budget by kept small histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer PhysicalT3Successor
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem sum_mask_eq_tsum {H J : Type*} [Fintype H]
    (mask : Finset H) (keep : H → Prop) (f : H → ℝ≥0∞)
    (e : J → H) (he : Function.Injective e)
    (hdom : ∀ h ∈ mask, keep h → h ∈ Set.range e) :
    (∑ h ∈ mask, if keep h then f h else 0) =
      ∑' j, if e j ∈ mask ∧ keep (e j) then f (e j) else 0 := by
  let g h := if h ∈ mask ∧ keep h then f h else 0
  have hsupp : Function.support g ⊆ Set.range e := by
    intro h hh
    have hk : h ∈ mask ∧ keep h := by
      by_contra hn
      exact hh (ite_eq_right hn)
    exact hdom h hk.1 hk.2
  have hg : (∑ h ∈ mask, if keep h then f h else 0) = ∑ h, g h := by
    simp only [g, ite_and, Finset.sum_ite_mem, Finset.univ_inter]
  calc
    _ = ∑ h, g h := hg
    _ = ∑' h, g h := (tsum_fintype g).symm
    _ = ∑' j, g (e j) := (he.tsum_eq hsupp).symm
    _ = _ := rfl

/-- A nonnegative sum over kept long histories at the matching degree reindexes
injectively to the small tuple carrier, with the owner and length filters retained. -/
theorem uvLongPrincipal_keptHistorySum_eq_smallDegree
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {k n : ℕ}
    (V : Finset (UVNativeFieldEndpoint T)) (σ : Equiv.Perm (Fin (n+2)))
    (f : UVNativeFieldHistory T k → ℝ≥0∞) :
    (∑ h ∈ uvFieldLongPrincipalHistories k V,
      if physicalT3OuterEmittedDegree h.val = n+2 ∧
        uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ h) = true then f h else 0) =
      ∑' j : UVSmallTupleCarrier D T k,
        if uvSmallTupleToField j ∈ uvFieldLongPrincipalHistories k V ∧ j.2.val.degree = n+2 ∧
          uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ (uvSmallTupleToField j)) = true
        then f (uvSmallTupleToField j) else 0 := by
  let H := UVNativeFieldHistory T k
  letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  let keep (h : H) := physicalT3OuterEmittedDegree h.val = n+2 ∧
    uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ h) = true
  let e := uvSmallTupleToField (D := D) (T := T) (k := k)
  have hdom (h : H) (_ : h ∈ uvFieldLongPrincipalHistories k V) (hk : keep h) :
      h ∈ Set.range e := by
    cases hL : uvSectionFieldLength D hT 0 σ h with
    | none =>
      have hc := hk.2
      simp [hL, uvFieldLongPrincipalCut] at hc
    | some L =>
      exact uvSectionFieldLength_dom_at_consumer_degree hT 0 σ h L hL hk.1
  convert sum_mask_eq_tsum (uvFieldLongPrincipalHistories k V) keep f e
    uvSmallTupleToField_injective hdom using 1
  · refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hk : keep h
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
  · apply tsum_congr
    intro j
    have hk : e j ∈ uvFieldLongPrincipalHistories k V ∧ keep (e j) ↔
        uvSmallTupleToField j ∈ uvFieldLongPrincipalHistories k V ∧ j.2.val.degree = n+2 ∧
          uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ (uvSmallTupleToField j)) = true := by
      simp only [keep, e, uvSmallTupleToField_degree]
    by_cases hj : e j ∈ uvFieldLongPrincipalHistories k V ∧ keep (e j)
    · rw [ite_eq_left hj, ite_eq_left (hk.mp hj)]
    · rw [ite_eq_right hj, ite_eq_right (mt hk.mpr hj)]

/-- Absolute image rows of the physical principal covariance, grouped by the
small tuple history at precisely the consumer degree. -/
theorem uvFieldLongPrincipalImageMass_eq_smallDegree
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (V : Finset (UVNativeFieldEndpoint T)) (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (α : Fin (n+2) → JetLeg) (q : Fin (n+1) → Pt ⧸ Γ[T]) :
    let row (σ : Equiv.Perm (Fin (n+2))) (h : UVNativeFieldHistory T k) :=
      ∑ u : (∀ i, UVFieldTailImage S (q i)),
        ‖uvFieldPrincipalHistoryRow D β ξ hT cut y C receive h
          ((@Fin.cons (n+1) (fun _ => JetLeg × S) (α 0, ⟨0, hRoot⟩)
            (fun i => (α i.succ, ⟨infraredTorusImageEquiv Γ[T] (q i,(u i).val),
              (u i).property⟩))) ∘ σ)‖
    ENNReal.ofReal (uvFieldLongPrincipalImageMass D β ξ hT cut y C (k := k) V ⟨n, α,q⟩ S hRoot
        receive (uvSectionFieldLength D hT 0)) =
      ∑' j : UVSmallTupleCarrier D T k,
        if uvSmallTupleToField j ∈ uvFieldLongPrincipalHistories k V ∧ j.2.val.degree = n+2 then
          ∑ σ : Equiv.Perm (Fin (n+2)),
            if uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ (uvSmallTupleToField j))
            then ENNReal.ofReal (row σ (uvSmallTupleToField j)) else 0
        else 0 := by
  intro row
  have hrow σ h : 0 ≤ row σ h := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum : uvFieldLongPrincipalImageMass D β ξ hT cut y C (k := k) V ⟨n, α,q⟩ S hRoot
        receive (uvSectionFieldLength D hT 0) =
      ∑ σ : Equiv.Perm (Fin (n+2)), ∑ h ∈ uvFieldLongPrincipalHistories k V,
        if physicalT3OuterEmittedDegree h.val = n+2 ∧
          uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ h) = true
        then row σ h else 0 := by
    unfold uvFieldLongPrincipalImageMass
    dsimp only
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun h _ => ?_
    by_cases hd : physicalT3OuterEmittedDegree h.val = n+2
    · by_cases hc : uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ h) = true
      · simp only [hd, hc, and_self, ite_true, row]
      · simp [hc]
    · have hd' : n+2 ≠ physicalT3OuterEmittedDegree h.val := Ne.symm hd
      simp only [hd, false_and, ite_false, uvFieldPrincipalHistoryRow, dite_eq_right hd', norm_zero]
      simp
  let f (σ : Equiv.Perm (Fin (n+2))) (h : UVNativeFieldHistory T k) :=
    if physicalT3OuterEmittedDegree h.val = n+2 ∧
      uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ h) = true then row σ h else 0
  have hf σ h : 0 ≤ f σ h := by
    dsimp only [f]
    split
    · exact hrow σ h
    · exact le_rfl
  have hsplit (σ : Equiv.Perm (Fin (n+2))) :
      ENNReal.ofReal (∑ h ∈ uvFieldLongPrincipalHistories k V, f σ h) =
      ∑' j : UVSmallTupleCarrier D T k,
        if uvSmallTupleToField j ∈ uvFieldLongPrincipalHistories k V ∧ j.2.val.degree = n+2 ∧
          uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ (uvSmallTupleToField j)) = true
        then ENNReal.ofReal (row σ (uvSmallTupleToField j)) else 0 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun h _ => hf σ h]
    simp only [f, apply_ite, ENNReal.ofReal_zero]
    exact uvLongPrincipal_keptHistorySum_eq_smallDegree hT V σ (fun h => ENNReal.ofReal (row σ h))
  rw [hsum]
  change ENNReal.ofReal (∑ σ, ∑ h ∈ uvFieldLongPrincipalHistories k V, f σ h) = _
  rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => Finset.sum_nonneg fun h _ => hf σ h)]
  simp_rw [hsplit]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr
  intro j
  by_cases hk : uvSmallTupleToField j ∈ uvFieldLongPrincipalHistories k V ∧ j.2.val.degree = n+2
  · simp only [hk.1, hk.2, true_and, ite_true]
  · simp only [← and_assoc, hk, false_and, ite_false, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3

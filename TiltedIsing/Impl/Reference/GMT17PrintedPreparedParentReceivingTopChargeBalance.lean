-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeBalance
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeBalance
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import Mathlib.Tactic

/-! # Charge cancellation in the prepared shell-zero child at each placement -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem prepareWord_bareEndpoint_response_eq_zero_of_unbalanced
    (a z : ℝ) (e : BareEndpoint) (u : Position)
    (α : Fin (2 * (e.degree + 1)) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
    (T : MultilinearMap ℂ (fun _ : Fin (2 * (e.degree + 1)) => PlaneField) ℂ) :
    let M : PlaneGroupedMonomial e.degree := ⟨e.activity a, fun i => bareFieldAt (u + e.sites i)⟩
    (prepareWord z ⟨e.degree, M⟩).response e.degree
      (T.compLinearMap fun i => printedColorMap (printedChargeRow (α i))) = 0 := by
  intro M
  obtain ⟨i, hi⟩ : ∃ i, chartSiteParity (u + e.sites i) ≠ ((α i).val % 2 : ℕ) := by
    by_contra hn
    exact hα (labelBalance_of_siteCharge α (fun i => u + e.sites i)
      (bareEndpoint_siteCharge e u) (by simpa only [not_exists, not_not] using hn))
  refine prepareWord_colorMap_response_eq_zero_of_slot z M T
    (fun i => printedChargeRow (α i)) i ?_
  change printedColorMap (printedChargeRow (α i)) (bareFieldAt (u + e.sites i)) = 0
  rw [printedColorMap_bareFieldAt, chartConstantSiteVector, if_neg hi, zero_smul]

private theorem prepareWords_response_eq_zero_of_mem (z : ℝ) (P : TreeWords) (d : ℕ)
    (R : (Fin (2 * (d + 1)) → PlaneField) → ℂ)
    (h : ∀ M ∈ P, (prepareWord z M).response d R = 0) :
    TreeWords.response (P.flatMap (prepareWord z)) d R = 0 := by
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    rw [List.flatMap_cons, treeWords_response_append, h M List.mem_cons_self,
      ih (fun N hN => h N (List.mem_cons_of_mem _ hN)), add_zero]

/-- On the prescribed zero top ratio, every shell-zero tree has zero
prepared ordered response in unbalanced charge sectors. This includes
the unary all-slow word and the contracted terms at every insertion
count, at a fixed absolute start and fixed relative placement. -/
theorem printedPreparedTopChild_response_eq_zero_of_unbalanced
    (a w z : ℝ) (τ : ShellTree 0) (p : τ.Positions 0) (u : Position) (d : ℕ)
    (α : Fin (2 * (d + 1)) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
    (T : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    TreeWords.response ((τ.words a 0 (fun _ => (w, 0)) u p).flatMap (prepareWord z)) d
      (T.compLinearMap fun i => printedColorMap (printedChargeRow (α i))) = 0 := by
  classical
  obtain ⟨s, children⟩ := τ
  let t := topPlacementEquiv children p
  let x := printedPreparedBarePlacedSite children t
  let M (i : Fin (s + 1)) : WeightedWord :=
    ⟨(children i).degree, ⟨(children i).activity a, fun k => bareFieldAt (x ⟨i, k⟩ + u)⟩⟩
  have htop := topWords_eq_append_at a w children u p
  change ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, children⟩ u p =
    (if s = 0 then (children 0).words a u else []) ++ contractFastWords 0 0 M at htop
  rw [htop]
  apply prepareWords_response_eq_zero_of_mem
  intro N hN
  rcases List.mem_append.mp hN with hcarry | hfast
  · have he : N ∈ (children 0).words a u := by
      split_ifs at hcarry with hs
      · exact hcarry
      · simp at hcarry
    simp only [BareEndpoint.words, List.mem_singleton] at he
    subst N
    by_cases hd : (children 0).degree = d
    · cases hd
      exact prepareWord_bareEndpoint_response_eq_zero_of_unbalanced a z _ u α hα T
    · exact prepareWord_response_eq_zero_of_degree_ne z _ d hd _
  · simp only [contractFastWords, List.mem_flatMap] at hfast
    obtain ⟨k, _, hk⟩ := hfast
    simp only [List.mem_filterMap] at hk
    obtain ⟨r, _, hr⟩ := hk
    let A : PlaneWickDatum (s + 1) k.val := ⟨fun i => (children i).degree, r, fun _ => 0⟩
    let F := planeInternalSlots A
    change (if F.isEmpty then none else
      some ⟨k.val, ⟨((s + 1).factorial : ℂ)⁻¹ * planeExternalSign A *
        planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst F
          (fun b => bareFieldAt (x b + u)) * (∏ i, (children i).activity a),
        fun i => bareFieldAt (x (r i) + u)⟩⟩) = some N at hr
    by_cases hF : F.isEmpty = true
    · simp [hF] at hr
    · rw [if_neg hF, Option.some.injEq] at hr
      subst N
      by_cases hd : k.val = d
      · subst d
        rw [groupedPfaffian_bare_translate u x F]
        have hw : printedPreparedBareBranchFastWeight children t r =
            planeExternalSign A * planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst F
              (fun b => bareFieldAt (x b)) := by
          unfold printedPreparedBareBranchFastWeight
          change (if F.isEmpty then 0 else _) = _
          rw [if_neg hF]
          rfl
        rw [mul_assoc (((s + 1).factorial : ℂ)⁻¹), ← hw]
        exact printedPreparedBareSelected_response_eq_zero_of_unbalanced
          a z children t u r α hα T
      · exact prepareWord_response_eq_zero_of_degree_ne z _ d hd _

end TiltedIsing.Impl.Reference.GMT17Printed

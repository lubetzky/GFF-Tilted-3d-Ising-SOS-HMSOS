-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepTreeAssignments
import Mathlib.Tactic

/-! # Occurrence enumeration for the vacuum terms of the source increment -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

private theorem witnessEndpoint_vacuum_retained_eq_zero {r : ℕ}
    (d : SourceRGVacuumColorDatum r) : d.retained = 0 := by
  have h := (jetKernelOneStepInputRole_external_count d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))).symm.trans d.vacuum
  funext i
  change d.retained i = 0
  have hi := Finset.single_le_sum (f := d.retained) (fun j _ => Nat.zero_le (d.retained j))
    (Finset.mem_univ i)
  omega

/-- A vacuum datum is determined by its complete input degrees and
colour words. Its retained sets are forced to be empty, so the vacuum
series can be bounded by the unrestricted sum over degrees and colours
without paying a selection multiplicity (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_vacuumDegreeColor_injective (r : ℕ) :
    Function.Injective (fun d : SourceRGVacuumColorDatum r =>
      (⟨d.degree, d.color⟩ : Σ f : Fin r → ℕ, (i : Fin r) → Fin (f i + 2) → Bool)) := by
  intro a b h
  have ha := witnessEndpoint_vacuum_retained_eq_zero a
  have hb := witnessEndpoint_vacuum_retained_eq_zero b
  rcases a with ⟨haR, f, e, S, a, haB, haV, haE⟩
  rcases b with ⟨hbR, f', e', S', b, hbB, hbV, hbE⟩
  have hf : f = f' := congrArg Sigma.fst h
  subst f'
  have hab : a = b := eq_of_heq (Sigma.mk.inj h).2
  subst b
  change e = 0 at ha
  change e' = 0 at hb
  subst e
  subst e'
  have hS (i : Fin r) : (S i).val = ∅ :=
    Finset.card_eq_zero.mp (S i).property
  have hS' (i : Fin r) : (S' i).val = ∅ :=
    Finset.card_eq_zero.mp (S' i).property
  have hEq : S = S' := funext fun i => Subtype.ext ((hS i).trans (hS' i).symm)
  subst S'
  rfl

private theorem witnessEndpoint_vacuum_capacity {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n)) (hn : n = 0) (i : Fin r) :
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i} =
      (a.words i).length := by
  subst n
  let F (j : Fin (q + q + 0)) : ℕ := if a.owner j = i then 1 else 0
  have hsum := jetKernelOneStep_sum_occurrences a F
  have hlocal (k : Fin r) (j : Fin (a.words k).length) : F ((a.words k).get j) =
      if k = i then 1 else 0 := by
    unfold F
    rw [a.support k _ (List.get_mem _ _)]
  simp only [hlocal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hlocalSum : (∑ k : Fin r, (a.words k).length * (if k = i then 1 else 0)) =
      (a.words i).length := by
    simp [mul_ite]
  have hsplit : (∑ j, F j) = Nat.card
      {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i} := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter, Fintype.sum_sum_type]
    simp only [F, GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  refine hsplit.symm.trans (hsum.symm.trans ?_)
  exact hlocalSum

/-- The actual vacuum datum admits the tree and slot reserve with its
complete input degrees, since no occurrences are retained. -/
theorem witnessEndpoint_vacuum_treeCount_le {r : ℕ} (hr : 2 ≤ r)
    (d : SourceRGVacuumColorDatum r) :
    let q := firstTreeRoleCount
      (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
    2 ^ r * Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
      Nat.card {j : Fin q ⊕ Fin q // Sum.elim d.family.blackVertex d.family.whiteVertex j = i})) ≤
      (r - 2).factorial * ∏ i, 4 ^ (d.degree i + 2) := by
  intro q
  have hcap (i : Fin r) : Nat.card {j : Fin q ⊕ Fin q //
      Sum.elim d.family.blackVertex d.family.whiteVertex j = i} = d.degree i + 2 :=
    (witnessEndpoint_vacuum_capacity d.family d.vacuum i).trans (d.length i)
  simp only [hcap]
  exact jetKernelOneStep_wickTree_assignments_four_reserve (fun i => d.degree i + 2) hr

/-- In the field-free datum every complete slot is fast. Its input degree
sum is twice the number of black contracted slots, with no retained
degree charge left over. -/
theorem witnessEndpoint_vacuum_total_degree {r : ℕ}
    (d : SourceRGVacuumColorDatum r) :
    (∑ i, (d.degree i + 2)) =
      let q := firstTreeRoleCount
        (jetKernelOneStepInputRole d.selection
          (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
      q + q := by
  simpa [d.length, d.vacuum] using
    jetKernelOneStep_sum_occurrences d.family (fun _ => (1 : ℕ))

end TiltedIsing.Impl.Transfer

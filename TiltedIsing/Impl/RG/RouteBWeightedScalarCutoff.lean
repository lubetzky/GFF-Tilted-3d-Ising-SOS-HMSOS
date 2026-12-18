-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSignedVacuum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass
import Mathlib.Tactic

/-! # Weighted cutoff rows for the signed scalar exit -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Bound the coefficients on the original chronological cutoff by the
complete scalar rows at each actual prefix switch. Both sides use the
same source word and the same cutoff on the child occurrences. -/
private theorem chronologicalScalarCutoffMass_le_weightedRows
    {G : KernelChart} (P Y : Item5PrimitivePrefix G) (j : ℕ)
    (F : Item5Cutoff) (e : PosWord) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) :
    let R := Item5Observation.addressChronological P Y j (.scalar e)
    let row : Option (Fin (j + 1)) → Item5VacuumRootAddress (e.1 :: e.2) → ENNReal
      | none => Item5Observation.weightedVacuumRow P (P.replaceBefore Y 0) j F κ τ false ∅ e
      | some t => Item5Observation.weightedVacuumRow (P.replaceBefore Y t.val)
          (P.replaceBefore Y (t.val + 1)) j F κ τ false ∅ e
    (∑ v ∈ R.select F, ‖R.coefficient v‖ₑ) ≤ ∑ t, ∑' v, row t v := by
  classical
  intro R row
  have hScalar (X Z : Item5PrimitivePrefix G) :
      (Item5Observation.addressScalar X Z j e).cutoffMass F (fun _ _ _ => 1) ≤
        ∑' v, Item5Observation.weightedVacuumRow X Z j F κ τ false ∅ e v := by
    unfold Item5Observation.addressScalar
    rw [Item5AddressFamily.cutoffMass_bind]
    refine (Finset.sum_le_sum fun v hv => ?_).trans (ENNReal.sum_le_tsum _)
    have hw : v.2 ∈ Item5CenteredAddress.window ((F.1.lattice j).internal (vacuumPairs v.1.2))
        (Item5CenteredState.selection G j) :=
      (Finset.mem_sigma.mp hv).2
    have hc : Item5Observation.vacuumComponentsSelected G j e v :=
      ((Item5CenteredAddress.mem_window _ _ _).mp hw).2
    have hb := Item5Observation.cutoffMass_vacuumAddr_le_weightedVacuumRow_of_selected X Z j F
      hκ τ false ∅ e v hc
    have hC (A : Item5AddressFamily) : A.cutoffMass F (fun _ _ _ => 1) ≤
        A.cutoffMass F (Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)) := by
      have hh := A.ofReal_markedMass_le_cutoffMass G F hτ (fun _ => True) (fun _ => True) (fun _ => ∅)
        (fun _ _ => trivial)
      simpa only [Item5AddressFamily.markedMass, Finset.filter_true, Finset.sum_empty, mul_zero,
        Real.exp_zero, mul_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm,
        Item5AddressFamily.cutoffMass] using hh
    refine (hC _).trans ?_
    simp only [Bool.false_eq_true, false_implies] at hb
    refine le_trans ?_ hb
    have hExp (S : Finset (ℝ × ℝ)) : (1 : ENNReal) ≤ ENNReal.ofReal (Real.exp (κ * wickSpatialLength S)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
        (mul_nonneg hκ ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength S))))
    rw [mul_comm]
    simpa only [mul_one] using mul_le_mul_right (hExp _) _
  have hnorm : (∑ v ∈ R.select F, ‖R.coefficient v‖ₑ) =
      R.cutoffMass F (fun _ _ _ => 1) := by
    simp [Item5AddressFamily.cutoffMass]
  rw [hnorm]
  unfold R Item5Observation.addressChronological
  rw [Item5AddressFamily.cutoffMass_bind]
  exact Finset.sum_le_sum fun t _ => by
    cases t with
    | none => exact hScalar P (P.replaceBefore Y 0)
    | some t => exact hScalar (P.replaceBefore Y t.val) (P.replaceBefore Y (t.val + 1))

/-- The fully tested absolute chronological scalar mass is bounded by the
rooted sums at each prefix switch, with the tests on the restored
word. This is the mass used in the signed scalar exit. -/
theorem packet9_testedChronologicalScalarMass_le_weightedRooted
    {G : KernelChart} (P Y : Item5PrimitivePrefix G) (j m : ℕ)
    (F : Item5Cutoff) (test : PosWord → ENNReal) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) :
    let w (e : Fin (m + 1) → CoefficientRgEdge) : PosWord := (e 0, List.ofFn (e ∘ Fin.succ))
    let R e := Item5Observation.addressChronological P Y j (.scalar (w e))
    let row : Option (Fin (j + 1)) → (e : PosWord) → Item5VacuumRootAddress (e.1 :: e.2) → ENNReal
      | none => Item5Observation.weightedVacuumRow P (P.replaceBefore Y 0) j F κ τ false ∅
      | some t => Item5Observation.weightedVacuumRow (P.replaceBefore Y t.val)
          (P.replaceBefore Y (t.val + 1)) j F κ τ false ∅
    (∑' e, test (w e) * ∑ v ∈ (R e).select F, ‖(R e).coefficient v‖ₑ) ≤
      ∑ t, ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1), ∑' u : Pt,
        ∑' v : Item5VacuumRootedLabel d m,
          let z := (item5VacuumRootedLabelEquiv d u).symm v
          let e := item5VacuumPinnedWord z.1
          test e * row t e ⟨⟨r, d⟩, z.2⟩ := by
  classical
  intro w R row
  let E : (Fin (m + 1) → CoefficientRgEdge) ≃ (Σ u : Pt, Item5PinnedSources m u) :=
    { toFun := fun e => ⟨anchor (e 0), ⟨e, rfl⟩⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨u, e, rfl⟩; rfl }
  let M t (e : Fin (m + 1) → CoefficientRgEdge) := test (w e) * ∑' v, row t (w e) v
  calc
    _ ≤ ∑' e, ∑ t, M t e := by
      apply ENNReal.tsum_le_tsum
      intro e
      rw [← Finset.mul_sum]
      refine (mul_le_mul_right
        (chronologicalScalarCutoffMass_le_weightedRows P Y j F (w e) hκ hτ) (test (w e))).trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun t _ => by cases t <;> rfl
    _ = ∑ t, ∑' e, M t e := Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← E.symm.tsum_eq (M t), ENNReal.tsum_sigma']
      have hr :
          (∑' u : Pt, ∑' p : Item5PinnedSources m u, M t p.val) =
          ∑' u : Pt, ∑' p : Item5PinnedSources m u, ∑' v,
            test (item5VacuumPinnedWord p) * row t (item5VacuumPinnedWord p) v := by
        refine tsum_congr fun u => tsum_congr fun p => ?_
        exact ENNReal.tsum_mul_left.symm
      change (∑' u : Pt, ∑' p : Item5PinnedSources m u, M t p.val) = _
      rw [hr]
      cases t with
      | none =>
        exact packet9_testedWeightedVacuumRow_tsum_eq_rooted P (P.replaceBefore Y 0)
          j m F κ τ false ∅ test
      | some t =>
        exact packet9_testedWeightedVacuumRow_tsum_eq_rooted
          (P.replaceBefore Y t.val) (P.replaceBefore Y (t.val + 1)) j m F κ τ false ∅ test

end TiltedIsing.Impl.RG.Weak51
end

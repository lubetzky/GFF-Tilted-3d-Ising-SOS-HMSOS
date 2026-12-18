-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchAtom
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SineChange

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Wick
import Mathlib.Tactic

/-! # Selected child replacements before the forest integral -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The selected inherited child occurrence in the signed Wick integrand.
The other factors use the original selected lines and residual minor
at the same forest point. -/
noncomputable def item5WickChildChange {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (u : h.1.val → ℝ) (C : Matrix (Fin q) (Fin q) ℂ)
    (K K' : Fin (r + 1) → ℂ) (i : Fin (r + 1)) : ℂ :=
  item5ProductMark K K' i * contractionCovarianceProduct C h.2.val *
    (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u h.2.val).det

/-- When the covariance is unchanged, the actual Wick telescope is
exactly the sum over selected child occurrences. This applies above
the birth shell of a chronological switch. -/
theorem item5_wickDifference_same_covariance {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (u : h.1.val → ℝ) (C : Matrix (Fin q) (Fin q) ℂ) (K K' : Fin (r + 1) → ℂ) :
    item5WickDifference a h u C C K K' = ∑ i, item5WickChildChange a h u C K K' i := by
  let L (i : Fin h.1.val.toList.length) :=
    C (jetKernelOneStepHistoryBlackEmbedding h.2.val i)
      (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)
  let M := wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u h.2.val
  change (∑ i, item5ProductMark K K' i) * (∏ i, L i) * M.det +
    (∏ i, K' i) * (∑ i, item5ProductMark L L i) * M.det +
    (∏ i, K' i) * (∏ i, L i) *
      (∫ t in (0 : ℝ)..1, shortMemoryDeterminantVariation (M + (t : ℂ) • (M - M)) (M - M)) = _
  rw [← item5_product_sub_eq L L, ← item5_det_sub_eq_integral M M]
  simp only [sub_self, mul_zero, zero_mul, add_zero, item5WickChildChange, Finset.sum_mul]
  rw [jetKernelOneStep_history_covariance_prod]

/-- A factor common to the two child components remains on that child
in each selected replacement. In particular a signed displacement
factor can be taken outside the difference without dividing by it. -/
theorem item5_productMark_mul_pointwise {r : ℕ} (W K K' : Fin r → ℂ) (i : Fin r) :
    item5ProductMark (fun l => W l * K l) (fun l => W l * K' l) i =
      (∏ l, W l) * item5ProductMark K K' i := by
  rw [← item5_prod_childMarkFactors (fun l => W l * K l) (fun l => W l * K' l),
    ← item5_prod_childMarkFactors K K']
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  by_cases h : l = i
  · subst l
    simp only [item5ChildMarkFactors, Function.update_self, mul_sub]
  · simp only [item5ChildMarkFactors, Function.update_of_ne h]
    split <;> rfl

private theorem item5_covariance_det_sum_sine {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (t : h.1.val → ℝ)
    (c d : Fin q → Bool → ℂ) (G : Fin q → Fin q → Bool → Bool → ℂ) :
    let F (C : Matrix (Fin q) (Fin q) ℂ) :=
      contractionCovarianceProduct C h.2.val *
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C t h.2.val).det
    (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      ((∏ i, c i (u i)) * (∏ j, d j (v j))) * F (fun i j => G i j (u i) (v j))) =
      F (fun i j => ∑ u, ∑ v, c i u * d j v * G i j u v) := by
  intro F
  let S := h.1.val
  let fst (e : ForestPair (Fin (r + 1))) := e.1.1
  let snd (e : ForestPair (Fin (r + 1))) := e.1.2
  let P (i j : Fin (q - S.toList.length)) :=
    (forestInterpolation (forestEdgeSetGraph fst snd S)
      (forestEdgeParameters fst snd S t)
      (a.blackVertex (contractionResidualBlack h.2.val i))
      (a.whiteVertex (contractionResidualWhite h.2.val j)) : ℂ)
  exact wickHistory_sum_covariance_det h.2.val (contractionHistory_le h.2.val) c d G P

/-- At each complete label and forest point, sum the signed endpoint
displacements for a selected inherited child before taking a norm.
The same residual minor is evaluated using the centered entries.
For the sine chart the finite endpoint weights are `sineWickWeight`. -/
theorem item5_wickChildChange_sum_displacements {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (t : h.1.val → ℝ) (c d : Fin q → Bool → ℂ) (G : Fin q → Fin q → Bool → Bool → ℂ)
    (K K' : Fin (r + 1) → ℂ) (i : Fin (r + 1)) :
    (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      ((∏ l, c l (u l)) * (∏ m, d m (v m))) *
        item5WickChildChange a h t (fun l m => G l m (u l) (v m)) K K' i) =
      item5WickChildChange a h t (fun l m => ∑ u, ∑ v, c l u * d m v * G l m u v) K K' i := by
  let F (B : Matrix (Fin q) (Fin q) ℂ) :=
    contractionCovarianceProduct B h.2.val *
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex B t h.2.val).det
  let P := item5ProductMark K K' i
  have hr (B : Matrix (Fin q) (Fin q) ℂ) : item5WickChildChange a h t B K K' i = P * F B :=
    mul_assoc _ _ _
  let C (u v : Fin q → Bool) : Matrix (Fin q) (Fin q) ℂ := fun l m => G l m (u l) (v m)
  let E : Matrix (Fin q) (Fin q) ℂ := fun l m => ∑ u, ∑ v, c l u * d m v * G l m u v
  let W (u v : Fin q → Bool) := (∏ l, c l (u l)) * (∏ m, d m (v m))
  change (∑ u, ∑ v, W u v * item5WickChildChange a h t (C u v) K K' i) =
    item5WickChildChange a h t E K K' i
  calc
    _ = P * (∑ u, ∑ v, W u v * F (C u v)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [hr (C u v), mul_left_comm]
    _ = P * F E := congrArg (P * ·) (item5_covariance_det_sum_sine a h t c d G)
    _ = _ := (hr E).symm

end TiltedIsing.Impl.RG.Packet3

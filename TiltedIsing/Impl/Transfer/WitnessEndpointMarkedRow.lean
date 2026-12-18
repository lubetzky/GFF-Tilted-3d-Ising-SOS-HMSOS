-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Collecting the lifted marked atoms at a prescribed quotient word -/

public section

namespace TiltedIsing.Impl.Transfer

open scoped Classical

private theorem markedImpulse_hasSum {X Z E : Type*} [NormedAddCommGroup E]
    (project : X → Z) (x : X) (z : Z) (a : E) :
    HasSum (fun y : {y // project y = z} => if y.val = x then a else 0)
      (if project x = z then a else 0) := by
  by_cases h : project x = z
  · rw [ite_eq_left h]
    apply (hasSum_ite_eq (⟨x,h⟩ : {y // project y = z}) a).congr_fun
    intro y
    simp only [Subtype.ext_iff]
  · rw [ite_eq_right h]
    apply (show HasSum (fun _ : {y // project y = z} => (0 : E)) 0 from hasSum_zero).congr_fun
    intro y
    have hy : y.val ≠ x := fun e => h ((congrArg project e).symm.trans y.property)
    simp [hy]

/-- An absolute marked input row is a finite sum of lifted atoms.
Its signed periodization is the sum of exactly the corrected
coefficients above the requested quotient word. The same row works
when several atoms project to that word, and its absolute sum
is bounded by their total absolute mass. -/
theorem witnessEndpoint_markedRow_hasSum
    {I X Z : Type*} [Fintype I] (project : X → Z)
    (lift : I → X) (amplitude : I → ℂ) (phase : I → X → ℂ) (z : Z) :
    let corrected := fun i => phase i (lift i) * amplitude i
    let F := fun y : {y // project y = z} =>
      ∑ i, phase i y.val * (if y.val = lift i then amplitude i else 0)
    HasSum F (∑ i, if project (lift i) = z then corrected i else 0) ∧
      Summable (fun y => ‖F y‖) ∧
      (∑' y, ‖F y‖) ≤ ∑ i, if project (lift i) = z then ‖corrected i‖ else 0 := by
  intro corrected F
  let M (i : I) (y : {y // project y = z}) :=
    if y.val = lift i then ‖corrected i‖ else 0
  have hf (y : {y // project y = z}) :
      F y = ∑ i, if y.val = lift i then corrected i else 0 := by
    dsimp only [F]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : y.val = lift i <;> simp [h, corrected]
  have hM (i : I) : HasSum (M i) (if project (lift i) = z then ‖corrected i‖ else 0) :=
    markedImpulse_hasSum project (lift i) z ‖corrected i‖
  have hs := hasSum_sum (s := Finset.univ) (fun i _ => hM i)
  have hle (y : {y // project y = z}) : ‖F y‖ ≤ ∑ i, M i y := by
    rw [hf]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    by_cases h : y.val = lift i <;> simp [M,h]
  have hsum := hs.summable.of_nonneg_of_le (fun y => norm_nonneg (F y)) hle
  exact ⟨(hasSum_sum (s := Finset.univ) (fun i _ =>
    markedImpulse_hasSum project (lift i) z (corrected i))).congr_fun hf, hsum,
      (hsum.tsum_le_tsum hle hs.summable).trans_eq hs.tsum_eq⟩

end TiltedIsing.Impl.Transfer

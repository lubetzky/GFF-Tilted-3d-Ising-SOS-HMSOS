-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

import Mathlib.Tactic

/-! # The local-source factor at its actual prepared child coefficient -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- In the degree-two source injection the fields have zero jets and
sit at the physical source anchor. This support survives the exterior
average, which permutes just the two field occurrences. -/
theorem item5_sourceLocal_eq_zero_of_unsupported
    (e : CoefficientRgEdge) (c : Fin 2 → Fin 2 → ℂ) (a : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (h : ¬ ((fun i => (a i).2) = (fun _ => JetMultiIndex.zero) ∧
      x = (fun _ => anchor e))) :
    sourceLocal e c 2 a x = 0 := by
  classical
  simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_true, sourceBilinearAlternating,
    jetKernelOneStepAlternating]
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro π _
  have hn : ¬ ((fun i => (a (π i)).2) = (fun _ => JetMultiIndex.zero) ∧
      (fun i => x i - anchor e) ∘ π = 0) := by
    rintro ⟨hj, hx⟩
    apply h
    constructor
    · funext i
      simpa only [Equiv.apply_symm_apply] using congrFun hj (π.symm i)
    · funext i
      apply sub_eq_zero.mp
      simpa only [Function.comp_apply, Pi.zero_apply, Equiv.apply_symm_apply] using congrFun hx (π.symm i)
  simp [Function.comp_apply, hn]

/-- The insertion cost is controlled by the actual local coefficient
at the chosen edge. The exterior average has unit total absolute weight. -/
theorem item5_sourceLocal_norm_le (e : CoefficientRgEdge) (c : Fin 2 → Fin 2 → ℂ)
    (B : ℝ) (hB : ∀ v w, ‖c v w‖ ≤ B) (a : Fin 2 → JetLeg) (x : Fin 2 → Pt) :
    ‖sourceLocal e c 2 a x‖ ≤ 2 * B := by
  classical
  let f (α : Fin 2 → JetLeg) (y : Fin 2 → Pt) :=
    if (α 0).1.val % 2 = 0 ∧ (α 1).1.val % 2 = 1 ∧
      (fun i => (α i).2) = (fun _ => JetMultiIndex.zero) ∧ y = 0 then
        2 * c (infraredLabelFlavor (α 0).1) (infraredLabelFlavor (α 1).1) else 0
  change ‖jetKernelOneStepAlternating f a (fun i => x i - anchor e)‖ ≤ _
  have hb : 0 ≤ B := (norm_nonneg (c 0 0)).trans (hB 0 0)
  have hf (α : Fin 2 → JetLeg) (y : Fin 2 → Pt) : ‖f α y‖ ≤ 2 * B := by
    unfold f
    split
    · norm_num [norm_mul]
      exact hB (infraredLabelFlavor (α 0).1) (infraredLabelFlavor (α 1).1)
    · simp only [norm_zero]
      positivity
  unfold jetKernelOneStepAlternating
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans
  have hn (π : Equiv.Perm (Fin 2)) : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
    simp [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
  simp only [norm_mul, hn, one_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun π _ => hf _ _)) (norm_nonneg _)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

end TiltedIsing.Impl.RG.Packet3

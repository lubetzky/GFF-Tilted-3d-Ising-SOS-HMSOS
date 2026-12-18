-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedModeGraphs
import all TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetCoefficient

/-! # Local vertices in ordered mode slots

The actual quartic endpoint and quadratic subtraction have fixed
ordered occurrence slots. Their only mode constraints are momentum
conservation and the common cutoff on each slot. The finite-volume
normalizations agree with the connected-loop weights of GMT20
Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem map_splitModeGen_phi {m : ℕ} (a : Fin m) (plus : Bool) :
    ExteriorAlgebra.map (splitModeGen m) (phi plus a) =
      ExteriorAlgebra.ι ℂ (if plus then whiteVector a else blackVector a) := by
  rw [phi, gen, ExteriorAlgebra.map_apply_ι, splitModeGen_phiIdx]

private theorem map_splitModeGen_quarticWord {m : ℕ} (a b c d : Fin m) :
    ExteriorAlgebra.map (splitModeGen m) (phi true a * phi false b * phi true c * phi false d) =
      ExteriorAlgebra.ιMulti ℂ 4 ![whiteVector a, blackVector b, whiteVector c, blackVector d] := by
  simp only [map_mul, map_splitModeGen_phi, ite_true, Bool.false_eq_true, ite_false,
    ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
  noncomm_ring

/-- The actual quartic endpoint on four ordered mode slots. Its
conservation equation and chirality assignments are explicit. -/
theorem map_splitModeGen_localQuartic_eq_orderedModes (c0 L : ℝ) :
    let M := irModes c0 L
    let a (n : M) (w : ℤˣ) := irEquiv c0 L (n,w)
    ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (localQuartic c0 L) =
      ((L : ℂ)^6)⁻¹ • ∑ n₁ : M, ∑ n₂ : M, ∑ n₃ : M, ∑ n₄ : M,
        if n₄.val = n₁.val - n₂.val + n₃.val then
          ExteriorAlgebra.ιMulti ℂ 4
            ![whiteVector (a n₁ 1), blackVector (a n₂ 1),
              whiteVector (a n₃ (-1)), blackVector (a n₄ (-1))]
        else 0 := by
  classical
  intro M a
  simp only [localQuartic, map_smul, map_sum]
  congr 1
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro n₁ _
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro n₂ _
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro n₃ _
  simp only [phiMode, dite_eq_left n₁.property, dite_eq_left n₂.property, dite_eq_left n₃.property]
  by_cases h : n₁.val - n₂.val + n₃.val ∈ M
  · let n₄ : M := ⟨n₁.val - n₂.val + n₃.val,h⟩
    rw [dite_eq_left h, Finset.sum_eq_single n₄]
    · rw [ite_eq_left (show n₄.val = n₁.val - n₂.val + n₃.val from rfl)]
      exact map_splitModeGen_quarticWord _ _ _ _
    · intro n _ hn
      exact ite_eq_right (fun he => hn (Subtype.ext he))
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  · rw [dite_eq_right (show n₁.val - n₂.val + n₃.val ∉ irModes c0 L from h),
      mul_zero, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro n _
    have hn : n.val ≠ n₁.val - n₂.val + n₃.val := by
      intro he
      apply h
      rw [← he]
      exact n.property
    exact ite_eq_right hn

/-- The actual quadratic subtraction on two ordered slots at the same
mode. Its reduced vertex factor is affine in that momentum. -/
theorem map_splitModeGen_localQuadratic_eq_orderedModes (c0 L : ℝ)
    (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) :
    let M := irModes c0 L
    let a (n : M) (w : ℤˣ) := irEquiv c0 L (n,w)
    ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (localQuadratic c0 L nu grad) =
      ((L : ℂ)^2)⁻¹ • ∑ n : M, ∑ w : ℤˣ,
        (nu w + ((adaptedMode L n.val).1 : ℂ)*(grad w).1 +
          ((adaptedMode L n.val).2 : ℂ)*(grad w).2) •
          ExteriorAlgebra.ιMulti ℂ 2 ![whiteVector (a n w),blackVector (a n w)] := by
  classical
  intro M a
  simp only [localQuadratic, map_smul, map_sum]
  congr 1
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro w _
  simp only [phiMode, dite_eq_left n.property, map_mul, map_splitModeGen_phi, ite_true,
    Bool.false_eq_true, ite_false, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
  rfl

end TiltedIsing.Impl.Reference.GMT20Parameters

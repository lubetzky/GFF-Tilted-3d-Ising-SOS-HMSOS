-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksGroupedShellDifferential
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedShellSum

import Mathlib.Tactic

/-! # Ordered child terms in the grouped production derivative -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem normalize_one {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

/-- The sole differentiated child of a canonical unary datum has no
sibling factor. Its value is the original signed self-contraction. -/
theorem groupedShellDifferentialCoefficient_self
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    {g dg : JetKernelOneStepPairingData p} {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (U W : JetKernelFiniteInputSpace p Q) (c : ℂ) (a : JetKernelOneStepCanonicalSelfIndex)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    groupedShellDifferentialCoefficient Q S dg U W c n α x (.inr (.inl a)) =
      c * signedCovarianceDatumCoefficient a.datum g dg Q.s cΓ
        (fun _ => U.val) (n + 2) α x +
        (JetKernel.oneStepCanonicalSelf g a W.val).value (n + 2) α x := by
  let cov := c * signedCovarianceDatumCoefficient a.datum g dg Q.s cΓ
    (fun _ => U.val) (n + 2) α x
  change cov + (∑ i : Fin 1, S.vertexNormalized Q a.datum 1
      (Function.update (fun _ => U) i W)).value (n + 2) α x = _
  rw [Fin.sum_univ_one, S.vertexNormalized_apply, normalize_one]
  have hu : Function.update (fun _ : Fin 1 => U) 0 W = fun _ => W := by
    funext i
    rw [Fin.eq_zero i, Function.update_self]
  rw [hu]
  simp only [JetKernel.oneStepCanonicalSelf, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
    inv_one, JetKernel.oneStep_smul_one]
  rfl

/-- Each branch has one signed replacement for every ordered child slot.
The same sibling factorial multiplies the base datum and every child
replacement. -/
theorem groupedShellDifferentialCoefficient_branch
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    {g dg : JetKernelOneStepPairingData p} {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (U W : JetKernelFiniteInputSpace p Q) (c : ℂ)
    (r : ℕ) (a : JetKernelOneStepColorDatum (r + 2))
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    groupedShellDifferentialCoefficient Q S dg U W c n α x (.inr (.inr ⟨r, a⟩)) =
      c * signedCovarianceDatumCoefficient a g dg Q.s cΓ (fun _ => U.val) (n + 2) α x +
        ∑ i : Fin (r + 2),
          ((JetKernel.oneStepColorContraction g (r + 2) a
            (Fin.insertNth i W.val (fun _ => U.val))).smul ((r + 2).factorial : ℂ)⁻¹).value
              (n + 2) α x := by
  let cov := c * signedCovarianceDatumCoefficient a g dg Q.s cΓ
    (fun _ => U.val) (n + 2) α x
  change cov + (∑ i : Fin (r + 2), S.vertexNormalized Q a 1
    (Function.update (fun _ => U) i W)).value (n + 2) α x = _
  apply congrArg (cov + ·)
  let L : JetKernel p →ₗ[ℂ] ℂ :=
    { toFun := fun K => K.value (n + 2) α x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change L (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (S.vertexNormalized Q a 1 (Function.update (fun _ => U) i W)).value (n + 2) α x = _
  rw [S.vertexNormalized_apply, normalize_one]
  have h : (fun j => (Function.update (fun _ => U) i W j).val) =
      Fin.insertNth i W.val (fun _ => U.val) := by
    apply Fin.eq_insertNth_iff.mpr
    constructor
    · simp only [Function.update_self]
    · funext j
      change (Function.update (fun _ => U) i W (i.succAbove j)).val = U.val
      rw [Function.update_of_ne (i.succAbove_ne j)]
  rw [h]

end TiltedIsing.Impl.RG.Packet3

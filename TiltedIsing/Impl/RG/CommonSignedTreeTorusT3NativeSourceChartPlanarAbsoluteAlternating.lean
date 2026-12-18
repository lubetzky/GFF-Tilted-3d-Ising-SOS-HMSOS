-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarLift
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingNorm

/-! # Absolute lift bounds with the original exterior projection -/

public section

namespace TiltedIsing.Impl.RG

/-- The absolute mass of the alternating contraction is bounded by the
average of the absolute masses on the permuted retained fibres. -/
theorem sourcedLift_absolute_alternating_le_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ}
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (a : Fin n → JetLeg) (x : Fin n → (ℤ × ℤ) ⧸ Γ)
    (h : ∀ π : Equiv.Perm (Fin n), Summable
      (fun y : Transfer.HmsosSampledShellPositionLifts Γ (x ∘ π) => ‖F (a ∘ π) y.val‖)) :
    let Y := Transfer.HmsosSampledShellPositionLifts Γ x
    Summable (fun y : Y => ‖jetKernelOneStepAlternating F a y.val‖) ∧
      (∑' y : Y, ‖jetKernelOneStepAlternating F a y.val‖) ≤
        (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
          ∑' y : Transfer.HmsosSampledShellPositionLifts Γ (x ∘ π), ‖F (a ∘ π) y.val‖ := by
  intro Y
  let c := (n.factorial : ℝ)⁻¹
  let P := Equiv.Perm (Fin n)
  let e := Transfer.hmsosSampledShell_positionLifts_perm Γ x
  let mass (π : P) (y : Y) := ‖F (a ∘ π) (e π y).val‖
  have hMass (π : P) : Summable (mass π) := (e π).summable_iff.mpr (h π)
  have hdom (y : Y) : ‖jetKernelOneStepAlternating F a y.val‖ ≤ c * ∑ π, mass π y := by
    unfold jetKernelOneStepAlternating
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
    apply Finset.sum_congr rfl
    intro π _
    rw [norm_mul, firstTree_unitSign_norm, one_mul]
    rfl
  have hsum : Summable (fun y : Y => c * ∑ π, mass π y) :=
    (summable_sum (s := Finset.univ) (fun π _ => hMass π)).mul_left c
  have hAlt := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  refine ⟨hAlt, (hAlt.tsum_le_tsum hdom hsum).trans_eq ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun π _ => hMass π)]
  apply congrArg (c * ·)
  exact Finset.sum_congr rfl fun π _ => (e π).tsum_eq (fun y => ‖F (a ∘ π) y.val‖)

end TiltedIsing.Impl.RG

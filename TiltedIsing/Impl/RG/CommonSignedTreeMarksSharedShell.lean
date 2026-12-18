-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePrimitiveReserve

import Mathlib.Tactic

/-! # Shared primitive shell constants for ordinary and marked rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Enlarging the two budgets preserves the same ordinary shell kernel
and the same Gram realization. This also applies to the shell-zero pairing. -/
noncomputable def enlargePlainShellBudgets {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (h₁ : c₁ ≤ c₁') (hΓ : cΓ ≤ cΓ') :
    JetKernelTreeShellControl g κ s c₁' cΓ' :=
  { S with
    line_pos := S.line_pos.trans_le h₁
    gram_pos := S.gram_pos.trans_le hΓ
    left_bound := fun l => (S.left_bound l).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right hΓ S.scale_pos.le)) (pow_nonneg S.scale_pos.le _))
    right_bound := fun l => (S.right_bound l).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right hΓ S.scale_pos.le)) (pow_nonneg S.scale_pos.le _))
    line_bound := fun l m => (S.line_bound l m).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
        (pow_nonneg S.scale_pos.le _)) S.scale_pos.le) }

/-- A larger displacement radius in the same shell budget preserves
both shifted line bounds and the Gram displacement on the original vectors. -/
noncomputable def SineBranchShellControl.enlargeRadius {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ M R : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ M) (hR : S.radius ≤ R) (hcap : R ≤ M * s) :
    {T : SineBranchShellControl g κ s c₁ cΓ M // T.radius = R} := by
  letI gramNorm := S.shell.normedGroup
  refine ⟨⟨S.shell, R, S.radius_nonneg.trans hR, hcap, ?_, ?_⟩, rfl⟩
  · refine ⟨fun l x y => (S.displacement.1 l x y).trans ?_,
      fun l x y => (S.displacement.2 l x y).trans ?_⟩ <;>
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (norm_nonneg _)) (norm_nonneg _)
  · intro l m a b
    let f (u : Option (Fin 2)) (l : JetLeg) := u.elim 1 (fun _ => S.radius) * s ^ l.2.order
    let g (u : Option (Fin 2)) (l : JetLeg) := u.elim 1 (fun _ => R) * s ^ l.2.order
    have h (u : Option (Fin 2)) (l : JetLeg) : 0 ≤ f u l ∧ f u l ≤ g u l := by
      cases u with
      | none => exact ⟨mul_nonneg zero_le_one (pow_nonneg S.shell.scale_pos.le _), le_rfl⟩
      | some u => exact ⟨mul_nonneg S.radius_nonneg (pow_nonneg S.shell.scale_pos.le _),
          mul_le_mul_of_nonneg_right hR (pow_nonneg S.shell.scale_pos.le _)⟩
    have hc : 0 ≤ c₁ / s := div_nonneg S.shell.line_pos.le S.shell.scale_pos.le
    refine ⟨(S.lines l m a b).1, (S.lines l m a b).2.trans ?_⟩
    change (c₁ / s) * f a l * f b m ≤ (c₁ / s) * g a l * g b m
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h a l).2 hc) (h b m).2 (h b m).1
      (mul_nonneg hc ((h a l).1.trans (h a l).2))

/-- The ordinary covariance and a relative marked direction can use
one positive radius, bounded by the same M times the shell scale. -/
theorem SineBranchShellControl.exists_sharedRadius {p : Fin 2 → ℝ × ℝ}
    {g dg : JetKernelOneStepPairingData p} {κ s c₁ cΓ M η : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ M)
    (T : SineBranchShellControl dg κ s (η * c₁) (η * cΓ) M) (hM : 1 ≤ M) :
    ∃ (S' : SineBranchShellControl g κ s c₁ cΓ M)
      (T' : SineBranchShellControl dg κ s (η * c₁) (η * cΓ) M),
      S'.radius = T'.radius ∧ 0 < S'.radius := by
  let R := max s (max S.radius T.radius)
  have hcap : R ≤ M * s := max_le (le_mul_of_one_le_left S.shell.scale_pos.le hM)
    (max_le S.radius_le T.radius_le)
  let S' := S.enlargeRadius ((le_max_left _ _).trans (le_max_right _ _)) hcap
  let T' := T.enlargeRadius ((le_max_right _ _).trans (le_max_right _ _)) hcap
  refine ⟨S'.val, T'.val, S'.property.trans T'.property.symm, ?_⟩
  rw [S'.property]
  exact S.shell.scale_pos.trans_le (le_max_left _ _)

end TiltedIsing.Impl.RG.Packet3

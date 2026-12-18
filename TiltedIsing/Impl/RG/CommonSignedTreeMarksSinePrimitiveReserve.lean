-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve

import Mathlib.Tactic

/-! # Primitive reserves for the marked sine-shell estimates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Enlarge the primitive budgets on the same shell pairing, leaving its
Gram vectors and displacement radius fixed. -/
noncomputable def SineBranchShellControl.enlargeBudgets {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ M c₁' cΓ' : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ M) (hc₁ : c₁ ≤ c₁') (hcΓ : cΓ ≤ cΓ') :
    SineBranchShellControl g κ s c₁' cΓ' M := by
  let T : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁' cΓ' :=
    { S.shell with
      line_pos := S.shell.line_pos.trans_le hc₁
      gram_pos := S.shell.gram_pos.trans_le hcΓ
      left_bound := fun l => (S.shell.left_bound l).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right hcΓ S.shell.scale_pos.le)) (pow_nonneg S.shell.scale_pos.le _))
      right_bound := fun l => (S.shell.right_bound l).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right hcΓ S.shell.scale_pos.le)) (pow_nonneg S.shell.scale_pos.le _))
      line_bound := fun l m => (S.shell.line_bound l m).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁ (pow_nonneg S.shell.scale_pos.le _))
          S.shell.scale_pos.le) }
  refine ⟨T, S.radius, S.radius_nonneg, S.radius_le, ?_, ?_⟩
  · exact S.displacement
  · intro l m a b
    have hs := S.shell.scale_pos.le
    have hfactor (u : Option (Fin 2)) : 0 ≤ u.elim (1 : ℝ) (fun _ => S.radius) := by
      cases u
      · exact zero_le_one
      · exact S.radius_nonneg
    refine ⟨(S.lines l m a b).1, (S.lines l m a b).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc₁ hs)
        (mul_nonneg (hfactor a) (pow_nonneg hs _))) (mul_nonneg (hfactor b) (pow_nonneg hs _))

/-- The radius for normalized slot factors can always be chosen positive
under the existing dimensionless budget (M). Take the maximum of the
given radius and the shell scale on the given Gram realization. -/
noncomputable def SineBranchShellControl.positiveRadius {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ M : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ M) (hM : 1 ≤ M) :
    {T : SineBranchShellControl g κ s c₁ cΓ M // 0 < T.radius} := by
  let R := max S.radius s
  have hR : 0 < R := S.shell.scale_pos.trans_le (le_max_right _ _)
  have hr : S.radius ≤ R := le_max_left _ _
  have hs := S.shell.scale_pos.le
  refine ⟨⟨S.shell, R, hR.le,
    max_le S.radius_le (le_mul_of_one_le_left hs hM), ?_, ?_⟩, hR⟩
  · letI gramNormedGroup := S.shell.normedGroup
    refine ⟨fun l x y => (S.displacement.1 l x y).trans ?_,
      fun l x y => (S.displacement.2 l x y).trans ?_⟩ <;>
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (norm_nonneg _)
  · intro l m a b
    have hfactor (u : Option (Fin 2)) :
        0 ≤ u.elim 1 (fun _ => S.radius) ∧
          u.elim 1 (fun _ => S.radius) ≤ u.elim 1 (fun _ => R) := by
      cases u
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨S.radius_nonneg, hr⟩
    refine ⟨(S.lines l m a b).1, (S.lines l m a b).2.trans ?_⟩
    have h (u : Option (Fin 2)) (l : JetLeg) :
        u.elim 1 (fun _ => S.radius) * s ^ l.2.order ≤
          u.elim 1 (fun _ => R) * s ^ l.2.order :=
      mul_le_mul_of_nonneg_right (hfactor u).2 (pow_nonneg hs _)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (h a l) (div_nonneg S.shell.line_pos.le hs))
      (h b m) (mul_nonneg (hfactor b).1 (pow_nonneg hs _))
      (mul_nonneg (div_nonneg S.shell.line_pos.le hs)
        (mul_nonneg ((hfactor a).1.trans (hfactor a).2) (pow_nonneg hs _)))

end TiltedIsing.Impl.RG.Packet3

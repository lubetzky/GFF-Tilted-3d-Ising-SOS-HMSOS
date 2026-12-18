-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PairedCofactorBirth

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SinePairingUnits
import Mathlib.Tactic

/-! # Uniform field-unit changes for the line cover -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A common upper bound on the incoming divisor norm controls every
paired covariance in the family. The line and Gram constants acquire
the same factor, and the complete signed displacement keeps its radius. -/
theorem KernelChart.item5ShellControl_rescale_of_norm_le (D : KernelChart) (j : ℕ)
    {g : JetKernelOneStepPairingData D.p} {κ c₁ cΓ M K : ℝ}
    (h : D.item5ShellControl j g κ c₁ cΓ M) (ζ : ℂ) (hK : 0 < K) (hζ : ‖ζ‖ ≤ K) :
    D.item5ShellControl j (rescalePairing g ζ) κ (K * c₁) (K * cΓ) M := by
  have plain {s : ℝ} (H : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ)) :
      Nonempty (JetKernelTreeShellControl (rescalePairing g ζ) κ s (K * c₁) (K * cΓ)) :=
    H.map fun S => rescalePairing_shellControl S ζ K hK hζ
  have displaced {s : ℝ} (H : Nonempty (SineBranchShellControl g κ s c₁ cΓ M)) :
      Nonempty (SineBranchShellControl (rescalePairing g ζ) κ s (K * c₁) (K * cΓ) M) := by
    obtain ⟨S⟩ := H
    let gramNorm := S.shell.normedGroup
    let gramInner := S.shell.innerSpace
    let T := rescalePairing_shellControl S.shell ζ K hK hζ
    let d : ℂ := (Real.sqrt K : ℝ)
    let e : ℂ := d⁻¹ * ζ
    refine ⟨⟨T, S.radius, S.radius_nonneg, S.radius_le, ?_, ?_⟩⟩
    · change (∀ (l : JetLeg) (x y : Pt), ‖d • S.shell.left (l, x) - d • S.shell.left (l, y)‖ ≤
          S.radius * ‖jetShellSite x - jetShellSite y‖ * ‖d • S.shell.left (l, y)‖) ∧
        ∀ (l : JetLeg) (x y : Pt), ‖e • S.shell.right (l, x) - e • S.shell.right (l, y)‖ ≤
          S.radius * ‖jetShellSite x - jetShellSite y‖ * ‖e • S.shell.right (l, y)‖
      constructor
      · intro l x y
        rw [← smul_sub, norm_smul, norm_smul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (S.displacement.1 l x y) (norm_nonneg d)
      · intro l x y
        rw [← smul_sub, norm_smul, norm_smul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (S.displacement.2 l x y) (norm_nonneg e)
    · intro l m a b
      simp only [item5_sineWickCovariance_rescalePairing, norm_mul, mul_assoc, tsum_mul_left]
      refine ⟨(S.lines l m a b).1.mul_left ‖ζ‖, ?_⟩
      have hLine := (S.lines l m a b).2
      let cap := (c₁ / s) * ((a.elim 1 (fun _ => S.radius)) * s ^ l.2.order) *
        ((b.elim 1 (fun _ => S.radius)) * s ^ m.2.order)
      have hcap : 0 ≤ cap := by
        unfold cap
        have ha : 0 ≤ a.elim 1 (fun _ => S.radius) := by cases a <;> simp [S.radius_nonneg]
        have hb : 0 ≤ b.elim 1 (fun _ => S.radius) := by cases b <;> simp [S.radius_nonneg]
        positivity [S.shell.scale_pos, S.shell.line_pos]
      exact ((mul_le_mul_of_nonneg_left hLine (norm_nonneg ζ)).trans
        (mul_le_mul_of_nonneg_right hζ hcap)).trans_eq (by ring)
  cases hLoc : D.loc with
  | taylor =>
    simp only [KernelChart.item5ShellControl, hLoc] at h ⊢
    exact plain h
  | sine =>
    cases j with
    | zero =>
      simp only [KernelChart.item5ShellControl, hLoc] at h ⊢
      exact plain h
    | succ j =>
      simp only [KernelChart.item5ShellControl, hLoc] at h ⊢
      exact displaced h

/-- Supply a shared paired-unit shell budget directly from the prescribed
old-unit pairing and the upper bound on its incoming ratio. -/
theorem Item5PrescribedExpansion.pairedShellControl_of_oldPair_and_ratio_bound
    {D : KernelChart} (X : Item5PrescribedExpansion D) (j : ℕ) {κ c₁ cΓ M K : ℝ}
    (hg : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hK : 0 < K) (hζ : ‖1 + (X.history j).2‖ ≤ K) :
    D.item5ShellControl j (X.toPrimitive.paired j) κ (K * c₁) (K * cΓ) M :=
  D.item5ShellControl_rescale_of_norm_le j hg (1 + (X.history j).2) hK hζ

end TiltedIsing.Impl.RG.Packet3

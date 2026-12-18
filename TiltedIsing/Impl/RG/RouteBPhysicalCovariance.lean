-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBOldUnitBounds

import Mathlib.Tactic

/-! # The physical and linear C.3 covariances at their own ratios -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem routeB_castPair_value {p q : Fin 2 → ℝ × ℝ}
    (h : p = q) (g : JetKernelOneStepPairingData p) (l m : JetLeg × Pt) :
    ((h ▸ g) : JetKernelOneStepPairingData q).value l m = g.value l m := by
  subst q
  rfl

private theorem routeB_castPair_control {p q : Fin 2 → ℝ × ℝ}
    (h : p = q) {g : JetKernelOneStepPairingData p} {κ s C Γ : ℝ}
    (S : JetKernelTreeShellControl g κ s C Γ) :
    Nonempty (JetKernelTreeShellControl ((h ▸ g) : JetKernelOneStepPairingData q) κ s C Γ) := by
  subst q
  exact ⟨S⟩

/-- Combine the signed curvature change at the native ratio and the signed
change of the linear reference ratio, then express the comparison in the
previous field units. The inputs identify the two runs' prepared tables
and give the uniform bounds for the actual physical multiplier. -/
theorem packet8RouteB_relativePairing_of_causalShells
    (D : AdaptedInfraredCutoffData) (K : KernelChart) (hK : K.loc = .taylor)
    (hs : K.shell = D.shell) (hp : K.p = D.shell.p)
    (X Y : Item5PrescribedExpansion K) (j : ℕ)
    {a κ C Γ M μ : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hμ : 0 < μ)
    (hS : ∀ z : ℂ, ‖z‖ ≤ a → SourceRGShellBounds D j κ C Γ
      (criticalComplexShells D (fun _ => z) true j))
    (hX : ‖(X.history j).2‖ ≤ a / 4) (hY : ‖(Y.history j).2‖ ≤ a / 4)
    (hXP : (X.toPrimitive.paired j) =
      hp.symm ▸ sourceRGShellPairing D (criticalComplexShells D
        (fun _ => (X.history j).2) true j))
    (hYP : (Y.toPrimitive.paired j) =
      hp.symm ▸ sourceRGShellPairing D (criticalComplexShells D
        (fun t => (Y.history t).2) false j))
    (hCurv : SourceRGShellBounds D j κ C Γ (fun w q => (μ : ℂ)⁻¹ *
      (criticalComplexShells D (fun t => (Y.history t).2) false j w q -
        criticalComplexShells D (fun _ => (Y.history j).2) true j w q))) :
    X.RelativePairing Y j κ C Γ M
      (2 * (μ + (8 / a) * ‖(Y.history j).2 - (X.history j).2‖) +
        4 * ‖(X.history j).2 - (Y.history j).2‖) := by
  let u := (X.history j).2
  let v := (Y.history j).2
  let s := infraredScale D.shell j
  let g := criticalComplexShells D (fun t => (Y.history t).2) false j
  let g₀ := criticalComplexShells D (fun _ => v) true j
  let P z := sourceRGShellPairing D (criticalComplexShells D (fun _ => z) true j)
  have h₀ := hS v (hY.trans (by linarith))
  obtain ⟨L₁, E₁⟩ := packet8RouteB_curvatureDifference_of_normalized hμ g g₀ h₀ hCurv
  obtain ⟨L₂, E₂⟩ := packet8RouteB_referenceRatioDifference_of_shellBounds D j ha ha₁ hS hX hY
  obtain ⟨S⟩ := (hS u (hX.trans (by linarith))).1.2
  have hXPv l m : (X.toPrimitive.paired j).value l m = (P u).value l m := by
    rw [hXP, routeB_castPair_value]
  have hYPv l m : (Y.toPrimitive.paired j).value l m = (sourceRGShellPairing D g).value l m := by
    rw [hYP, routeB_castPair_value]
  have hS' : Nonempty (JetKernelTreeShellControl (X.toPrimitive.paired j) κ
      (infraredScale K.shell j) C Γ) := by
    rw [hs, hXP]
    exact routeB_castPair_control hp.symm S
  obtain ⟨S'⟩ := hS'
  apply packet8RouteB_relativePairing_of_preparedDifference X Y hK j
    (hX.trans (by linarith)) (hY.trans (by linarith)) S'
  · intro sk l m A
    let W x := jetKernelOneStepLineWeight κ s x
    let B x := ‖(sourceRGShellPairing D g).value (l, x) (m, 0) -
      (P v).value (l, x) (m, 0)‖ * W x
    let R x := ‖(P v).value (l, x) (m, 0) - (P u).value (l, x) (m, 0)‖ * W x
    have hW (x : Pt) : 0 ≤ W x := by unfold W jetKernelOneStepLineWeight; positivity
    have hA (x : Pt) : A x ≤ B x + R x := by
      simp only [A, sk, hs, hXPv, hYPv, B, R, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (hW x)
      have h := norm_add_le
          ((sourceRGShellPairing D g).value (l, x) (m, 0) - (P v).value (l, x) (m, 0))
          ((P v).value (l, x) (m, 0) - (P u).value (l, x) (m, 0))
      rwa [sub_add_sub_cancel] at h
    have hB : Summable B := (L₁ l m).1
    have hR : Summable R := (L₂ l m).1
    have hAB := Summable.of_nonneg_of_le (fun x => by
      dsimp only [A, sk]
      rw [hs]
      exact mul_nonneg (norm_nonneg _) (hW x)) hA (hB.add hR)
    refine ⟨hAB, (hAB.tsum_le_tsum hA (hB.add hR)).trans ?_⟩
    rw [Summable.tsum_add hB hR]
    refine (add_le_add (L₁ l m).2 (L₂ l m).2).trans_eq ?_
    dsimp only [sk, s, u, v]
    rw [hs]
    ring
  · intro sk l m
    rw [hXPv, hYPv, show sk = s from congrArg (fun H => infraredScale H j) hs]
    have h := norm_add_le ((sourceRGShellPairing D g).value l m - (P v).value l m)
      ((P v).value l m - (P u).value l m)
    rw [sub_add_sub_cancel] at h
    exact h.trans ((add_le_add (E₁ l m) (E₂ l m)).trans_eq (by ring))

end TiltedIsing.Impl.RG.Packet3

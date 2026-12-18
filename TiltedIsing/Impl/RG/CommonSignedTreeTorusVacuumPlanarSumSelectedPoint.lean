-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartFourier
import Mathlib.Tactic

/-! # Uniform weighted point estimates on the selected shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped ContDiff

private theorem selectedShell_pairing_norm_eq
    (D : AdaptedInfraredCutoffData) (G : Fin 2 → ℝ × ℝ → ℂ)
    (hG : ∀ w, ContDiff ℝ ∞ (G w)) (hGc : ∀ w, HasCompactSupport (G w))
    (l m : JetLeg × (ℤ × ℤ))
    (h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1) :
    ‖(sourceRGShellPairing D G).value l m‖ =
      ‖shellMultiPartial (shellInverseFourierInterpolation (G (infraredLabelFlavor l.1.1)))
        (l.1.2.val 0 + m.1.2.val 0, l.1.2.val 1 + m.1.2.val 1)
        (rgIntegerDisplacement (l.2-m.2))‖ := by
  change ‖jetKernelOneStepShellPairing
    (jetShellMultiplierJets (fun w : Fin 2 => jetShellInverseDensity 1 (G w))) l m‖ = _
  unfold jetKernelOneStepShellPairing
  rw [ite_eq_left h]
  rw [jetShellMultiplierJets_eq_multiPartial G 1
    (infraredLabelFlavor l.1.1) (hG _) (hGc _) l.1.2 m.1.2 (l.2-m.2)]
  simp

/-- A uniform annular Gevrey budget controls the pointwise covariance
at the same engineering scale as its line and Gram estimates. -/
theorem vacuumPlanar_selectedPoint_of_rescaledJets
    (I A B : ℝ) (hI : 0 < I) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ Cpoint : ℝ, 0 < κ ∧ 0 < Cpoint ∧
      ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        ∀ l m : JetLeg × (ℤ × ℤ), ‖(sourceRGShellPairing D G).value l m‖ *
          jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2-m.2) ≤
          Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + m.1.2.order)) := by
  classical
  let R := 2 * max I 1
  have hR : 0 < R := by dsimp [R]; positivity
  let P := ((2 * Real.pi)^2)⁻¹
  let H := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hP : 0 < P := by dsimp [P]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  choose X c hX hc hdec using fun a : Fin 5 × Fin 5 =>
    shellRescaled_momentumPower_uniform_fourier_decay R A B hR hA hB a.1.val a.2.val
  let cmin := (Finset.univ : Finset (Fin 5 × Fin 5)).inf' Finset.univ_nonempty c
  have hcmin : 0 < cmin := (Finset.lt_inf'_iff _).mpr (fun a _ => hc a)
  let Xsum := 1 + ∑ a, X a
  have hXsum : 0 < Xsum := by
    dsimp [Xsum]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun a _ => (hX a).le)]
  refine ⟨cmin/H, P*Xsum, div_pos hcmin hH, mul_pos hP hXsum, ?_⟩
  intro D j G hinv hG hsupp hjets l m
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  by_cases ha : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
  · let a := l.1.2.val 0 + m.1.2.val 0
    let b := l.1.2.val 1 + m.1.2.val 1
    have hab : a + b = l.1.2.order + m.1.2.order := by
      simp [a,b,JetMultiIndex.order,Fin.sum_univ_two]
      omega
    have horder : a + b ≤ 4 := by
      rw [hab]
      exact Nat.add_le_add l.1.2.property m.1.2.property
    let i : Fin 5 × Fin 5 := (⟨a, by omega⟩, ⟨b, by omega⟩)
    let w := infraredLabelFlavor l.1.1
    let x := rgIntegerDisplacement (l.2-m.2)
    have hGc (w : Fin 2) := hasCompactSupport_of_support_adaptedAnnulus D j (hsupp w)
    have hrad : adaptedRescaledSupportRadius D ≤ R :=
      mul_le_mul_of_nonneg_left (max_le_max hinv le_rfl) (by norm_num)
    have hsup := (shellRescaledMultiplier_support_ball D j (hsupp w)).trans
      (Metric.closedBall_subset_closedBall hrad)
    have hf := hdec i _ (shellRescaledMultiplier_contDiff (hG w) s) hsup (hjets w)
    have he := infrared_scaledInverse_bound (hX i) (hc i) hf s hs (1+(a+b)) x
    rw [selectedShell_pairing_norm_eq D G hG hGc l m ha]
    change ‖shellMultiPartial (shellInverseFourierInterpolation (G w)) (a,b) x‖ * _ ≤ _
    rw [shellInverseFourierInterpolation_multiPartial_rescaled (hG w) (hGc w) s hs a b x, ← hab]
    have hXi : X i ≤ Xsum := (Finset.single_le_sum (fun a _ => (hX a).le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    have hci := div_le_div_of_nonneg_right (Finset.inf'_le c (Finset.mem_univ i)) hH.le
    have hdist : ‖x‖ ≤ momentumNorm x := momentumProductNorm_le x
    have hexp : Real.exp (-(c i / H) * Real.sqrt (s * momentumNorm x)) *
        jetKernelOneStepLineWeight (cmin/H) s (l.2-m.2) ≤ 1 := by
      rw [jetKernelOneStepLineWeight, ← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      have hr := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist hs.le)
      have hw := mul_le_mul hci hr (Real.sqrt_nonneg _) (div_nonneg (hc i).le hH.le)
      linarith
    calc
      _ ≤ (P * X i * s ^ (1 + (a+b)) *
          Real.exp (-(c i / H) * Real.sqrt (s * momentumNorm x))) *
            jetKernelOneStepLineWeight (cmin/H) s (l.2-m.2) :=
        mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
      _ ≤ P * X i * s ^ (1+(a+b)) := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (by positivity [hX i]) hexp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXi hP.le) (by positivity)
  · simp only [sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, ite_eq_right ha, norm_zero, zero_mul]
    positivity

end TiltedIsing.Impl.RG.Packet3


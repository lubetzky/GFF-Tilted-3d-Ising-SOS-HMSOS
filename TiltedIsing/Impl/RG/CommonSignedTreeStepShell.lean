-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStep
public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey

import Mathlib.Tactic

/-! # Primitive shell control supplied by one supported multiplier -/

public section

open scoped ContDiff

namespace TiltedIsing.Impl.RG.Packet3

/-- A positive chart scale stays positive at every finite regular depth. -/
theorem Data.scale_pos {E : Type} (D : Data E) (h₀ : 0 < D.s₀) (j : ℕ) :
    0 < D.scale j :=
  div_pos h₀ (pow_pos (by norm_num : (0 : ℝ) < 2) j)

/-- Uniform primitive line and Gram control on the common evaluator's
pairings follows from uniform momentum support and rescaled Gevrey jets.
The constants come from the adapted chart before the history is chosen. -/
theorem Data.shellControl_of_rescaledJets {E : Type} (D : Data E)
    (chart : AdaptedInfraredCutoffData) (hp : D.p = chart.shell.p)
    (hs₀ : D.s₀ = (chart.shell.dStar : ℝ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (domain : (j : ℕ) → Set (ConditionalRenormalizedTreesHistoryCoordinates j))
    (hsmooth : ∀ j h, h ∈ domain j → ∀ w, ContDiff ℝ ∞ (D.mult j h w))
    (hsupport : ∀ j h, h ∈ domain j → ∀ w,
      Function.support (D.mult j h w) ⊆ adaptedInfraredMomentumAnnulus chart j)
    (hjets : ∀ j h, h ∈ domain j → ∀ w,
      ShellRescaledGevreyJets (D.mult j h w) (D.scale j) A B) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ j h, h ∈ domain j →
        ∃ S : JetKernelTreeShellControl (D.pairing j h) κ (D.scale j) c₁ cΓ,
          S.HasDisplacementBound (2 * ‖jetAdaptedMomentumInverse chart‖ * D.scale j) := by
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hG⟩ :=
    sourceRGShellPairing_treeControlWithDisplacement_of_rescaledJets chart A B hA hB
  cases D with
  | mk p s₀ loc mult initial =>
    dsimp only at hp hs₀
    subst p
    subst s₀
    refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, fun j h hh => ?_⟩
    exact hG j (mult j h) (hsmooth j h hh) (hsupport j h hh) (hjets j h hh)

/-- Pointwise shell decay in every supported left and right jet slot.
The constants are fixed over the finite jet alphabet before the
history and the regular depth. -/
theorem Data.shellPointwise_of_rescaledJets {E : Type} (D : Data E)
    (chart : AdaptedInfraredCutoffData) (hs₀ : D.s₀ = (chart.shell.dStar : ℝ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (domain : (j : ℕ) → Set (ConditionalRenormalizedTreesHistoryCoordinates j))
    (hsmooth : ∀ j h, h ∈ domain j → ∀ w, ContDiff ℝ ∞ (D.mult j h w))
    (hsupport : ∀ j h, h ∈ domain j → ∀ w,
      Function.support (D.mult j h w) ⊆ adaptedInfraredMomentumAnnulus chart j)
    (hjets : ∀ j h, h ∈ domain j → ∀ w,
      ShellRescaledGevreyJets (D.mult j h w) (D.scale j) A B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j h, h ∈ domain j →
      ∀ (l m : JetLeg) (x y : ℤ × ℤ),
        ‖(D.pairing j h).value (l, x) (m, y)‖ ≤
          C * D.scale j ^ (1 + (l.2.order + m.2.order)) *
            Real.exp (-c * Real.sqrt (D.scale j * momentumNorm
              (rgIntegerDisplacement (x - y)))) := by
  classical
  let R := adaptedRescaledSupportRadius chart
  have hR : 0 < R := adaptedRescaledSupportRadius_pos chart
  choose C₀ c₀ hC₀ hc₀ hdec using fun i : Fin 5 × Fin 5 =>
    shellRescaled_momentumPower_uniform_fourier_decay R A B hR hA hB i.1.val i.2.val
  let Cmax := 1 + ∑ i : Fin 5 × Fin 5, C₀ i
  let cmin := Finset.univ.inf' Finset.univ_nonempty c₀
  have hCmax : 0 < Cmax := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hC₀ i).le)
    dsimp [Cmax]
    linarith
  have hcmin : 0 < cmin := by
    dsimp [cmin]
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hc₀ i
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let T : ℝ := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨N * Cmax, cmin / T, mul_pos hN hCmax, div_pos hcmin hT, ?_⟩
  intro j h hh l m x y
  let s := infraredScale chart.shell j
  have hs : 0 < s := by dsimp [s, infraredScale]; positivity [chart.shell.dStar.property]
  have hscale : D.scale j = s := by simp only [Data.scale, s, infraredScale, hs₀]
  rw [hscale]
  change ‖jetKernelOneStepShellPairing
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (D.mult j h w)))
    (l, x) (m, y)‖ ≤ _
  by_cases hactive : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1 = infraredLabelFlavor m.1
  · let w := infraredLabelFlavor l.1
    let a := l.2.val 0 + m.2.val 0
    let b := l.2.val 1 + m.2.val 1
    have hab : a + b = l.2.order + m.2.order := by
      simp only [a, b, JetMultiIndex.order, Fin.sum_univ_two]
      omega
    have hl : l.2.order ≤ 2 := l.2.property
    have hm : m.2.order ≤ 2 := m.2.property
    have hsize : a + b ≤ 4 := by rw [hab]; omega
    let i : Fin 5 × Fin 5 := (⟨a, by omega⟩, ⟨b, by omega⟩)
    have hG := hsmooth j h hh w
    have hS := hsupport j h hh w
    have hGc := hasCompactSupport_of_support_adaptedAnnulus chart j hS
    have hjet : ShellRescaledGevreyJets (D.mult j h w) s A B := by
      rw [← hscale]
      exact hjets j h hh w
    have hfourier := hdec i (shellRescaledMultiplier (D.mult j h w) s)
      (shellRescaledMultiplier_contDiff hG s) (shellRescaledMultiplier_support_ball chart j hS) hjet
    have hdecay := infrared_scaledInverse_bound (hC₀ i) (hc₀ i) hfourier s hs (1 + (a + b))
      (rgIntegerDisplacement (x - y))
    have hCi : C₀ i ≤ Cmax := by
      have hle := Finset.single_le_sum (f := C₀) (fun k _ => (hC₀ k).le) (Finset.mem_univ i)
      dsimp [Cmax]
      linarith
    have hci : cmin ≤ c₀ i := Finset.inf'_le c₀ (Finset.mem_univ i)
    have hrate : Real.exp (-(c₀ i / T) * Real.sqrt
        (s * momentumNorm (rgIntegerDisplacement (x - y)))) ≤
        Real.exp (-(cmin / T) * Real.sqrt
          (s * momentumNorm (rgIntegerDisplacement (x - y)))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (div_le_div_of_nonneg_right hci hT.le)) (Real.sqrt_nonneg _)
    rw [jetKernelOneStepShellPairing, ite_eq_left hactive]
    rw [jetShellMultiplierJets_eq_multiPartial (D.mult j h) 1 w hG hGc l.2 m.2 (x - y)]
    simp only [one_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
    rw [← hab, shellInverseFourierInterpolation_multiPartial_rescaled hG hGc s hs]
    refine hdecay.trans (mul_le_mul ?_ hrate (Real.exp_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCi hN.le) (pow_nonneg hs.le _)
  · simp only [jetKernelOneStepShellPairing, ite_eq_right hactive, norm_zero]
    positivity

end TiltedIsing.Impl.RG.Packet3


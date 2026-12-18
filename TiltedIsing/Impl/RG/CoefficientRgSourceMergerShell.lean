-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import Mathlib.Tactic

/-! # Uniform pointwise bounds for weighted merger lines -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ContDiff

private theorem sourceMerger_spatialDerivative_bound
    (R A B : ℝ) (hR : 0 < R) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℝ, 0 < s →
      ∀ g : ℝ × ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        Function.support (shellRescaledMultiplier g s) ⊆ Metric.closedBall (0 : ℝ × ℝ) R →
        ShellRescaledGevreyJets g s A B →
        ∀ a b : ℕ, a + b ≤ 4 → ∀ x : ℝ × ℝ,
          ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) x‖ ≤
            C * s ^ (1 + (a + b)) * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  choose C₀ c₀ hC₀ hc₀ hdec using fun i : Fin 5 × Fin 5 =>
    shellRescaled_momentumPower_uniform_fourier_decay R A B hR hA hB i.1.val i.2.val
  let Cmax := ∑ i : Fin 5 × Fin 5, C₀ i
  let cmin := Finset.univ.inf' Finset.univ_nonempty c₀
  let N := ((2 * Real.pi) ^ 2)⁻¹
  let K := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hCmax (i : Fin 5 × Fin 5) : C₀ i ≤ Cmax :=
    Finset.single_le_sum (fun k _ => (hC₀ k).le) (Finset.mem_univ i)
  have hcmin : 0 < cmin := by
    dsimp [cmin]
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hc₀ i
  have hN : 0 < N := by dsimp [N]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨N * Cmax, cmin / K, mul_pos hN ((hC₀ (0, 0)).trans_le (hCmax _)),
    div_pos hcmin hK, ?_⟩
  intro s hs g hg hgc hsupp hjets a b hab x
  let i : Fin 5 × Fin 5 := (⟨a, by omega⟩, ⟨b, by omega⟩)
  have hfourier := hdec i (shellRescaledMultiplier g s)
    (shellRescaledMultiplier_contDiff hg s) hsupp hjets
  rw [shellInverseFourierInterpolation_multiPartial_rescaled hg hgc s hs a b x]
  refine (infrared_scaledInverse_bound (hC₀ i) (hc₀ i) hfourier s hs (1 + (a + b)) x).trans ?_
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCmax i) hN.le)
      (pow_nonneg hs.le _)
  · apply Real.exp_le_exp.mpr
    have hci : cmin ≤ c₀ i := Finset.inf'_le c₀ (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right hci hK.le))
      (Real.sqrt_nonneg _)
  · exact Real.exp_nonneg _
  · exact mul_nonneg (mul_nonneg hN.le ((hC₀ i).le.trans (hCmax i))) (pow_nonneg hs.le _)

/-- From common rescaled Gevrey and inverse-chart bounds, the physical
shell pairing has a common weighted pointwise bound with a factor of the shell
scale for each derivative. The constants precede the chart, histories,
labels and positions. This is the row used when a second source
anchor at a merger is held fixed (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGShellPairing_mergerPointwise_of_rescaledJets
    (I A B : ℝ) (hI : 0 < I) (hA : 0 < A) (hB : 0 < B) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        ∀ l m : JetLeg × (ℤ × ℤ),
          ‖(sourceRGShellPairing D G).value l m‖ *
            jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - m.2) ≤
            C * (infraredScale D.shell j) ^ (1 + (l.1.2.order + m.1.2.order)) := by
  let R := 2 * max I 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨C, c, hC, hc, hbound⟩ := sourceMerger_spatialDerivative_bound R A B hR hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro D j G hD hg hsup hjets l m
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  let x := l.2 - m.2
  let a := l.1.2.val 0 + m.1.2.val 0
  let b := l.1.2.val 1 + m.1.2.val 1
  have hab : a + b ≤ 4 := by
    have hl := l.1.2.property
    have hm := m.1.2.property
    simp only [Fin.sum_univ_two] at hl hm
    dsimp [a, b]
    omega
  by_cases hactive : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
  · let w := infraredLabelFlavor l.1.1
    have hgc := hasCompactSupport_of_support_adaptedAnnulus D j (hsup w)
    have hrad : adaptedRescaledSupportRadius D ≤ R :=
      mul_le_mul_of_nonneg_left (max_le_max hD le_rfl) (by norm_num)
    have hsupport := (shellRescaledMultiplier_support_ball D j (hsup w)).trans
      (Metric.closedBall_subset_closedBall hrad)
    have hpair : (sourceRGShellPairing D G).value l m = (-1 : ℂ) ^ m.1.2.order *
        shellMultiPartial (shellInverseFourierInterpolation (G w)) (a, b) (x.1, x.2) := by
      change jetKernelOneStepShellPairing (jetShellMultiplierJets
        (fun v : Fin 2 => jetShellInverseDensity 1 (G v))) l m = _
      simp only [jetKernelOneStepShellPairing, hactive.1, hactive.2.1,
        hactive.2.2, and_self, ite_true]
      rw [← hactive.2.2, jetShellMultiplierJets_eq_multiPartial G 1 w (hg w) hgc l.1.2 m.1.2 x]
      simp only [one_mul, rgIntegerDisplacement]
      rfl
    rw [hpair, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hsp := hbound s hs (G w) (hg w) hgc hsupport (hjets w) a b hab (x.1, x.2)
    have hspace : Real.exp (-c * Real.sqrt (s * momentumNorm (x.1, x.2))) *
        jetKernelOneStepLineWeight c s x ≤ 1 := by
      unfold jetKernelOneStepLineWeight
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hnorm : ‖rgIntegerDisplacement x‖ ≤ momentumNorm (x.1, x.2) := by
        simpa [rgIntegerDisplacement] using momentumProductNorm_le (x.1, x.2)
      have hh := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnorm hs.le)) hc.le
      linarith
    calc
      _ ≤ (C * s ^ (1 + (a + b)) * Real.exp (-c * Real.sqrt (s * momentumNorm (x.1, x.2)))) *
          jetKernelOneStepLineWeight c s x :=
        mul_le_mul_of_nonneg_right hsp (Real.exp_nonneg _)
      _ ≤ C * s ^ (1 + (a + b)) := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hspace
      _ = C * s ^ (1 + (l.1.2.order + m.1.2.order)) := by
        congr 2
        simp only [a, b, JetMultiIndex.order, Fin.sum_univ_two]
        omega
  · change ‖jetKernelOneStepShellPairing (jetShellMultiplierJets
      (fun v : Fin 2 => jetShellInverseDensity 1 (G v))) l m‖ * _ ≤ _
    simp only [jetKernelOneStepShellPairing, ite_eq_right hactive, norm_zero, zero_mul]
    exact mul_nonneg hC.le (pow_nonneg hs.le _)

end TiltedIsing.Impl.RG

end

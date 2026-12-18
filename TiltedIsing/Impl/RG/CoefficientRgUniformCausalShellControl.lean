-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import Mathlib.Tactic

/-! # Common line and Gram constants for moving causal shells -/

public section

open MeasureTheory
open scoped ContDiff Topology FourierTransform

namespace TiltedIsing.Impl.RG

/-- Spatial estimates through derivative order four, with constants uniform
over every positive scale bounded by `S` and every multiplier with rescaled support in
 the ball of radius `R` and with the given
rescaled factorial-square jets (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem coefficientRgShellMultiplier_spatial_of_rescaledSupport
    (R S A B : ℝ) (hR : 0 < R) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℝ, 0 < s → s ≤ S →
      ∀ g : ℝ × ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      Function.support (shellRescaledMultiplier g s) ⊆ Metric.closedBall (0 : ℝ × ℝ) R →
      ShellRescaledGevreyJets g s A B →
      ∀ a b : ℕ, a + b ≤ 4 →
        Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
            (s * momentumNorm (x.1, x.2))) *
          ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) (x.1, x.2)‖) ∧
        infraredWeightedL1 s c
            (fun x : ℤ × ℤ =>
              shellMultiPartial (shellInverseFourierInterpolation g) (a, b) (x.1, x.2)) ≤
          C * s ^ (a + b) / s := by
  classical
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
    intro i _
    exact hc₀ i
  have hci (i : Fin 5 × Fin 5) : cmin ≤ c₀ i :=
    Finset.inf'_le c₀ (Finset.mem_univ i)
  have hCi (i : Fin 5 × Fin 5) : C₀ i ≤ Cmax := by
    have h := Finset.single_le_sum (f := C₀) (fun k _ => (hC₀ k).le) (Finset.mem_univ i)
    dsimp [Cmax]
    linarith
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  let Bc : ℝ := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hBc : 0 < Bc := Real.sqrt_pos.mpr (by positivity)
  let c' := cmin / Bc
  have hc' : 0 < c' := div_pos hcmin hBc
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c' S hc' hS
  refine ⟨K * (N * Cmax), c', by positivity, hc', ?_⟩
  intro s hs hsS g hg hgc hsupp hjets a b hab
  let i : Fin 5 × Fin 5 := (⟨a, by omega⟩, ⟨b, by omega⟩)
  have hfourier := hdec i (shellRescaledMultiplier g s)
    (shellRescaledMultiplier_contDiff hg s) hsupp
    hjets
  have hpoint (x : ℝ × ℝ) :
      ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) x‖ ≤
        (N * Cmax) * s ^ (1 + (a + b)) *
          Real.exp (-c' * Real.sqrt (s * momentumNorm x)) := by
    rw [shellInverseFourierInterpolation_multiPartial_rescaled hg hgc s hs a b x]
    have h := infrared_scaledInverse_bound (hC₀ i) (hc₀ i) hfourier s hs (1 + (a + b)) x
    have hrate : Real.exp (-(c₀ i / Real.sqrt (2 * Real.pi * Real.sqrt 2)) *
          Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-c' * Real.sqrt (s * momentumNorm x)) := by
      apply Real.exp_le_exp.mpr
      have hroot := Real.sqrt_nonneg (s * momentumNorm x)
      have hdiv : c' ≤ c₀ i / Bc := div_le_div_of_nonneg_right (hci i) hBc.le
      have : c' * Real.sqrt (s * momentumNorm x) ≤
          c₀ i / Bc * Real.sqrt (s * momentumNorm x) :=
        mul_le_mul_of_nonneg_right hdiv hroot
      dsimp [Bc] at this
      linarith
    calc
      _ ≤ (((2 * Real.pi) ^ 2)⁻¹ * C₀ i) * s ^ (1 + (a + b)) *
          Real.exp (-(c₀ i / Real.sqrt (2 * Real.pi * Real.sqrt 2)) *
            Real.sqrt (s * momentumNorm x)) := h
      _ ≤ (N * Cmax) * s ^ (1 + (a + b)) *
          Real.exp (-c' * Real.sqrt (s * momentumNorm x)) := by
        apply mul_le_mul _ hrate (Real.exp_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs.le _)
        exact mul_le_mul_of_nonneg_left (hCi i) hN.le
  have hlat := hw s ((N * Cmax) * s ^ (1 + (a + b))) hs hsS (by positivity)
    (fun x : ℤ × ℤ =>
      shellMultiPartial (shellInverseFourierInterpolation g) (a, b) (x.1, x.2))
    (fun x => hpoint (x.1, x.2))
  refine ⟨hlat.1, ?_⟩
  have hpow : s ^ (1 + (a + b)) = s * s ^ (a + b) := by rw [pow_add]; simp
  calc
    _ ≤ K * ((N * Cmax) * s ^ (1 + (a + b))) / s ^ 2 := hlat.2
    _ = K * (N * Cmax) * s ^ (a + b) / s := by
      rw [hpow]
      field_simp

/-- Uniform rescaled Gevrey jets and a uniform inverse chart give the same
tree-shell constants throughout a moving chart. The bounding radius, scale
and jet constants precede the chart point (Lemma 5.18 [`lem:infrared-covariance`]; Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem coefficientRgShellPairing_uniform_of_rescaledJets
    (I S A B : ℝ) (hI : 0 < I) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        ‖D.A.symm.toContinuousLinearMap‖ ≤ I → infraredScale D.shell j ≤ S →
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D G) κ
          (infraredScale D.shell j) c₁ cΓ) := by
  let R := 2 * max I 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨C, c, hC, hc, hspatial⟩ :=
    coefficientRgShellMultiplier_spatial_of_rescaledSupport R S A B hR hS hA hB
  let mass := A * ((volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal + 1)
  let K := 4 * I + 1
  have hmass : 0 < mass := by dsimp [mass]; positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨c / 2, C, ((2 * Real.pi) ^ 2)⁻¹ * mass * K ^ 4, by positivity, hC,
    by positivity, ?_⟩
  intro D j G hn hsS hG hsupp hjets
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hGc (w : Fin 2) : HasCompactSupport (G w) :=
    hasCompactSupport_of_support_adaptedAnnulus D j (hsupp w)
  have hzero (w : Fin 2) (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
      G w q = 0 :=
    Function.notMem_support.mp (fun h => hq (hsupp w h))
  have hrad : adaptedRescaledSupportRadius D ≤ R := by
    exact mul_le_mul_of_nonneg_left (max_le_max hn le_rfl) (by norm_num)
  have hsup (w : Fin 2) :
      Function.support (shellRescaledMultiplier (G w) s) ⊆ Metric.closedBall 0 R :=
    (shellRescaledMultiplier_support_ball D j (hsupp w)).trans
      (Metric.closedBall_subset_closedBall hrad)
  have hmassG (w : Fin 2) : ∫ q, ‖G w q‖ ≤ mass * s := by
    rw [shellRescaledMultiplier_integral_norm (G w) s hs]
    have hb := infraredDirectionalJet_integral_le (shellRescaledMultiplier_contDiff (hG w) s)
      (1, 0) 0 (isCompact_closedBall (0 : ℝ × ℝ) R) (hsup w) A hA.le (fun q => by
        simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
          shellPartialYIterate] using hjets w q 0 0)
    change (∫ q, ‖shellRescaledMultiplier (G w) s q‖) ≤
      A * (volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal at hb
    rw [mul_comm mass s]
    apply mul_le_mul_of_nonneg_left (hb.trans ?_) hs.le
    dsimp [mass]
    exact mul_le_mul_of_nonneg_left (by linarith) hA.le
  have hline := sourceRGShellPairing_lineControl_of_spatial D j G hG hGc C c hC.le hc
    (fun w => hspatial s hs hsS (G w) (hG w) (hGc w) (hsup w) (hjets w))
  refine sourceRGShellPairing_treeControl_of_massLine D j G
    (fun w => (hG w).continuous) hGc hzero mass K (c / 2) C hmass hK
    (by positivity) hC ?_ hmassG hline
  have h := (jetAdaptedMomentumInverse_norm_le D).trans
    (mul_le_mul_of_nonneg_left hn (by norm_num))
  dsimp [K]
  linarith

end TiltedIsing.Impl.RG

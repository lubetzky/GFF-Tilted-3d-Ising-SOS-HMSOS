-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import Mathlib.Tactic

/-! # Shell constants for a family of adapted charts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped ContDiff Topology

private theorem lastMode_shellSpatial_of_commonJets
    (R S A B : ℝ) (hR : 0 < R) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (s : ℝ), 0 < s → s ≤ S → ∀ (g : ℝ × ℝ → ℂ), ContDiff ℝ ∞ g →
      HasCompactSupport g →
      Function.support (shellRescaledMultiplier g s) ⊆ Metric.closedBall 0 R →
      ShellRescaledGevreyJets g s A B →
      ∀ a b : ℕ, a + b ≤ 4 →
        Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
            (s * momentumNorm (x.1, x.2))) *
          ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) (x.1, x.2)‖) ∧
        infraredWeightedL1 (s) c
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

/-- Uniform inverse-chart and outer-scale bounds suffice to choose the same
planar Gram and spatial line constants from common rescaled Gevrey jets
(the proof of Lemma 5.18 [`lem:infrared-covariance`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sourceShellBounds_of_commonJets
    (I S A B : ℝ) (hI : 1 ≤ I) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
      ‖jetAdaptedMomentumInverse D‖ ≤ I →
      D.shell.dStar.1 ≤ S →
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        SourceRGShellBounds D j κ c₁ cΓ G := by
  let R := 2 * I
  obtain ⟨C, c, hC, hc, hspatial⟩ := lastMode_shellSpatial_of_commonJets R S A B
    (mul_pos (by norm_num) (zero_lt_one.trans_le hI)) hS hA hB
  let Bm := A * ((volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal + 1)
  have hBm : 0 < Bm := by dsimp [Bm]; positivity
  let K := 2 * I + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨c / 2, C, ((2 * Real.pi) ^ 2)⁻¹ * Bm * K ^ 4, by positivity, hC,
    by positivity, ?_⟩
  intro D hInv hDI hDS j G hG hsupp hjets
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hGc (w : Fin 2) : HasCompactSupport (G w) :=
    hasCompactSupport_of_support_adaptedAnnulus D j (hsupp w)
  have hzero (w : Fin 2) (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
      G w q = 0 :=
    Function.notMem_support.mp (fun h => hq (hsupp w h))
  have hrad : adaptedRescaledSupportRadius D ≤ R := by
    change 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 ≤ 2 * I
    exact mul_le_mul_of_nonneg_left (max_le hInv hI) (by norm_num)
  have hsup (w : Fin 2) :
      Function.support (shellRescaledMultiplier (G w) s) ⊆ Metric.closedBall 0 R :=
    (shellRescaledMultiplier_support_ball D j (hsupp w)).trans (Metric.closedBall_subset_closedBall hrad)
  have hmass (w : Fin 2) : ∫ q, ‖G w q‖ ≤ Bm * s := by
    rw [shellRescaledMultiplier_integral_norm (G w) s hs]
    have hsm := shellRescaledMultiplier_contDiff (hG w) s
    have hbound := infraredDirectionalJet_integral_le hsm (1, 0) 0
      (isCompact_closedBall (0 : ℝ × ℝ) R) (hsup w) A hA.le (fun q => by
        simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
          shellPartialYIterate] using hjets w q 0 0)
    change (∫ q, ‖shellRescaledMultiplier (G w) s q‖) ≤
      A * (volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal at hbound
    calc
      s * ∫ q, ‖shellRescaledMultiplier (G w) s q‖ ≤
          s * (A * (volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal) :=
        mul_le_mul_of_nonneg_left hbound hs.le
      _ ≤ s * Bm := by
        apply mul_le_mul_of_nonneg_left _ hs.le
        dsimp [Bm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hA.le
      _ = Bm * s := by ring
  have hline := sourceRGShellPairing_lineControl_of_spatial D j G hG hGc C c hC.le hc
    (fun w a b hab => hspatial s hs ((infraredScale_le_dStar D.shell j).trans hDS)
      (G w) (hG w) (hGc w) (hsup w) (hjets w) a b hab)
  have hKinv : 2 * ‖jetAdaptedMomentumInverse D‖ + 1 ≤ K := by
    dsimp [K]
    linarith
  have htree := sourceRGShellPairing_treeControl_of_massLine D j G
    (fun w => (hG w).continuous) hGc hzero Bm K (c / 2) C hBm hK
    (div_pos hc (by norm_num)).le hC hKinv hmass hline
  exact ⟨⟨hsupp, htree⟩, fun w => contDiff_infty.mp (hG w)⟩

end TiltedIsing.Impl.Transfer

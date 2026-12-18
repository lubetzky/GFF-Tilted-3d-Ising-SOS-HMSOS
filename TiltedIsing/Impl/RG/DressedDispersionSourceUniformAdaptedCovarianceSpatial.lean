-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformAdaptedSpatial
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffEstimates

import Mathlib.Tactic

/-! # Family-uniform spatial and Gram estimates for adapted covariances

This module collects the fixed-order estimates of the adapted covariance into constants that
are uniform over the parameter, shell scale, flavor, and mixed derivatives of the given order
(Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Topology FourierTransform InnerProductSpace

namespace TiltedIsing.Impl.RG

/-- The source spatial and weighted-lattice covariance estimates through order `m`, uniformly
over the moving dressed family. -/
@[expose] def DressedFamilyAdaptedCovarianceSpatialEstimates
    (F : DressedDispersionSourceFamilySmall) (m : ℕ) (C c : ℝ) : Prop :=
  ∀ a b : ℕ, a + b = m → ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor,
    (∀ x, ‖shellMultiPartial
      (adaptedInfraredShellCovarianceInterpolation (F.adaptedShellData y) j flavor)
      (a, b) x‖ ≤ C * infraredScale (F.adaptedShellData y).shell j ^ (1 + m) *
        Real.exp (-c * Real.sqrt
          (infraredScale (F.adaptedShellData y).shell j * momentumNorm x))) ∧
    (let g := fun x : ℤ × ℤ => shellMultiPartial
      (adaptedInfraredShellCovarianceInterpolation (F.adaptedShellData y) j flavor)
      (a, b) (x.1, x.2)
     Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
       (infraredScale (F.adaptedShellData y).shell j * momentumNorm (x.1, x.2))) * ‖g x‖) ∧
     infraredWeightedL1 (infraredScale (F.adaptedShellData y).shell j) c g ≤
       C * infraredScale (F.adaptedShellData y).shell j ^ m /
         infraredScale (F.adaptedShellData y).shell j)

/-- All mixed spatial derivatives of the adapted covariance have common stretched-exponential
pointwise and weighted lattice bounds at each fixed order. -/
theorem DressedDispersionSourceFamilySmall.adaptedCovariance_uniform_spatial_order
    (F : DressedDispersionSourceFamilySmall) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ DressedFamilyAdaptedCovarianceSpatialEstimates F m C c := by
  classical
  choose A c hA hc hb using fun i : Fin (m + 1) =>
    F.adaptedCovariance_uniform_bound_multiPartial i.val (m - i.val)
  let C₀ := 1 + ∑ i : Fin (m + 1), A i
  let c₀ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m + 1) => c i)
  have hC₀ : 0 < C₀ := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hA i).le)
    dsimp [C₀]
    linarith
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hc i
  have hci (i : Fin (m + 1)) : c₀ ≤ c i :=
    Finset.inf'_le (fun i : Fin (m + 1) => c i) (Finset.mem_univ i)
  have hAi (i : Fin (m + 1)) : A i ≤ C₀ := by
    have h := Finset.single_le_sum (f := fun i : Fin (m + 1) => A i)
      (fun i _ => (hA i).le) (Finset.mem_univ i)
    dsimp [C₀]
    linarith
  let S := F.adaptedShellScale.1
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c₀ S hc₀
    F.adaptedShellScale.property
  let C := (K + 1) * C₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro a b hab y j flavor
  let i : Fin (m + 1) := ⟨a, by omega⟩
  have hindex : m - i.val = b := by dsimp [i]; omega
  let D := F.adaptedShellData y
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsS : s ≤ S := by
    dsimp [s, S]
    exact infraredScale_le_dStar D.shell j
  have hdecay (x : ℝ × ℝ) :
      ‖shellMultiPartial (adaptedInfraredShellCovarianceInterpolation D j flavor)
        (a, b) x‖ ≤ C₀ * s ^ (1 + m) *
          Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
    have h' := hb i y j flavor x
    have hab' : i.val + b = m := by dsimp [i]; omega
    have h'' :
        ‖shellMultiPartial (adaptedInfraredShellCovarianceInterpolation D j flavor)
          (a, b) x‖ ≤ A i * s ^ (1 + m) *
            Real.exp (-c i * Real.sqrt (s * momentumNorm x)) := by
      simpa [i, D, hindex, hab, hab'] using h'
    have hrate : Real.exp (-c i * Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
      apply Real.exp_le_exp.mpr
      have hr := Real.sqrt_nonneg (s * momentumNorm x)
      have hcdiff : 0 ≤ c i - c₀ := sub_nonneg.mpr (hci i)
      nlinarith [mul_nonneg hcdiff hr]
    calc
      _ ≤ A i * s ^ (1 + m) * Real.exp (-c i * Real.sqrt (s * momentumNorm x)) := h''
      _ ≤ A i * s ^ (1 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
        exact mul_le_mul_of_nonneg_left hrate
          (mul_nonneg (hA i).le (pow_nonneg hs.le _))
      _ ≤ C₀ * s ^ (1 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hAi i) (pow_nonneg hs.le _))
          (Real.exp_nonneg _)
  let g : ℤ × ℤ → ℂ := fun x => shellMultiPartial
    (adaptedInfraredShellCovarianceInterpolation D j flavor) (a, b) (x.1, x.2)
  have hdecayLattice (x : ℤ × ℤ) :
      ‖g x‖ ≤ C₀ * s ^ (1 + m) *
        Real.exp (-c₀ * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
    change ‖shellMultiPartial (adaptedInfraredShellCovarianceInterpolation D j flavor)
      (a, b) (x.1, x.2)‖ ≤ _
    exact hdecay (x.1, x.2)
  have hweighted := hw s (C₀ * s ^ (1 + m)) hs hsS (by positivity) g hdecayLattice
  have hpow : s ^ (1 + m) = s * s ^ m := by rw [pow_add]; simp
  refine ⟨?_, ?_⟩
  · intro x
    have h := hdecay x
    have hfactor : C₀ ≤ (K + 1) * C₀ := by nlinarith [hK, hC₀]
    calc
      _ ≤ C₀ * (s ^ (1 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x))) := by
        simpa [mul_assoc] using h
      _ ≤ ((K + 1) * C₀) *
          (s ^ (1 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x))) :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = _ := by ring
  · have hsum : Summable (fun x : ℤ × ℤ => Real.exp
        ((c₀ / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖) := hweighted.1
    have hL1 : infraredWeightedL1 s c₀ g ≤ K * C₀ * s ^ m / s := by
      calc
        _ ≤ K * (C₀ * s ^ (1 + m)) / s ^ 2 := hweighted.2
        _ = K * C₀ * s ^ m / s := by rw [hpow]; field_simp [ne_of_gt hs]
    have hL1' : infraredWeightedL1 s c₀ g ≤ (K + 1) * C₀ * s ^ m / s := by
      calc
        _ ≤ K * C₀ * s ^ m / s := hL1
        _ = K * (C₀ * s ^ m / s) := by ring
        _ ≤ (K + 1) * (C₀ * s ^ m / s) := by
          gcongr
          linarith [hK]
        _ = (K + 1) * C₀ * s ^ m / s := by ring
    exact ⟨by simpa [g, s] using hsum, by simpa [g, s, C] using hL1'⟩

/-- The family adapted covariance has a common annular Gram bound of size `√s_j`. -/
theorem DressedDispersionSourceFamilySmall.adaptedCovariance_uniform_gram
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor,
      HasAdaptedInfraredGramRepresentation (F.adaptedShellData y) j
        (adaptedInfraredShellCovariance (F.adaptedShellData y) j flavor)
        (C * Real.sqrt (infraredScale (F.adaptedShellData y).shell j)) := by
  obtain ⟨A, B, hA, hB, hjet⟩ := F.adaptedRescaledShellMultiplier_uniform_jets
  let R := F.adaptedMultiplierSupportRadius
  let K := Metric.closedBall (0 : ℝ × ℝ) R
  let B₀ := A * ((volume K).toReal + 1)
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hmass : ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor,
      ∫ q, ‖adaptedRescaledShellMultiplier (F.adaptedShellData y) j flavor q‖ ≤ B₀ := by
    intro y j flavor
    let D := F.adaptedShellData y
    have hsm : ContDiff ℝ ∞ (adaptedRescaledShellMultiplier D j flavor) :=
      adaptedRescaledShellMultiplier_contDiff D j flavor
    have hsup : Function.support (adaptedRescaledShellMultiplier D j flavor) ⊆ K := by
      simpa [K, R] using F.adaptedRescaledShellMultiplier_common_support y j flavor
    have hbound := infraredDirectionalJet_integral_le hsm (1, 0) 0
      (isCompact_closedBall (0 : ℝ × ℝ) R) hsup A hA.le (fun q => by
        simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
          shellPartialYIterate] using hjet y j flavor q 0 0)
    change (∫ q, ‖adaptedRescaledShellMultiplier D j flavor q‖) ≤
      A * (volume K).toReal at hbound
    dsimp [B₀]
    calc
      _ ≤ A * (volume K).toReal := hbound
      _ ≤ A * ((volume K).toReal + 1) := by
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by norm_num)) hA.le
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let C := Real.sqrt (N * B₀)
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; exact Real.sqrt_pos.mpr (mul_pos hN hB₀)
  refine ⟨C, hC, ?_⟩
  intro y j flavor
  let D := F.adaptedShellData y
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hactual : ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q‖ ≤ B₀ * s := by
    rw [adaptedInfraredShellMultiplier_integral_norm_rescale]
    calc
      _ ≤ s * B₀ := mul_le_mul_of_nonneg_left (hmass y j flavor) hs.le
      _ = B₀ * s := by ring
  have hm : Integrable (adaptedInfraredShellMultiplier D j flavor) :=
    (adaptedInfraredShellMultiplier_contDiff D j flavor).continuous.integrable_of_hasCompactSupport
      (adaptedInfraredShellMultiplier_hasCompactSupport D j flavor)
  have hsupp (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
      adaptedInfraredShellMultiplier D j flavor q = 0 :=
    adaptedInfraredShellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq
  have hgram := adaptedInfrared_hasGram_of_integral_norm_le D j
    (adaptedInfraredShellMultiplier D j flavor) hm hsupp (B₀ * s)
    (mul_nonneg hB₀.le hs.le) (by simpa [s] using hactual)
  have hnorm : Real.sqrt (N * (B₀ * s)) = C * Real.sqrt s := by
    dsimp [C]
    rw [show N * (B₀ * s) = (N * B₀) * s by ring, Real.sqrt_mul (mul_nonneg hN.le hB₀.le)]
  rw [hnorm] at hgram
  exact hgram

end TiltedIsing.Impl.RG


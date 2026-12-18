-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformAdaptedJets
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffEstimates
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
public import TiltedIsing.Impl.RG.InfraredCovarianceSymbolDecay

import Mathlib.Tactic

/-! # Family-uniform adapted covariance estimates

The adapted cutoff is the source cutoff `χ(A_y q/s_j)` (§5.4.1 [`sec:infrared-scales`]). Uniform annulus
jets and the common inverse-chart bound give common Fourier decay and scale-uniform spatial
estimates (Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Topology FourierTransform

namespace TiltedIsing.Impl.RG

/-- A common Euclidean support radius for all adapted rescaled shell multipliers in the source
parameter family. -/
noncomputable def DressedDispersionSourceFamilySmall.adaptedMultiplierSupportRadius
    (F : DressedDispersionSourceFamilySmall) : ℝ :=
  2 * max (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) 1

theorem DressedDispersionSourceFamilySmall.adaptedMultiplierSupportRadius_pos
    (F : DressedDispersionSourceFamilySmall) :
    0 < F.adaptedMultiplierSupportRadius := by
  dsimp [DressedDispersionSourceFamilySmall.adaptedMultiplierSupportRadius]
  positivity

/-- Every adapted rescaled multiplier in the family is supported in the common ball controlled
by the uniform inverse chart. -/
theorem DressedDispersionSourceFamilySmall.adaptedRescaledShellMultiplier_common_support
    (F : DressedDispersionSourceFamilySmall) :
    ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor,
      Function.support (adaptedRescaledShellMultiplier (F.adaptedShellData y) j flavor) ⊆
        Metric.closedBall (0 : ℝ × ℝ) F.adaptedMultiplierSupportRadius := by
  intro y j flavor q hq
  let D := F.adaptedShellData y
  have hD := adaptedRescaledShellMultiplier_support_ball D j flavor
  have hinv : ‖D.A.symm.toContinuousLinearMap‖ ≤
      2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹ := by
    simpa [D, DressedDispersionSourceFamilySmall.adaptedShellData] using
      dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F y
  have hrad : 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 ≤
      F.adaptedMultiplierSupportRadius := by
    dsimp [DressedDispersionSourceFamilySmall.adaptedMultiplierSupportRadius]
    exact mul_le_mul_of_nonneg_left
      (max_le_max hinv le_rfl) (by norm_num)
  have hq' : q ∈ Metric.closedBall (0 : ℝ × ℝ)
      (2 * max ‖D.A.symm.toContinuousLinearMap‖ 1) := hD hq
  have hnorm : ‖q‖ ≤ 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hq'
  simpa [Metric.mem_closedBall, dist_zero_right] using hnorm.trans hrad

/-- Uniform stretched-exponential Fourier decay for every fixed spatial derivative multiplier
of the adapted shell, uniformly in the moving parameter and shell. -/
theorem DressedDispersionSourceFamilySmall.adaptedRescaledShell_momentumPower_uniform_fourier_decay
    (F : DressedDispersionSourceFamilySmall) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor w,
        ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂
          (fun q => infraredMomentumPower a b q *
            adaptedRescaledShellMultiplier (F.adaptedShellData y) j flavor q) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨A, B, hA, hB, hjet⟩ :=
    F.adaptedRescaledShellMultiplier_uniform_jets
  let R := F.adaptedMultiplierSupportRadius
  have hR : 0 < R := F.adaptedMultiplierSupportRadius_pos
  obtain ⟨P, S, hP, hS, hp⟩ := adaptedInfraredMomentumPower_ballJets a b hR.le
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) R) (isCompact_closedBall _ _)
    (P * A) (2 * (S + B)) (by positivity) (by positivity)
  refine ⟨C, c, hC, hc, ?_⟩
  intro y j flavor w
  let D := F.adaptedShellData y
  let f := adaptedRescaledShellMultiplier D j flavor
  have hf : ContDiff ℝ ∞ f := adaptedRescaledShellMultiplier_contDiff D j flavor
  have hfj : AdaptedBallJets f A B R := by
    intro q _ u v
    exact hjet y j flavor q u v
  have hprod := adaptedBallJets_mul (infraredMomentumPower_contDiff a b) hf
    hP hS hA hB hp hfj
  have hsupp : Function.support (fun q => infraredMomentumPower a b q * f q) ⊆
      Metric.closedBall (0 : ℝ × ℝ) R :=
    (Function.support_mul_subset_right _ _).trans
      (F.adaptedRescaledShellMultiplier_common_support y j flavor)
  have hjprod (u v : ℕ) (q : ℝ × ℝ) :
      ‖shellMultiPartial (fun z => infraredMomentumPower a b z * f z) (u, v) q‖ ≤
        (P * A) * (2 * (S + B)) ^ (u + v) *
          (Nat.factorial (u + v) : ℝ) ^ 2 := by
    by_cases hq : ‖q‖ ≤ R
    · exact hprod q hq u v
    · have hq' : q ∉ Metric.closedBall (0 : ℝ × ℝ) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hq
      have hz : (fun z => infraredMomentumPower a b z * f z) =ᶠ[𝓝 q]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [(Metric.isClosed_closedBall :
          IsClosed (Metric.closedBall (0 : ℝ × ℝ) R)).isOpen_compl.mem_nhds hq'] with z hz
        exact Function.notMem_support.mp (fun hmem => hz (hsupp hmem))
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) u
        (infraredDirectionalJet_congr (0, 1) v hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
      positivity
  apply hdec _ ((infraredMomentumPower_contDiff a b).mul hf) hsupp
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hjprod n 0 q
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hjprod 0 n q

/-- Every fixed spatial derivative of the adapted covariance has the source decay bound with
constants common over the moving parameter family. -/
theorem DressedDispersionSourceFamilySmall.adaptedCovariance_uniform_bound_multiPartial
    (F : DressedDispersionSourceFamilySmall) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor x,
        ‖shellMultiPartial
          (adaptedInfraredShellCovarianceInterpolation (F.adaptedShellData y) j flavor)
          (a, b) x‖ ≤
          C * infraredScale (F.adaptedShellData y).shell j ^ (1 + (a + b)) *
            Real.exp (-c * Real.sqrt
              (infraredScale (F.adaptedShellData y).shell j * momentumNorm x)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hfourier⟩ :=
    F.adaptedRescaledShell_momentumPower_uniform_fourier_decay a b
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let B : ℝ := 2 * Real.pi * Real.sqrt 2
  refine ⟨N * C₀, c₀ / Real.sqrt B, mul_pos (by positivity) hC₀,
    div_pos hc₀ (Real.sqrt_pos.mpr (by dsimp [B]; positivity)), ?_⟩
  intro y j flavor x
  let D := F.adaptedShellData y
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  change ‖shellMultiPartial
      (shellInverseFourierInterpolation (adaptedInfraredShellMultiplier D j flavor))
      (a, b) x‖ ≤ _
  rw [adaptedInfraredShellCovarianceInterpolation_multiPartial_rescale]
  exact infrared_scaledInverse_bound hC₀ hc₀ (hfourier y j flavor) s hs
    (1 + (a + b)) x

/-- The adapted weighted lattice sum has the uniform source power `s_j^(m-1)` for each fixed
mixed derivative order. -/
theorem DressedDispersionSourceFamilySmall.adaptedCovariance_uniform_weightedL1_multiPartial
    (F : DressedDispersionSourceFamilySmall) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor,
        let g := fun x : ℤ × ℤ => shellMultiPartial
          (adaptedInfraredShellCovarianceInterpolation (F.adaptedShellData y) j flavor)
          (a, b) (x.1, x.2)
        Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
          (infraredScale (F.adaptedShellData y).shell j * momentumNorm (x.1, x.2))) * ‖g x‖) ∧
        infraredWeightedL1 (infraredScale (F.adaptedShellData y).shell j) c g ≤
          C * infraredScale (F.adaptedShellData y).shell j ^ (a + b) /
            infraredScale (F.adaptedShellData y).shell j := by
  obtain ⟨A, c, hA, hc, hpoint⟩ := F.adaptedCovariance_uniform_bound_multiPartial a b
  let S := F.adaptedShellScale.1
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c S hc
    F.adaptedShellScale.property
  refine ⟨K * A, c, mul_pos hK hA, hc, ?_⟩
  intro y j flavor
  let s := infraredScale (F.adaptedShellData y).shell j
  have hs : 0 < s := by simp [s, infraredScale, (F.adaptedShellData y).shell.dStar.property]
  have hsS : s ≤ S := by
    dsimp [s, S]
    exact infraredScale_le_dStar (F.adaptedShellData y).shell j
  have hpointwise (x : ℤ × ℤ) :
      ‖(fun x : ℤ × ℤ => shellMultiPartial
        (adaptedInfraredShellCovarianceInterpolation (F.adaptedShellData y) j flavor)
        (a, b) (x.1, x.2)) x‖ ≤
        A * s ^ (1 + (a + b)) *
          Real.exp (-c * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
    simpa [s] using hpoint y j flavor (x.1, x.2)
  have h := hw s (A * s ^ (1 + (a + b))) hs hsS (by positivity)
    (fun x : ℤ × ℤ => shellMultiPartial
      (adaptedInfraredShellCovarianceInterpolation (F.adaptedShellData y) j flavor)
      (a, b) (x.1, x.2)) hpointwise
  refine ⟨h.1, ?_⟩
  have hpow : s ^ (1 + (a + b)) = s * s ^ (a + b) := by rw [pow_add]; simp
  have hbound : infraredWeightedL1 s c (fun x : ℤ × ℤ => shellMultiPartial
      (adaptedInfraredShellCovarianceInterpolation (F.adaptedShellData y) j flavor)
      (a, b) (x.1, x.2)) ≤ K * (A * (s * s ^ (a + b))) / s ^ 2 := by
    simpa [hpow, mul_assoc] using h.2
  have hfinal : infraredWeightedL1 s c (fun x : ℤ × ℤ => shellMultiPartial
      (adaptedInfraredShellCovarianceInterpolation (F.adaptedShellData y) j flavor)
      (a, b) (x.1, x.2)) ≤ K * A * s ^ (a + b) / s := by
    calc
      _ ≤ K * (A * (s * s ^ (a + b))) / s ^ 2 := hbound
      _ = K * A * s ^ (a + b) / s := by
        field_simp [ne_of_gt hs]
  simpa [s, mul_assoc] using hfinal

end TiltedIsing.Impl.RG


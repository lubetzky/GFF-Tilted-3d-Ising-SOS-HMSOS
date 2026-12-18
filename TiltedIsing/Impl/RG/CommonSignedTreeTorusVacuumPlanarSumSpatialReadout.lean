-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialGerm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowReadoutLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNormalizedReadout
import TiltedIsing.Impl.RG.BulkFirstStepGaussianContinuity
import Mathlib.Tactic

/-! # Pass a common spatial section through the mixed vacuum readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Transfer
open scoped Topology FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarSpatialReadoutRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarSpatialReadoutSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The finite spatial normalized readout converges whenever the
absorbed site matrices do. This allows the spatial generator count to
grow while the original sourced polynomial stays on a fixed window. -/
theorem vacuumPlanarSpatial_mixedReadout_tendsto_of_absorbedPairingLimit
    {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (F : Filter I)
    (x₀ a b : X) {n : ℕ} (m : I → ℕ) (fast : Matrix (Fin n) (Fin n) ℂ)
    (B W : (t : I) → Fin n → Fin (m t) → ℂ)
    (C H J : (t : I) → Matrix (Fin (m t)) (Fin (m t)) ℂ)
    (Z : X → Algebra n) (hZ : AnalyticAt ℂ Z x₀)
    (hEven : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x))
    (G : Fin 2 → Matrix (Fin n) (Fin n) ℂ) :
    let C' (t : I) (j : Fin 2) := if j = 0 then C t else C t + H t
    let A t j := 1 + (J t).transpose * C' t j
    let K t j := C' t j * (A t j)⁻¹
    let site t j := fast + Matrix.of (fun i k => ∑ u, ∑ v, B t i u * K t j u v * W t k v)
    let Y t x := finiteVolumeShellMoment fast LinearMap.id
      (firstStepGaussianLinearGeneratorMap (B t) (W t)) (Z x) * bilinearExp (m t) (J t)
    let Q t x := finiteVolumeShellMoment (C t) LinearMap.id LinearMap.id (Y t x)
    let ratio t x := gaussianCovarianceFunctional (H t)
      (IsNilpotent.exp (finiteVolumeConnectedInteraction ((grassmannScalarPart (m t) (Q t x))⁻¹ • Q t x)))
    let f (j : Fin 2) (x : X) := gaussianCovarianceFunctional (G j) (Z x)
    let centered (p : X → ℂ) := fun x => Complex.log (p x / p x₀)
    (∀ᶠ t in F, ∀ j, (A t j).det ≠ 0) →
    (∀ j i k, Tendsto (fun t => site t j i k) F (𝓝 (G j i k))) →
    (∀ j, f j x₀ ≠ 0) →
    Tendsto (fun t => sourceDirectionalDerivative [a,b] (centered (ratio t)) x₀) F
      (𝓝 (sourceDirectionalDerivative [a,b] (centered (f 1)) x₀ -
        sourceDirectionalDerivative [a,b] (centered (f 0)) x₀)) := by
  intro C' A K site Y Q ratio f centered hdet hC hbase
  let P (t : I) (j : Fin 2) (x : X) := gaussianCovarianceFunctional (site t j) (Z x)
  have hA (t : I) (j : Fin 2) : AnalyticAt ℂ (P t j) x₀ :=
    ((gaussianCovarianceFunctional (site t j)).toContinuousLinearMap.analyticAt _).comp hZ
  have hn (j : Fin 2) : ∀ᶠ t in F, P t j x₀ ≠ 0 :=
    (firstBulkGaussian_tendsto_of_covariance (fun t => site t j) (G j)
      (hC j) (Z x₀)).eventually_ne (hbase j)
  have hlim := vacuumPlanarWindow_mixedReadout_tendsto_of_covariance F site G hC Z x₀ a b hZ hbase
  apply hlim.congr'
  filter_upwards [hdet, hn 0, hn 1] with t hd h₀ h₁
  have hN (j : Fin 2) : P t j x₀ ≠ 0 := by fin_cases j <;> assumption
  have h := vacuumPlanarSpatialGerm_eq_absorbed_of_nonzero x₀ fast (B t) (W t)
    (C t) (H t) (J t) Z hEven hd (fun j => (hA t j).continuousAt) hN
  change centered (ratio t) =ᶠ[𝓝 x₀] (fun x => centered (P t 1) x - centered (P t 0) x) at h
  have hAna (j : Fin 2) : AnalyticAt ℂ (centered (P t j)) x₀ := by
    have hDiv : AnalyticAt ℂ (fun x => P t j x / P t j x₀) x₀ := (hA t j).div_const
    exact hDiv.clog (by simpa only [div_self (hN j)] using Complex.one_mem_slitPlane)
  exact ((vacuumPlanar_directional_eventuallyEq [a,b] h).eq_of_nhds.trans
    (vacuumPlanar_directional_two_sub a b (hAna 1) (hAna 0))).symm

end TiltedIsing.Impl.RG.Packet3


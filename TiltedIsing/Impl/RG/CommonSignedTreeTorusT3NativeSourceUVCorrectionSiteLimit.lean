-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVWindowScalarFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordWindowLogLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialBaseMoment
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Cutoff-zero scalar correction as the limit of the absorbed site readouts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology FirstSourceGaussianBanach

noncomputable local instance correctionSiteLimitAdd (n : ℕ) : IsTopologicalAddGroup (Algebra n) :=
  @IsTopologicalRing.isTopologicalAddGroup _ _ _
    (@NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance)

noncomputable local instance correctionSiteLimitSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Exhausting the jet section at a fixed original patch window gives
the cutoff-zero absorbed scalar Taylor coefficient minus the fast
scalar Taylor coefficient. Source-independent determinants disappear
before taking the based logarithms. -/
theorem physicalT3_nativeUV_correctionTaylor_tendsto_of_absorbedSiteLimit
    {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (F : Filter I)
    (x₀ : X) {q : ℕ} (v : Fin (q+1) → X)
    {n : ℕ} (m : I → ℕ) (fast G : Matrix (Fin n) (Fin n) ℂ)
    (B W : (t : I) → Fin n → Fin (m t) → ℂ)
    (C J : (t : I) → Matrix (Fin (m t)) (Fin (m t)) ℂ)
    (Z : X → Algebra n) (hZ : AnalyticAt ℂ Z x₀)
    (hEven : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x)) :
    let A t := 1 + (J t).transpose * C t
    let K t := C t * (A t)⁻¹
    let site t := fast + Matrix.of (fun i k => ∑ u, ∑ v, B t i u * K t u v * W t k v)
    let Y t x := finiteVolumeShellMoment fast LinearMap.id
      (firstStepGaussianLinearGeneratorMap (B t) (W t)) (Z x)
    let bare t x := gaussianCovarianceFunctional (C t) (Y t x * bilinearExp (m t) (J t))
    let correction t x := gaussianCovarianceFunctional (C t)
      (IsNilpotent.exp (finiteVolumeConnectedInteraction ((grassmannScalarPart (m t) (Y t x))⁻¹ • Y t x)
        + bilinearForm (m t) (J t)))
    let outer x := gaussianCovarianceFunctional fast (Z x)
    let full x := gaussianCovarianceFunctional G (Z x)
    let read (f : X → ℂ) := ((q+1).factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ (q+1) (fun x => Complex.log (f x / f x₀)) x₀ v
    (∀ᶠ t in F, (A t).det ≠ 0) →
    (∀ i k, Tendsto (fun t => site t i k) F (𝓝 (G i k))) →
    outer x₀ ≠ 0 → full x₀ ≠ 0 →
    Tendsto (fun t => read (correction t)) F (𝓝 (read full - read outer)) := by
  intro A K site Y bare correction outer full read hdet hSite hOuter₀ hFull₀
  let cov t (j : Fin 2) := if j = 0 then fast else site t
  let target (j : Fin 2) := if j = 0 then fast else G
  have hCov j i k : Tendsto (fun t => cov t j i k) F (𝓝 (target j i k)) := by
    fin_cases j
    · exact tendsto_const_nhds
    · simpa [cov, target] using hSite i k
  have hBase j : gaussianCovarianceFunctional (target j) (Z x₀) ≠ 0 := by
    fin_cases j
    · exact hOuter₀
    · exact hFull₀
  have hRead := vacuumPlanarWindow_wordReadout_tendsto_of_covariance
    F cov target hCov Z x₀ hZ hBase q v
  have hNonzero := (firstBulkGaussian_tendsto_of_covariance site G hSite (Z x₀)).eventually_ne hFull₀
  have hOuter : AnalyticAt ℂ outer x₀ :=
    ((gaussianCovarianceFunctional fast).toContinuousLinearMap.analyticAt _).comp hZ
  change Tendsto (fun t => read (fun x => gaussianCovarianceFunctional (site t) (Z x)) - read outer)
    F (𝓝 (read full - read outer)) at hRead
  apply hRead.congr'
  filter_upwards [hdet,hNonzero] with t hd hn
  let aug x := grassmannScalarPart (m t) (Y t x)
  let eff x := gaussianCovarianceFunctional (site t) (Z x)
  have hAug : aug = outer := by
    funext x
    rw [show aug x = grassmannScalarPart (m t) (finiteVolumeShellMoment fast LinearMap.id
      (firstStepGaussianLinearGeneratorMap (B t) (W t)) (Z x)) from rfl,
      physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
  have hDet x : bare t x = (A t).det * eff x := by
    have h := vacuumPlanarMatrixAbsorption (C t) (J t) (Y t x) hd
    change bare t x = (A t).det * gaussianCovarianceFunctional (K t) (Y t x) at h
    rw [h]
    congr 1
    have hLift := physicalTorusLiftedSiteVacuum_eq_add_covariance fast (K t)
      (firstStepGaussianLinearGeneratorMap (B t) (W t)) LinearMap.id (B t) (W t)
      (LinearMap.id_comp _) (Z x)
    simpa only [Y, eff, ExteriorAlgebra.map_id, AlgHom.id_apply, finiteVolumeShellMoment, site] using hLift
  have hBareAnalytic : AnalyticAt ℂ (bare t) x₀ := by
    have hEff : AnalyticAt ℂ eff x₀ :=
      ((gaussianCovarianceFunctional (site t)).toContinuousLinearMap.analyticAt _).comp hZ
    exact ((analyticAt_const (v := (A t).det)).mul hEff).congr (Eventually.of_forall fun x => (hDet x).symm)
  have hBare₀ : bare t x₀ ≠ 0 := (hDet x₀).symm ▸ mul_ne_zero hd hn
  have hDecomp := physicalT3_nativeUV_windowTaylor_eq_outer_add_correction x₀ fast
    (firstStepGaussianLinearGeneratorMap (B t) (W t)) (C t) (J t) Z hEven (q+1) v
  have hAugAnalytic : AnalyticAt ℂ aug x₀ := hAug.symm ▸ hOuter
  have hAug₀ : aug x₀ ≠ 0 := hAug.symm ▸ hOuter₀
  have hSum := hDecomp hAugAnalytic hBareAnalytic hAug₀ hBare₀
  change iteratedFDeriv ℂ (q+1) (fun x => Complex.log (bare t x / bare t x₀)) x₀ v =
    iteratedFDeriv ℂ (q+1) (fun x => Complex.log (aug x / aug x₀)) x₀ v +
    iteratedFDeriv ℂ (q+1) (fun x => Complex.log (correction t x / correction t x₀)) x₀ v at hSum
  have hEqual : (fun x => Complex.log (bare t x / bare t x₀)) =
      fun x => Complex.log (eff x / eff x₀) := by
    funext x
    rw [hDet, hDet, mul_div_mul_left _ _ hd]
  rw [hEqual, hAug] at hSum
  change read eff - read outer = read (correction t)
  unfold read
  rw [hSum, mul_add, add_sub_cancel_left]

end TiltedIsing.Impl.RG.Packet3

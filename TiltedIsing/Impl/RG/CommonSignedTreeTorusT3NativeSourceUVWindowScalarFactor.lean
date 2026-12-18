-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumCutoffGerm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumCutoffGerm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! # The two sourced scalar factors of the native UV window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer
open scoped Topology

/-- On the finite UV section, the based scalar of the bare compensated
moment is the sum of the first-integration scalar and the scalar obtained
by integrating the normalized compensated input against the native
correction. This equality of source germs fixes the branch at zero
before any source differentiation. -/
theorem physicalT3_nativeUV_windowBasedLog_eq_outer_add_correction
    {X : Type*} [TopologicalSpace X] (x₀ : X) {n m : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (C J : Matrix (Fin m) (Fin m) ℂ) (Z : X → Algebra n)
    (hEven : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x)) :
    let Y x := finiteVolumeShellMoment fast LinearMap.id lift (Z x)
    let outer x := grassmannScalarPart m (Y x)
    let bare x := gaussianCovarianceFunctional C (Y x * bilinearExp m J)
    let input x := finiteVolumeConnectedInteraction ((outer x)⁻¹ • Y x) + bilinearForm m J
    let correction x := gaussianCovarianceFunctional C (IsNilpotent.exp (input x))
    ContinuousAt outer x₀ → ContinuousAt bare x₀ → outer x₀ ≠ 0 → bare x₀ ≠ 0 →
    (correction =ᶠ[𝓝 x₀] fun x => bare x / outer x) ∧
    ((fun x => Complex.log (bare x / bare x₀)) =ᶠ[𝓝 x₀] fun x =>
      Complex.log (outer x / outer x₀) + Complex.log (correction x / correction x₀)) := by
  intro Y outer bare input correction hOuter hBare h₀ h₁
  have hCorr : correction =ᶠ[𝓝 x₀] fun x => bare x / outer x := by
    filter_upwards [hEven, hOuter.eventually_ne h₀] with x hx hn
    let U := (outer x)⁻¹ • Y x
    have hu : GrassmannEven U := (shellMoment_even fast LinearMap.id lift hx).smul _
    have ha : grassmannScalarPart m U = 1 := by
      change grassmannScalarPart m ((outer x)⁻¹ • Y x) = 1
      rw [map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hn
    obtain ⟨hnil, hExp⟩ := finiteVolume_exp_connectedInteraction U hu ha
    have hJ : IsNilpotent (bilinearForm m J) := ⟨_, bilinearForm_pow_eq_zero J⟩
    have hComm := (bilinearForm_commute J (finiteVolumeConnectedInteraction U)).symm
    have he : IsNilpotent.exp (input x) = U * bilinearExp m J := by
      change IsNilpotent.exp (finiteVolumeConnectedInteraction U + bilinearForm m J) = _
      rw [IsNilpotent.exp_add_of_commute hComm hnil hJ, hExp, Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
    change gaussianCovarianceFunctional C (IsNilpotent.exp (input x)) = bare x / outer x
    rw [he, show U * bilinearExp m J = (outer x)⁻¹ • (Y x * bilinearExp m J) from smul_mul_assoc _ _ _,
      map_smul, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  refine ⟨hCorr, ?_⟩
  have hCorr₀ := hCorr.eq_of_nhds
  have hLog := basedLog_div_eventuallyEq x₀ bare outer hBare hOuter h₁ h₀
  filter_upwards [hCorr, hLog] with x hx hL
  rw [hx, hCorr₀, hL]
  abel

/-- The finite-section UV scalar splits at every labelled Taylor order.
The directions are arbitrary, so the identity also covers coincident
sources. Both scalar factors use their own empty-source value. -/
theorem physicalT3_nativeUV_windowTaylor_eq_outer_add_correction
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x₀ : X) {n m : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (C J : Matrix (Fin m) (Fin m) ℂ) (Z : X → Algebra n)
    (hEven : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x))
    (k : ℕ) (v : Fin k → X) :
    let Y x := finiteVolumeShellMoment fast LinearMap.id lift (Z x)
    let outer x := grassmannScalarPart m (Y x)
    let bare x := gaussianCovarianceFunctional C (Y x * bilinearExp m J)
    let input x := finiteVolumeConnectedInteraction ((outer x)⁻¹ • Y x) + bilinearForm m J
    let correction x := gaussianCovarianceFunctional C (IsNilpotent.exp (input x))
    AnalyticAt ℂ outer x₀ → AnalyticAt ℂ bare x₀ → outer x₀ ≠ 0 → bare x₀ ≠ 0 →
    let read (f : X → ℂ) := iteratedFDeriv ℂ k (fun x => Complex.log (f x / f x₀)) x₀ v
    read bare = read outer + read correction := by
  intro Y outer bare input correction hOuter hBare h₀ h₁ read
  obtain ⟨hCorr, hGerm⟩ := physicalT3_nativeUV_windowBasedLog_eq_outer_add_correction
    x₀ fast lift C J Z hEven hOuter.continuousAt hBare.continuousAt h₀ h₁
  have hCorrection : AnalyticAt ℂ correction x₀ := (hBare.div hOuter h₀).congr hCorr.symm
  have hCorr₀ : correction x₀ = bare x₀ / outer x₀ := hCorr.eq_of_nhds
  have hCnz : correction x₀ ≠ 0 := by
    rw [hCorr₀]
    exact div_ne_zero h₁ h₀
  let f (x : X) := Complex.log (outer x / outer x₀)
  let g (x : X) := Complex.log (correction x / correction x₀)
  have hf : ContDiffAt ℂ k f x₀ := ((hOuter.div_const (c := outer x₀)).clog
    (by simpa only [div_self h₀] using Complex.one_mem_slitPlane)).contDiffAt
  have hg : ContDiffAt ℂ k g x₀ := ((hCorrection.div_const (c := correction x₀)).clog
    (by simpa only [div_self hCnz] using Complex.one_mem_slitPlane)).contDiffAt
  change iteratedFDeriv ℂ k (fun x => Complex.log (bare x / bare x₀)) x₀ v =
    iteratedFDeriv ℂ k f x₀ v + iteratedFDeriv ℂ k g x₀ v
  rw [(hGerm.iteratedFDeriv ℂ k).eq_of_nhds]
  change iteratedFDeriv ℂ k (f + g) x₀ v = _
  rw [iteratedFDeriv_add_apply hf hg]
  rfl

end TiltedIsing.Impl.RG.Packet3

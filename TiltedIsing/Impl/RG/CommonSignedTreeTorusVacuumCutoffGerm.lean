-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumCutoffFubini
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # The signed scalar cutoff identity on finite windows as a source germ -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Transfer
open scoped Topology

private theorem basedLog_div_eventuallyEq
    {X : Type*} [TopologicalSpace X] (x₀ : X)
    (f g : X → ℂ) (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (hf₀ : f x₀ ≠ 0) (hg₀ : g x₀ ≠ 0) :
    (fun x => Complex.log ((f x / g x) / (f x₀ / g x₀))) =ᶠ[𝓝 x₀]
      fun x => Complex.log (f x / f x₀) - Complex.log (g x / g x₀) := by
  let F (x : X) := f x / f x₀
  let G (x : X) := g x / g x₀
  have hF : F x₀ = 1 := div_self hf₀
  have hG : G x₀ = 1 := div_self hg₀
  have hFc : ContinuousAt F x₀ := hf.div_const (f x₀)
  have hGc : ContinuousAt G x₀ := hg.div_const (g x₀)
  have hclog : ContinuousAt Complex.log (1 : ℂ) := continuousAt_clog Complex.one_mem_slitPlane
  have hlogF : ContinuousAt (Complex.log ∘ F) x₀ := (hF.symm ▸ hclog).comp hFc
  have hlogG : ContinuousAt (Complex.log ∘ G) x₀ := (hG.symm ▸ hclog).comp hGc
  have hdiff : ContinuousAt (fun x => (Complex.log (F x) - Complex.log (G x)).im) x₀ :=
    Complex.continuous_im.continuousAt.comp (hlogF.sub hlogG)
  have him : ∀ᶠ x in 𝓝 x₀, (Complex.log (F x) - Complex.log (G x)).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    hdiff.eventually (isOpen_Ioo.mem_nhds (by simp [hF,hG,Real.pi_pos]))
  have hFn : ∀ᶠ x in 𝓝 x₀, F x ≠ 0 := hFc.eventually_ne (by rw [hF]; exact one_ne_zero)
  have hGn : ∀ᶠ x in 𝓝 x₀, G x ≠ 0 := hGc.eventually_ne (by rw [hG]; exact one_ne_zero)
  filter_upwards [him,hFn,hGn] with x hm hF' hG'
  have hg' : g x ≠ 0 := fun h => hG' (by simp [G,h])
  have he : (f x / g x) / (f x₀ / g x₀) =
      Complex.exp (Complex.log (F x) - Complex.log (G x)) := by
    rw [Complex.exp_sub, Complex.exp_log hF', Complex.exp_log hG']
    unfold F G
    field_simp
  rw [he,Complex.log_exp hm.1 hm.2.le]

/-- The corrected finite-window shell vacuum has the signed germ of
the two based logarithms before rebundling. Their Gaussian matrices
are the correction alone and the correction plus the native shell,
and both use the same sourced outer polynomial and compensator. -/
theorem vacuumCutoffIncrement_basedLog_eq_windowBasedLogs_of_nonzero
    {X : Type*} [TopologicalSpace X] (x₀ : X) {n m : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (correction shell : Matrix (Fin m) (Fin m) ℂ)
    (Z : X → Algebra n) (J : Algebra m)
    (hZ : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x)) (hJ : GrassmannEven J) :
    let Y x := finiteVolumeShellMoment fast LinearMap.id lift (Z x) * J
    let B x := finiteVolumeShellMoment correction LinearMap.id LinearMap.id (Y x)
    let g₀ x := gaussianCovarianceFunctional correction (Y x)
    let g₁ x := gaussianCovarianceFunctional (correction + shell) (Y x)
    let ratio x := gaussianCovarianceFunctional shell
      (IsNilpotent.exp (finiteVolumeConnectedInteraction ((grassmannScalarPart m (B x))⁻¹ • B x)))
    ContinuousAt g₀ x₀ → ContinuousAt g₁ x₀ → g₀ x₀ ≠ 0 → g₁ x₀ ≠ 0 →
    (fun x => Complex.log (ratio x / ratio x₀)) =ᶠ[𝓝 x₀]
      fun x => Complex.log (g₁ x / g₁ x₀) - Complex.log (g₀ x / g₀ x₀) := by
  intro Y B g₀ g₁ ratio h₀ h₁ h₀nz h₁nz
  have haug (x : X) : grassmannScalarPart m (B x) = g₀ x := by
    unfold B g₀
    rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
  have hg : ratio =ᶠ[𝓝 x₀] fun x => g₁ x / g₀ x := by
    filter_upwards [hZ,h₀.eventually_ne h₀nz] with x hx hn
    have ha : grassmannScalarPart m (B x) ≠ 0 := (haug x).trans_ne hn
    exact (vacuumCutoffIncrement_eq_windowMoments_of_nonzero fast lift correction shell (Z x) J hx hJ ha).2
  have ht : ratio x₀ = g₁ x₀ / g₀ x₀ := hg.eq_of_nhds
  refine Filter.EventuallyEq.trans ?_ (basedLog_div_eventuallyEq x₀ g₁ g₀ h₁ h₀ h₁nz h₀nz)
  filter_upwards [hg] with x hx
  rw [hx,ht]

end TiltedIsing.Impl.RG.Packet3


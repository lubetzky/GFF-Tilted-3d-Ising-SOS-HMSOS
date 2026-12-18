-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1SeriesBridge
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter
open scoped Topology
open PowerSeries

/-- A local connected-product identity determines the Taylor germ of the
analytic mixed logarithm. -/
theorem packet8UVSectionTaylor_mixedLog_eq_of_eventuallyReadoutSeries
    (f₀ f₁ f₂ f₀₁ q : ℂ → ℂ)
    (z₀ z₁ z₂ z₀₁ qf : PowerSeries ℂ)
    (hf₀ : AnalyticAt ℂ f₀ 0) (hf₁ : AnalyticAt ℂ f₁ 0)
    (hf₂ : AnalyticAt ℂ f₂ 0) (hf₀₁ : AnalyticAt ℂ f₀₁ 0)
    (hq : AnalyticAt ℂ q 0)
    (hproduct : ∀ᶠ u in 𝓝 (0 : ℂ),
      f₀ u ^ 2 * q u = f₀ u * f₀₁ u - f₁ u * f₂ u)
    (hformal : z₀ ^ 2 * qf = z₀ * z₀₁ - z₁ * z₂)
    (hvac : f₀ 0 = 1)
    (h₀ : packet8UVSectionTaylor f₀ = z₀)
    (h₁ : packet8UVSectionTaylor f₁ = z₁)
    (h₂ : packet8UVSectionTaylor f₂ = z₂)
    (h₀₁ : packet8UVSectionTaylor f₀₁ = z₀₁) :
    packet8UVSectionTaylor q = qf := by
  let lhs : ℂ → ℂ := fun u => f₀ u ^ 2 * q u
  let rhs : ℂ → ℂ := fun u => f₀ u * f₀₁ u - f₁ u * f₂ u
  have hTaylor : packet8UVSectionTaylor lhs = packet8UVSectionTaylor rhs := by
    ext n
    simp only [packet8UVSectionTaylor, PowerSeries.coeff_mk]
    let s := Metric.ball (0 : ℂ) 1
    have hs : IsOpen s := Metric.isOpen_ball
    have hx : (0 : ℂ) ∈ s := by simp [s]
    have hloc : lhs =ᶠ[𝓝[s] (0 : ℂ)] rhs :=
      hproduct.filter_mono nhdsWithin_le_nhds
    have hzero : lhs 0 = rhs 0 := hloc.eq_of_nhdsWithin (by simpa [s])
    have hwithin := hloc.iteratedDerivWithin_eq (n := n) hzero
    have hleft : iteratedDerivWithin n lhs s 0 = iteratedDeriv n lhs 0 :=
      iteratedDerivWithin_of_isOpen hs hx
    have hright : iteratedDerivWithin n rhs s 0 = iteratedDeriv n rhs 0 :=
      iteratedDerivWithin_of_isOpen hs hx
    rw [← hleft, hwithin, hright]
  have hpL : packet8UVSectionTaylor lhs =
      packet8UVSectionTaylor f₀ ^ 2 * packet8UVSectionTaylor q := by
    have heq : lhs = fun u => (f₀ u * f₀ u) * q u := by
      funext u
      simp [lhs, pow_two]
    calc
      packet8UVSectionTaylor lhs =
          packet8UVSectionTaylor (fun u => (f₀ u * f₀ u) * q u) := by rw [heq]
      _ = packet8UVSectionTaylor (fun u => f₀ u * f₀ u) *
          packet8UVSectionTaylor q := packet8UVSectionTaylor_mul (hf₀.mul hf₀) hq
      _ = packet8UVSectionTaylor f₀ ^ 2 * packet8UVSectionTaylor q := by
          rw [packet8UVSectionTaylor_mul hf₀ hf₀, pow_two]
  have hpR : packet8UVSectionTaylor rhs =
      packet8UVSectionTaylor f₀ * packet8UVSectionTaylor f₀₁ -
        packet8UVSectionTaylor f₁ * packet8UVSectionTaylor f₂ := by
    have heq : rhs = (fun u => f₀ u * f₀₁ u) - (fun u => f₁ u * f₂ u) := by
      funext u
      rfl
    calc
      packet8UVSectionTaylor rhs = packet8UVSectionTaylor
          ((fun u => f₀ u * f₀₁ u) - (fun u => f₁ u * f₂ u)) := by rw [heq]
      _ = packet8UVSectionTaylor (fun u => f₀ u * f₀₁ u) -
          packet8UVSectionTaylor (fun u => f₁ u * f₂ u) :=
            packet8UVSectionTaylor_sub (hf₀.mul hf₀₁) (hf₁.mul hf₂)
      _ = packet8UVSectionTaylor f₀ * packet8UVSectionTaylor f₀₁ -
          packet8UVSectionTaylor f₁ * packet8UVSectionTaylor f₂ := by
            rw [packet8UVSectionTaylor_mul hf₀ hf₀₁,
              packet8UVSectionTaylor_mul hf₁ hf₂]
  rw [hpL, hpR, h₀, h₁, h₂, h₀₁] at hTaylor
  have hzero : z₀ ^ 2 * (packet8UVSectionTaylor q - qf) = 0 := by
    calc
      z₀ ^ 2 * (packet8UVSectionTaylor q - qf) =
          z₀ ^ 2 * packet8UVSectionTaylor q - z₀ ^ 2 * qf := by ring
      _ = 0 := by rw [hTaylor, hformal]; ring
  have hconst : PowerSeries.coeff 0 z₀ = 1 := by
    rw [← h₀]
    simp [packet8UVSectionTaylor, hvac]
  have hz₀ : z₀ ≠ 0 := by
    intro hz
    rw [hz] at hconst
    simp at hconst
  have hsq : z₀ ^ 2 ≠ 0 := pow_ne_zero 2 hz₀
  have hcancel : packet8UVSectionTaylor q - qf = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hsq
  exact sub_eq_zero.mp hcancel

end TiltedIsing.Impl.RG.Weak51

end

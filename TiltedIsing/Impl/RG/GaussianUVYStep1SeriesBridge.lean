-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1FormalLogIdentity
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardMarkedLogSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open PowerSeries
open MvPowerSeries

/-- The ordinary Taylor series at zero, with coefficients normalized by factorials. -/
noncomputable def packet8UVSectionTaylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

/-- Taylor series preserve products of analytic scalar germs. -/
theorem packet8UVSectionTaylor_mul {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    packet8UVSectionTaylor (fun z => f z * g z) =
      packet8UVSectionTaylor f * packet8UVSectionTaylor g := by
  classical
  ext n
  simp only [packet8UVSectionTaylor, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n-i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hscale : (n.factorial : ℂ)⁻¹ * (n.choose i : ℂ) =
      (i.factorial : ℂ)⁻¹ * ((n-i).factorial : ℂ)⁻¹ := by
    field_simp [Nat.factorial_ne_zero]
    exact hchoose
  calc
    _ = ((n.factorial : ℂ)⁻¹ * (n.choose i : ℂ)) *
        iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 := by ring
    _ = ((i.factorial : ℂ)⁻¹ * ((n-i).factorial : ℂ)⁻¹) *
        iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 := by rw [hscale]
    _ = _ := by ring

/-- Taylor series preserve differences of analytic scalar germs. -/
theorem packet8UVSectionTaylor_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    packet8UVSectionTaylor (f - g) =
      packet8UVSectionTaylor f - packet8UVSectionTaylor g := by
  ext n
  simp only [packet8UVSectionTaylor, PowerSeries.coeff_mk, map_sub]
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
  ring

/-- If analytic and formal readout series obey the same connected product identity,
the mixed logarithmic coefficient series are equal. The constant vacuum is normalized
to one, so its Taylor series is invertible and can be cancelled. -/
theorem packet8UVSectionTaylor_mixedLog_eq_of_readoutSeries
    (f₀ f₁ f₂ f₀₁ q : ℂ → ℂ)
    (z₀ z₁ z₂ z₀₁ qf : PowerSeries ℂ)
    (hf₀ : AnalyticAt ℂ f₀ 0) (hf₁ : AnalyticAt ℂ f₁ 0)
    (hf₂ : AnalyticAt ℂ f₂ 0) (hf₀₁ : AnalyticAt ℂ f₀₁ 0)
    (hq : AnalyticAt ℂ q 0)
    (hproduct : ∀ u, f₀ u ^ 2 * q u = f₀ u * f₀₁ u - f₁ u * f₂ u)
    (hformal : z₀ ^ 2 * qf = z₀ * z₀₁ - z₁ * z₂)
    (hvac : f₀ 0 = 1)
    (h₀ : packet8UVSectionTaylor f₀ = z₀)
    (h₁ : packet8UVSectionTaylor f₁ = z₁)
    (h₂ : packet8UVSectionTaylor f₂ = z₂)
    (h₀₁ : packet8UVSectionTaylor f₀₁ = z₀₁) :
    packet8UVSectionTaylor q = qf := by
  have hTaylor := congrArg packet8UVSectionTaylor (funext hproduct)
  have hpL : packet8UVSectionTaylor (fun u => f₀ u ^ 2 * q u) =
      packet8UVSectionTaylor f₀ ^ 2 * packet8UVSectionTaylor q := by
    calc
      packet8UVSectionTaylor (fun u => f₀ u ^ 2 * q u) =
          packet8UVSectionTaylor (fun u => (f₀ u * f₀ u) * q u) := by
            congr 1
            funext u
            rw [pow_two]
      _ = packet8UVSectionTaylor (fun u => f₀ u * f₀ u) *
          packet8UVSectionTaylor q :=
            packet8UVSectionTaylor_mul (hf₀.mul hf₀) hq
      _ = packet8UVSectionTaylor f₀ ^ 2 * packet8UVSectionTaylor q := by
            rw [packet8UVSectionTaylor_mul hf₀ hf₀, pow_two]
  have hpR : packet8UVSectionTaylor (fun u => f₀ u * f₀₁ u - f₁ u * f₂ u) =
      packet8UVSectionTaylor f₀ * packet8UVSectionTaylor f₀₁ -
        packet8UVSectionTaylor f₁ * packet8UVSectionTaylor f₂ := by
    have hadd := packet8UVSectionTaylor_mul hf₀ hf₀₁
    have hsub := packet8UVSectionTaylor_mul hf₁ hf₂
    calc
      packet8UVSectionTaylor (fun u => f₀ u * f₀₁ u - f₁ u * f₂ u) =
          packet8UVSectionTaylor ((fun u => f₀ u * f₀₁ u) -
            (fun u => f₁ u * f₂ u)) := by
              apply congrArg packet8UVSectionTaylor
              show (fun u => f₀ u * f₀₁ u - f₁ u * f₂ u) =
                (fun u => f₀ u * f₀₁ u) - (fun u => f₁ u * f₂ u)
              funext u
              rfl
      _ = packet8UVSectionTaylor (fun u => f₀ u * f₀₁ u) -
            packet8UVSectionTaylor (fun u => f₁ u * f₂ u) :=
              packet8UVSectionTaylor_sub (hf₀.mul hf₀₁) (hf₁.mul hf₂)
      _ = packet8UVSectionTaylor f₀ * packet8UVSectionTaylor f₀₁ -
            packet8UVSectionTaylor f₁ * packet8UVSectionTaylor f₂ := by rw [hadd, hsub]
  rw [hpL, hpR] at hTaylor
  rw [h₀, h₁, h₂, h₀₁] at hTaylor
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

/-- Restricting the formal two-mark logarithm identity to the coupling axis
preserves the squared-vacuum product relation. -/
theorem packet8UVFormalTwoMarkLogProduct
    (Z : MvPowerSeries (Option (Fin 2)) ℂ)
    (hZ : Z.constantCoeff = 1) :
    let R := referenceUV_couplingRestriction
    R Z ^ 2 * R (pderiv (some 0) (pderiv (some 1) (referenceUV_formalSourceLog Z))) =
      R Z * R (pderiv (some 0) (pderiv (some 1) Z)) -
        R (pderiv (some 0) Z) * R (pderiv (some 1) Z) := by
  classical
  dsimp only
  obtain ⟨U, hU⟩ := (isUnit_iff_constantCoeff.mpr (hZ ▸ isUnit_one) : IsUnit Z)
  have hraw := referenceUV_two_mark_formalLog_product_identity
    U (hU ▸ hZ) (some 0) (some 1)
  have hmap := congrArg referenceUV_couplingRestriction hraw
  simpa only [hU, map_pow, map_mul, map_sub] using hmap

/-- The analytic mixed logarithm has the formal coupling coefficients once
the four unlogged readout series are identified with the formal partition. -/
theorem packet8UVSectionTaylor_eq_formalTwoMarkLog_of_readoutSeries
    (Z : MvPowerSeries (Option (Fin 2)) ℂ)
    (f₀ f₁ f₂ f₀₁ q : ℂ → ℂ)
    (hf₀ : AnalyticAt ℂ f₀ 0) (hf₁ : AnalyticAt ℂ f₁ 0)
    (hf₂ : AnalyticAt ℂ f₂ 0) (hf₀₁ : AnalyticAt ℂ f₀₁ 0)
    (hq : AnalyticAt ℂ q 0)
    (hZ : Z.constantCoeff = 1)
    (hproduct : ∀ u, f₀ u ^ 2 * q u = f₀ u * f₀₁ u - f₁ u * f₂ u)
    (hvac : f₀ 0 = 1)
    (h₀ : packet8UVSectionTaylor f₀ = referenceUV_couplingRestriction Z)
    (h₁ : packet8UVSectionTaylor f₁ =
      referenceUV_couplingRestriction (pderiv (some 0) Z))
    (h₂ : packet8UVSectionTaylor f₂ =
      referenceUV_couplingRestriction (pderiv (some 1) Z))
    (h₀₁ : packet8UVSectionTaylor f₀₁ = referenceUV_couplingRestriction
      (pderiv (some 0) (pderiv (some 1) Z))) :
    packet8UVSectionTaylor q = referenceUV_couplingRestriction
      (pderiv (some 0) (pderiv (some 1) (referenceUV_formalSourceLog Z))) := by
  have hformal := packet8UVFormalTwoMarkLogProduct Z hZ
  exact packet8UVSectionTaylor_mixedLog_eq_of_readoutSeries f₀ f₁ f₂ f₀₁ q
    (referenceUV_couplingRestriction Z)
    (referenceUV_couplingRestriction (pderiv (some 0) Z))
    (referenceUV_couplingRestriction (pderiv (some 1) Z))
    (referenceUV_couplingRestriction (pderiv (some 0) (pderiv (some 1) Z)))
    (referenceUV_couplingRestriction
      (pderiv (some 0) (pderiv (some 1) (referenceUV_formalSourceLog Z))))
    hf₀ hf₁ hf₂ hf₀₁ hq hproduct hformal hvac h₀ h₁ h₂ h₀₁

end TiltedIsing.Impl.RG.Weak51

end

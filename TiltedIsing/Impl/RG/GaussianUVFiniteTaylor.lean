-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVFinitePeriodDictionary
import TiltedIsing.Impl.RG.GaussianUVYStep1LogBridge
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic

/-! # Finite-period coupling Taylor expansion on the vacuum-free disc -/

@[expose] public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters

theorem packet8UVTwoDensity_taylor_hasSum_of_disc
    {D : AdaptedInfraredCutoffData} {g δ : ℝ}
    (hVacuum : Packet8UVVacuumZeroFree D δ) (hg : |g| < δ)
    (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (n : ℤ × ℤ)
    (hSize : 8 ≤ packet8UVTorusSize D L)
    (hCut : packet7InitialRadius D ≤ gmt20NativeUVRadius N) :
    HasSum (fun j : ℕ => (g : ℂ)^j *
      (((j.factorial : ℂ)⁻¹) * iteratedDeriv j
        (fun u : ℂ => packet8UVTwoDensity D u L N ω₁ ω₂ n) 0))
      (packet8UVTwoDensity D (g : ℂ) L N ω₁ ω₂ n) := by
  classical
  let J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ := ![
    packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
    packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)]
  let f₀ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J ∅ u
  let f₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0} u
  let f₂ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {1} u
  let f₀₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0, 1} u
  let q : ℂ → ℂ := fun u => packet8UVTwoDensity D u L N ω₁ ω₂ n
  have hReadout (S : Finset (Fin 2)) (u : ℂ) :
      AnalyticAt ℂ (fun v => packet8UVMarkedMomentReadout D L N J S v) u := by
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let dim := irDim (gmt20NativeUVRadius N) L
    let B := gmt20NativeUVBareColourMap dim
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
    let H := fun i => gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
    let marked := ((S.sort (fun i j : Fin 2 => i ≤ j)).map
      (fun i => B (H i))).prod
    have hsum : AnalyticAt ℂ
        (∑ k ∈ Finset.range (4 * dim + 1), fun v : ℂ =>
          (k.factorial : ℂ)⁻¹ * v ^ k *
            gaussianCovarianceFunctional C ((B V) ^ k * marked)) u := by
      apply Finset.analyticAt_sum (𝕜 := ℂ)
      intro k hk
      have h₁ : AnalyticAt ℂ (fun _ : ℂ => (k.factorial : ℂ)⁻¹) u :=
        analyticAt_const
      have h₂ : AnalyticAt ℂ (fun v : ℂ => v ^ k) u := analyticAt_id.pow k
      have h₃ : AnalyticAt ℂ
          (fun _ : ℂ => gaussianCovarianceFunctional C ((B V) ^ k * marked)) u :=
        analyticAt_const
      convert h₁.mul (h₂.mul h₃) using 1
      ext v
      simp only [Pi.mul_apply]
      ring
    have hfun : (fun v : ℂ => packet8UVMarkedMomentReadout D L N J S v) =
        ∑ k ∈ Finset.range (4 * dim + 1), fun v : ℂ =>
          (k.factorial : ℂ)⁻¹ * v ^ k *
            gaussianCovarianceFunctional C ((B V) ^ k * marked) := by
      funext v
      simp [packet8UVMarkedMomentReadout, P, c, dim, B, V, H, C, marked,
        Finset.sum_apply]
    rw [hfun]
    exact hsum
  have hDiff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) δ) := by
    intro u hu
    have hu' : ‖u‖ < δ := by
      simpa only [mem_ball_zero_iff] using hu
    let Q : ℂ → ℂ := fun v => ((L : ℂ)^2)⁻¹ *
      (f₀₁ v / f₀ v - f₁ v * f₂ v / (f₀ v)^2)
    have hbase : scalarPart (gmt20SignedUVWeight (packet7C3Parameters D)
        packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian u J L N 0) = f₀ u := by
      change (fun t : Fin 2 → ℂ => scalarPart (gmt20SignedUVWeight
        (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian u J L N t)) 0 = f₀ u
      exact (packet8UVFourMarkedReadouts_proved D L N J u).1
    have hVacuumU : scalarPart (gmt20SignedUVWeight (packet7C3Parameters D)
        packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian u J L N 0) ≠ 0 := by
      have h := hVacuum.2 L hSize N hCut u hu'
      have heq : scalarPart (gmt20SignedUVWeight (packet7C3Parameters D)
          packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian u J L N 0) =
          scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
            (packet7InitialRadius D) packet7Gaussian u (Fin.elim0) L N (Fin.elim0)) := by
        simp [gmt20SignedUVWeight, gmt20SignedUVSourceTerm]
      rw [heq]
      exact h
    have h₀ : f₀ u ≠ 0 := by rw [← hbase]; exact hVacuumU
    have hQ : AnalyticAt ℂ Q u := by
      dsimp [Q]
      exact analyticAt_const.mul
        (((hReadout {0, 1} u).div (hReadout ∅ u) h₀).sub
          (((hReadout {0} u).mul (hReadout {1} u)).div
            ((hReadout ∅ u).pow 2) (pow_ne_zero 2 h₀)))
    have hLocal : q =ᶠ[𝓝 u] Q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
      have hv' : ‖v‖ < δ := by
        simpa only [mem_ball_zero_iff] using hv
      have hbaseV : scalarPart (gmt20SignedUVWeight (packet7C3Parameters D)
          packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian v J L N 0) = f₀ v := by
        change (fun t : Fin 2 → ℂ => scalarPart (gmt20SignedUVWeight
          (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian v J L N t)) 0 = f₀ v
        exact (packet8UVFourMarkedReadouts_proved D L N J v).1
      have hVacuumV : scalarPart (gmt20SignedUVWeight (packet7C3Parameters D)
          packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian v J L N 0) ≠ 0 := by
        have h := hVacuum.2 L hSize N hCut v hv'
        have heq : scalarPart (gmt20SignedUVWeight (packet7C3Parameters D)
            packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian v J L N 0) =
            scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
              (packet7InitialRadius D) packet7Gaussian v (Fin.elim0) L N (Fin.elim0)) := by
          simp [gmt20SignedUVWeight, gmt20SignedUVSourceTerm]
        rw [heq]
        exact h
      have h₀V : f₀ v ≠ 0 := by rw [← hbaseV]; exact hVacuumV
      change ((L : ℂ)^2)⁻¹ *
        gmt20MixedDerivative (packet8UVScalarN D v J L N) = Q v
      rw [packet8UVTwoDensity_eq_readoutQuotient_of_nonzeroVacuum D L N J v h₀V]
    exact hQ.congr hLocal.symm |>.differentiableAt.differentiableWithinAt
  have hgBall : (g : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    have hgδ : |g| < δ := hg
    have hgNorm : ‖(g : ℂ)‖ < δ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hgδ
    simpa only [mem_ball_zero_iff] using hgNorm
  have hTaylor := Complex.hasSum_taylorSeries_on_ball hDiff hgBall
  simpa only [q, sub_zero, smul_eq_mul] using hTaylor.congr_fun (fun j => by ring)

end TiltedIsing.Impl.RG.Weak51.UVPairDraft

end

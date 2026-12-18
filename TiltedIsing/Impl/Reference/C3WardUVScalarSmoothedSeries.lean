-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalarFiniteTest
public import TiltedIsing.Impl.Reference.C3WardUVAbsolute
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # The actual two-label UV scalar as a smoothed Fourier series -/

public section

open Filter Metric MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- At each transported cutoff the ordinary activity-disc guard evaluates
the two-label scalar logarithm as its signed coupling series with the two
periodized profiles. Each term uses the full smoothed UV measure and
divides by the same Gaussian multiplier. -/
theorem packet7C3WardUVScalar_smoothed_hasSum_of_vacuum
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (ω : Fin 2 → ℤˣ) (Jhat : Fin 2 → (ℝ × ℝ) → ℂ)
    (S : Fin 2 → Finset (ℤ × ℤ)) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    let T := s*L
    let hT := mul_pos hs hL
    let N : ℤ := (M : ℤ)+k+1
    let a i := packet7C3WardPeriodizedFourier G L (Jhat i)
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g (ω i))
    let W := packet7C3WardUVWeight G g L N (ω 0) (ω 1) (a 0) (a 1)
    1 ≤ T → (∀ i p, p ∉ S i → a i p = 0) →
    (∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian (x*g) L N) ≠ 0) →
    HasSum (fun r =>
      ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (2 : ℂ) *
        ∑ p ∈ S 0, ∑ q ∈ S 1, (a 0 p * a 1 q) *
          (if p+q = 0 then (T : ℂ)^2 *
            ((∫ᵛ y, referenceUV_densityPhase T (-q) (referenceUV_toSquareTorus T y)
              ∂[ContinuousLinearMap.mul ℝ ℂ;
                nativeUVC3TopSmoothed T s hT hs top M r (fun i => decide (ω i = 1))]) /
                gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) T (-q))
          else 0)) (scalarPart W.mixedLog) := by
  intro s c P T hT N a A W hTside ha hVac
  have hW : scalarPart W.ordinary ≠ 0 := by
    have h := hVac 1 (by norm_num [mem_closedBall_zero_iff])
    rwa [one_mul] at h
  obtain ⟨h₁, h₂⟩ := packet7C3WardUVPartition_summable_of_vacuum G g L N ω a hVac
  have hsum := packet7C3WardUVWeight_mixedLog_hasSum_of_summable G g L N ω a hW h₁ h₂ ∅
  obtain ⟨_, _, _, _, _, _, HP⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hV := HP T hT hTside
  refine hsum.congr_fun ?_
  intro r
  exact (packet7C3WardUVOrder_empty_finiteFourierPair G g L hL k hs hk top M hM htop
    ω S a ha r hV.continuous hV.even).symm

end TiltedIsing.Impl.Reference

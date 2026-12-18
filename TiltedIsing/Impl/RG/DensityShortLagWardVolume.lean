-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagClosedProbe

public section

open Filter Finset MeasureTheory Metric Set
open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Moving signed columns give the scalar majorant on the chosen native
disc. The analytic tested terminal sum and the real Ward identity
supply the tested identity at complex coupling on that same disc. -/
theorem Packet8ShortLagWardDataOn.of_movingColumns_and_realOverlap
    {ι : Type*} {D : ι → AdaptedInfraredCutoffData} {rho : ι → ℤˣ → ℂ → ℂ}
    {r rNative R s : ℝ} (hr : 0 < r) (hle : r ≤ rNative) (hR : 0 < R) (hs : 0 < s)
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ)
    (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ)
    (hDensity : ∀ i w g, g ∈ ball (0 : ℂ) rNative → ∀ j,
      Tendsto (fun L : ℝ => nativeFiniteDensity (D i) g w L j) atTop
        (𝓝 (packet7C3ComplexDensity (D i) g j w)))
    (hUV : ∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (uv i w g) (ball 0 R))
    (hShell : ∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R))
    (hAmplitude : ∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (A i w g) (ball 0 R) ∧ A i w g 0 ≠ 0)
    (hMoving : ∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ < 1 →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ (SL initialL : ℝ → ℕ → (ℝ × ℝ) → ℂ)
        (columnL : ℝ → ℕ → ℕ → (ℝ × ℝ) → ℂ)
        (initial : ℕ → (ℝ × ℝ) → ℂ) (column : ℕ → ℕ → (ℝ × ℝ) → ℂ),
        (∀ j p, p ∈ ball 0 R → Tendsto (fun L => SL L j p) atTop (𝓝 (S i w g j p))) ∧
        (∀ j p, p ∈ ball 0 R → Tendsto (fun L => initialL L j p) atTop (𝓝 (initial j p))) ∧
        (∀ j t, t ≤ j → ∀ p, p ∈ ball 0 R →
          Tendsto (fun L => columnL L j t p) atTop (𝓝 (column j t p))) ∧
        (∀ j p, p ∈ ball 0 R → ∀ᶠ L in atTop, SL L j p = initialL L j p +
          ∑ t ∈ range (j+1), nativeFiniteDensity (D i) g w L t * columnL L j t p) ∧
        (∀ j p, p ∈ ball 0 R → ∀ᶠ L in atTop, ‖initialL L j p‖ ≤ B * decay (1/4)^j) ∧
        (∀ j t, t ≤ j → ∀ p, p ∈ ball 0 R → ∀ᶠ L in atTop,
          ‖columnL L j t p‖ ≤ B * decay (1/4)^(j-t)))
    (hTests : ∀ i w (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
      let χ : ℝ := ((w : ℤˣ) : ℤ)
      ∃ terminal₀ : ℂ → ℂ, AnalyticOnNhd ℂ terminal₀ (ball 0 r) ∧
        (∀ g ∈ ball (0 : ℂ) r, HasSum (fun j => ∫ p, φ p • S i w g j p) (terminal₀ g)) ∧
        AnalyticOnNhd ℂ (fun g => ∫ p, φ p • uv i w g p) (ball 0 r) ∧
        AnalyticOnNhd ℂ (fun g => ∫ p, φ p •
          (A i w g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))) (ball 0 r))
    (hReal : ∀ i w (g : ℝ), |g| < s →
      TestedShellWardIdentity R (((w : ℤˣ) : ℤ) : ℝ) (uv i w g) (S i w g) (A i w g)) :
    Packet8ShortLagWardDataOn D rNative rho := by
  refine ⟨r, R, hr, hle, hR, uv, A, S, hUV, hShell, ?_, ?_⟩
  · intro i w g hg hContract
    obtain ⟨B, hB, SL, initialL, columnL, initial, column, hSL, hIL, hCL, hSigned, hIB, hCB⟩ :=
      hMoving i w g hg hContract
    exact scalarColumns_of_signedVolumeLimits hB (fun L => nativeFiniteDensity (D i) g w L)
      SL initialL columnL (hDensity i w g (ball_subset_ball hle hg)) hSL hIL hCL hSigned hIB hCB
  · intro i w g hg
    refine ⟨(hAmplitude i w g hg).1, (hAmplitude i w g hg).2, ?_⟩
    apply testedShellWardIdentity_of_real_overlap hr hs _ (hReal i w) g hg
    intro φ hφ hCompact hSupport
    obtain ⟨terminal₀, hAnalytic, hSum, huv, hrhs⟩ := hTests i w φ hφ hCompact hSupport
    refine ⟨(huv.add hAnalytic).congr isOpen_ball ?_, hrhs⟩
    intro z hz
    change (∫ p, φ p • uv i w z p) + terminal₀ z =
      (∫ p, φ p • uv i w z p) + ∑' j, ∫ p, φ p • S i w z j p
    rw [(hSum z hz).tsum_eq]

end TiltedIsing.Impl.RG.Weak51

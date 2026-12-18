-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCalibratedAnalytic
public import TiltedIsing.Impl.Reference.C3WardFixedPeriodSplit
import TiltedIsing.Impl.Reference.C3WardSelectedLabelledLimit
import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard

/-! # The real Ward limit through a fixed absorbed prefix

The full fixed-period value comes from the internal Ward transfer.
On each guarded period the UV scalar in the decomposition is the
limit of the actual two-label logarithmic coefficient.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Insert the internal two-label transfer into the native fixed-stop
identity. Only the four positive-even coordinate limits and the
vacuum and kinetic guards of the retained history are needed at the
fixed stop. The UV vacuum guard and the full UV-first limit follow
from the selected chart estimates for all sufficiently large periods. -/
theorem packet7C3WardSelectedFixedStop_of_coordinates_and_guards
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let A := packet7C3Parameters G
    ∃ ε > (0 : ℝ), ∀ (g : ℝ), ‖(g : ℂ) / (A.discriminant : ℂ)‖ < ε →
      ∀ (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
        let φ p := Jhat₁ (A.chart (-p)) * Jhat₂ (A.chart p)
        Continuous φ → HasCompactSupport φ → φ 0 = 0 →
        let a₁ L := packet7C3WardPeriodizedFourier G L Jhat₁
        let a₂ L := packet7C3WardPeriodizedFourier G L Jhat₂
        let W (L : Set.Ici (1 : ℝ)) N := packet7C3WardUVWeight G g L.val N ω₁ ω₂ (a₁ L.val) (a₂ L.val)
        let W' (L : Set.Ici (1 : ℝ)) (N : ℕ) := packet7C3WardZeroStopWeights G g L.val N ω₁ ω₂ Jhat₁ Jhat₂
        let Uv (L : Set.Ici (1 : ℝ)) := limUnder atTop fun N : ℕ => scalarPart (W' L N).1.mixedLog
        let c := packet7InitialRadius G
        let V := gmt20NativePotential A packet7C3UVProfile c packet7Gaussian g
        let B (L : Set.Ici (1 : ℝ)) := packet7C3WardAbsorbedMarks G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val)
        let z k := A.scalarRatio (limitLocalValues c (V k))
        let T (L : Set.Ici (1 : ℝ)) k := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L.val k)
          (V k L.val) (B L k)
        ∃ F : Set.Ici (1 : ℝ) → ℂ,
          Tendsto F atTop (𝓝 (packet7C3WardTestedPlaneValue G P ω₁ ω₂ φ g)) ∧
          ∀ H : ℕ, ∀ᶠ L in atTop,
            (∀ S, 2 ≤ S.card → Even S.card →
              ∃ d, Tendsto (fun N => (basis _).coord S (logNormalized (W L N).ordinary)) atTop (𝓝 d)) →
            (∀ S, 2 ≤ S.card → Even S.card →
              ∃ d, Tendsto (fun N => (basis _).coord S (W L N).normalizedMarks.1) atTop (𝓝 d)) →
            (∀ S, 2 ≤ S.card → Even S.card →
              ∃ d, Tendsto (fun N => (basis _).coord S (W L N).normalizedMarks.2.1) atTop (𝓝 d)) →
            (∀ S, 2 ≤ S.card → Even S.card →
              ∃ d, Tendsto (fun N => (basis _).coord S (W L N).normalizedMarks.2.2) atTop (𝓝 d)) →
            (∀ k < H, ‖z k‖ < 1 ∧ scalarPart (packet7C3WardAbsorbedWeight G g L.val k (B L k)).ordinary ≠ 0) →
            (∀ k ≤ H, scalarPart (T L k).ordinary ≠ 0) →
            Tendsto (fun N : ℕ => scalarPart (W' L N).1.mixedLog) atTop (𝓝 (Uv L)) ∧
            F L = Uv L +
              (∑ k ∈ Finset.range H, packet7C3WardTestedShellScalar G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val) k) +
              packet7C3WardTestedTerminalScalar G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val) H := by
  intro A
  obtain ⟨ε, hε, H⟩ := packet7C3WardSelectedZeroStop_labelledTestedNestedLimit G hχ P
  obtain ⟨ε₀, hε₀, L₀, H₀⟩ := packet7C3WardZeroStop_uvGuard_eventually G
  refine ⟨min ε ε₀, lt_min hε hε₀, ?_⟩
  intro g hg ω₁ ω₂ Jhat₁ Jhat₂ φ hφ hc hzero a₁ a₂ W W' Uv c V B z T
  obtain ⟨F, hFull, hVol⟩ := H g (hg.trans_le (min_le_left _ _)) ω₁ ω₂ Jhat₁ Jhat₂ hφ hc hzero
  refine ⟨F, hVol, fun H => ?_⟩
  filter_upwards [hFull, eventually_ge_atTop (⟨max 1 L₀, le_max_left _ _⟩ : Set.Ici (1 : ℝ))]
    with L hL hL₀
  intro hOrd hLeft hRight hMixed hShell hTerminal
  have hUvGuard := H₀ g (hg.le.trans (min_le_right _ _)) L.val
    ((le_max_right 1 L₀).trans hL₀) ω₁ ω₂ Jhat₁ Jhat₂
  exact packet7C3WardFixedPeriod_split_of_fullLimit_and_coordinateLimits G g L.val
    (zero_lt_one.trans_le L.property) ω₁ ω₂ Jhat₁ Jhat₂ (F L) H
    hOrd hLeft hRight hMixed hUvGuard hShell hTerminal hL

end TiltedIsing.Impl.Reference

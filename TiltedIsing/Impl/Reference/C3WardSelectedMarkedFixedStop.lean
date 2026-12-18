-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardSelectedFixedStop
import TiltedIsing.Impl.Reference.C3WardNormalizedCutoff
import Mathlib.Tactic

/-! # Ward transfer with the three UV marked limits supplied -/

public section

open Filter MeasureTheory Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Compactly supported Fourier profiles on the selected chart supply
the three normalized marked limits before applying the guarded
two-label fixed-stop transfer. -/
theorem packet7C3WardSelectedFixedStop_of_ordinaryCoordinates_and_guards
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let A := packet7C3Parameters G
    ∃ ε > (0 : ℝ), ∀ (g : ℝ), ‖(g : ℂ) / (A.discriminant : ℂ)‖ < ε →
      ∀ (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
        HasCompactSupport Jhat₁ → HasCompactSupport Jhat₂ →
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
            (∀ k < H, ‖z k‖ < 1 ∧ scalarPart (packet7C3WardAbsorbedWeight G g L.val k (B L k)).ordinary ≠ 0) →
            (∀ k ≤ H, scalarPart (T L k).ordinary ≠ 0) →
            Tendsto (fun N : ℕ => scalarPart (W' L N).1.mixedLog) atTop (𝓝 (Uv L)) ∧
            F L = Uv L +
              (∑ k ∈ Finset.range H, packet7C3WardTestedShellScalar G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val) k) +
              packet7C3WardTestedTerminalScalar G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val) H := by
  intro A
  obtain ⟨ε₀, hε₀, H₀⟩ := packet7C3WardSelectedFixedStop_of_coordinates_and_guards G hχ P
  obtain ⟨r, hr, L₀, H⟩ := packet7C3WardUVWeight_normalizedMarks_coord_tendsto G
  let Δ := ‖(A.discriminant : ℂ)‖
  have hΔ : 0 < Δ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr A.discriminant_pos.ne')
  refine ⟨min ε₀ (r / Δ), lt_min hε₀ (div_pos hr hΔ), ?_⟩
  intro g hg ω₁ ω₂ Jhat₁ Jhat₂ hc₁ hc₂ φ hφ hc hzero a₁ a₂ W W' Uv c V B z T
  obtain ⟨F, hF, hSplit⟩ := H₀ g (hg.trans_le (min_le_left _ _)) ω₁ ω₂ Jhat₁ Jhat₂ hφ hc hzero
  let ω : Fin 2 → ℤˣ := ![ω₁, ω₂]
  let Jhat : Fin 2 → (ℝ × ℝ) → ℂ := ![Jhat₁, Jhat₂]
  have hJhat (i : Fin 2) : HasCompactSupport (Jhat i) := by
    fin_cases i
    · exact hc₁
    · exact hc₂
  have hg' : (g : ℂ) ∈ ball 0 r := by
    have h := hg.trans_le (min_le_right _ _)
    rw [norm_div] at h
    rw [mem_ball_zero_iff]
    exact (div_lt_div_iff_of_pos_right hΔ).mp h
  refine ⟨F, hF, fun j => ?_⟩
  filter_upwards [hSplit j, eventually_ge_atTop (⟨max 1 L₀, le_max_left _ _⟩ : Set.Ici (1 : ℝ))]
    with L hL hL₀
  intro hOrd hShell hTerminal
  have hL₀' : L₀ ≤ L.val := (le_max_right _ _).trans hL₀
  refine hL hOrd (fun u hu _ => ?_) (fun u hu _ => ?_) (fun u hu _ => ?_) hShell hTerminal
  · simpa only [if_pos (rfl : (0 : Fin 2) = 0), ite_true, show ω 0 = ω₁ from rfl, show ω 1 = ω₂ from rfl,
      show Jhat 0 = Jhat₁ from rfl, show Jhat 1 = Jhat₂ from rfl] using
      (H L.val hL₀' ω Jhat hJhat u hu g hg').1 0
  · simpa only [if_neg (by decide : (1 : Fin 2) ≠ 0), show ω 0 = ω₁ from rfl, show ω 1 = ω₂ from rfl,
      show Jhat 0 = Jhat₁ from rfl, show Jhat 1 = Jhat₂ from rfl] using
      (H L.val hL₀' ω Jhat hJhat u hu g hg').1 1
  · exact (H L.val hL₀' ω Jhat hJhat u hu g hg').2

end TiltedIsing.Impl.Reference

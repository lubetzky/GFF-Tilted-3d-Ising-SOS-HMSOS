-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardSelectedMarkedFixedStop
import TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Tactic

/-! # The fixed-stop Ward transfer with all UV coordinate limits supplied -/

public section

open Filter MeasureTheory Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem wardOrdinaryCoordinates_eventually (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
        ∀ u : Finset (Fin (4*irDim c L.val)),
          ∃ d, Tendsto (fun N : ℤ => (basis _).coord u
            (logNormalized (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L.val N)))
            atTop (𝓝 d) := by
  intro P c
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVWeight_ordinary_coord_tendsto G
  obtain ⟨hs, _, _, _, _⟩ := packet7C3_selectedTopCarrier G
  let s := c / 2
  refine ⟨γ, hγ, fun g hg => ?_⟩
  filter_upwards [eventually_ge_atTop (⟨max 1 s⁻¹, le_max_left _ _⟩ : Set.Ici (1 : ℝ))]
    with L hLarge
  have hside : 1 ≤ s * L.val := by
    have h := (le_max_right (1 : ℝ) s⁻¹).trans hLarge
    rw [inv_eq_one_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
  exact fun u => ⟨_, H L.val (zero_lt_one.trans_le L.property) hside g hg u⟩

/-- The selected absorbed prefix through `H` has guarded kinetic
ratios, shell vacua and terminal vacua on the same finite period. -/
@[expose] def Packet7C3WardRetainedGuards
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (H : ℕ) : Prop :=
  let A := packet7C3Parameters G
  let c := packet7InitialRadius G
  let V := gmt20NativePotential A packet7C3UVProfile c packet7Gaussian g
  let B := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
  let z k := A.scalarRatio (limitLocalValues c (V k))
  let T k := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L k) (V k L) (B k)
  (∀ k < H, ‖z k‖ < 1 ∧ scalarPart (packet7C3WardAbsorbedWeight G g L k (B k)).ordinary ≠ 0) ∧
    ∀ k ≤ H, scalarPart (T k).ordinary ≠ 0

/-- All four UV coordinate limits are supplied on one disc before the
period, stop and labels. The retained kinetic and vacuum guards are
the hypotheses on the fixed absorbed history. -/
theorem packet7C3WardSelectedFixedStop_of_retainedGuards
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
        let W' (L : Set.Ici (1 : ℝ)) (N : ℕ) := packet7C3WardZeroStopWeights G g L.val N ω₁ ω₂ Jhat₁ Jhat₂
        let Uv (L : Set.Ici (1 : ℝ)) := limUnder atTop fun N : ℕ => scalarPart (W' L N).1.mixedLog
        ∃ F : Set.Ici (1 : ℝ) → ℂ,
          Tendsto F atTop (𝓝 (packet7C3WardTestedPlaneValue G P ω₁ ω₂ φ g)) ∧
          ∀ H : ℕ, ∀ᶠ L in atTop,
            Packet7C3WardRetainedGuards G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val) H →
            Tendsto (fun N : ℕ => scalarPart (W' L N).1.mixedLog) atTop (𝓝 (Uv L)) ∧
            F L = Uv L +
              (∑ k ∈ Finset.range H, packet7C3WardTestedShellScalar G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val) k) +
              packet7C3WardTestedTerminalScalar G g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val) H := by
  intro A
  obtain ⟨ε, hε, H⟩ := packet7C3WardSelectedFixedStop_of_ordinaryCoordinates_and_guards G hχ P
  obtain ⟨γ, hγ, H₀⟩ := wardOrdinaryCoordinates_eventually G
  refine ⟨min ε γ, lt_min hε hγ, ?_⟩
  intro g hg ω₁ ω₂ Jhat₁ Jhat₂ hc₁ hc₂ φ hφ hc hzero a₁ a₂ W' Uv
  obtain ⟨F, hF, hSplit⟩ :=
    H g (hg.trans_le (min_le_left _ _)) ω₁ ω₂ Jhat₁ Jhat₂ hc₁ hc₂ hφ hc hzero
  have hUV := H₀ g (hg.trans_le (min_le_right _ _))
  refine ⟨F, hF, fun j => ?_⟩
  filter_upwards [hSplit j, hUV] with L hL hOrd
  intro hGuard
  exact hL (fun u _ _ => hOrd u) hGuard.1 hGuard.2

end TiltedIsing.Impl.Reference

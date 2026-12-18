-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardRetainedVacuumLimit
public import TiltedIsing.Impl.Reference.C3WardUVScalarVolume

/-! # Volume limit of the zero-stop and guarded Ward prefix readouts

The full two-label transfer and the contact-inclusive UV scalar have
separate UV-first limits. Subtracting the UV scalar gives the retained
zero-stop limit and the limit of every guarded prefix with its terminal.
-/

public section

open Filter MeasureTheory Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- In the original chart the actual two-labelled zero-stop readout has
the tested plane limit given by the Ward multiplier minus the smoothed
UV scalar. At every guarded fixed stop the sum of the prefix and its
terminal has the same volume limit, on the same coupling disc. -/
theorem packet7C3WardSelectedPrefix_volume_of_shellGuards
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let A := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ ε > 0, ∀ ω : Fin 2 → ℤˣ, ∃ Vuv : ℕ → VectorMeasure (ℝ × ℝ) ℂ,
      (∀ r, IsFiniteMeasure (Vuv r).variation) ∧
      (∀ φ : (ℝ × ℝ) → ℂ, Continuous φ → HasCompactSupport φ →
        AnalyticOnNhd ℂ (fun g : ℂ => ∑' r, (g / (A.discriminant : ℂ))^r *
          ∫ᵛ y, packet7C3WardUVPlaneTest (c/2) φ y ∂[ContinuousLinearMap.mul ℝ ℂ; Vuv r])
          (ball 0 (ε * ‖(A.discriminant : ℂ)‖ / 2))) ∧
      ∀ (g : ℝ), ‖(g : ℂ) / (A.discriminant : ℂ)‖ < ε →
      ∀ (Jhat : Fin 2 → (ℝ × ℝ) → ℂ), (∀ i, HasCompactSupport (Jhat i)) →
      let φ p := Jhat 0 (A.chart (-p)) * Jhat 1 (A.chart p)
      Continuous φ → HasCompactSupport φ → φ 0 = 0 →
      let B := ContinuousLinearMap.mul ℝ ℂ
      let a i (L : Set.Ici (1 : ℝ)) := packet7C3WardPeriodizedFourier G L.val (Jhat i)
      let W (L : Set.Ici (1 : ℝ)) (N : ℕ) :=
        packet7C3WardZeroStopWeights G g L.val N (ω 0) (ω 1) (Jhat 0) (Jhat 1)
      let uv (L : Set.Ici (1 : ℝ)) := limUnder atTop (fun N : ℕ => scalarPart (W L N).1.mixedLog)
      let z := (g : ℂ) / (A.discriminant : ℂ)
      let C := (∏ i, packet7C3WardLabelCalibration G g (ω i)) * 2
      let planeUV := C * ∑' r, z^r * ∫ᵛ y, packet7C3WardUVPlaneTest (c/2) φ y ∂[B; Vuv r]
      let S (L : Set.Ici (1 : ℝ)) j :=
        packet7C3WardTestedShellScalar G g L.val (ω 0) (ω 1) (a 0 L) (a 1 L) j
      let T (L : Set.Ici (1 : ℝ)) H :=
        packet7C3WardTestedTerminalScalar G g L.val (ω 0) (ω 1) (a 0 L) (a 1 L) H
      let plane := packet7C3WardTestedPlaneValue G P (ω 0) (ω 1) φ g - planeUV
      Tendsto uv atTop (𝓝 planeUV) ∧ Tendsto (fun L => T L 0) atTop (𝓝 plane) ∧
        ∀ H : ℕ,
          (∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
            let V := gmt20NativePotential A packet7C3UVProfile c packet7Gaussian g
            let M := packet7C3WardAbsorbedMarks G g L.val (ω 0) (ω 1) (a 0 L) (a 1 L)
            ∀ k < H, ‖A.scalarRatio (limitLocalValues c (V k))‖ < 1 ∧
              scalarPart (packet7C3WardAbsorbedWeight G g L.val k (M k)).ordinary ≠ 0) →
          Tendsto (fun L => (∑ k ∈ Finset.range H, S L k) + T L H) atTop (𝓝 plane) := by
  intro A c
  let Δ := (A.discriminant : ℂ)
  have hΔ : 0 < ‖Δ‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr A.discriminant_pos.ne')
  obtain ⟨ε, hε, hFixed⟩ := packet7C3WardSelectedFixedStop_of_retainedGuards G hχ P
  obtain ⟨γ, hγ, hUV⟩ := packet7C3WardUVScalar_iteratedPlane_with_analyticRaw G
  obtain ⟨r, hr, L₀, hGuard⟩ := packet7C3WardRetainedGuards_of_shellGuards G hχ P
  let ε' := min ε (min γ (r / ‖Δ‖))
  refine ⟨ε', lt_min hε (lt_min hγ (div_pos hr hΔ)), ?_⟩
  intro ω
  obtain ⟨Vuv, hVuv, hRaw, hVol⟩ := hUV ω
  have hεγ : ε' ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have hRawBall : ball (0 : ℂ) (ε' * ‖Δ‖ / 2) ⊆ ball 0 (γ * ‖Δ‖ / 2) :=
    ball_subset_ball (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hεγ hΔ.le) (by norm_num))
  refine ⟨Vuv, hVuv, fun φ hφ hc => (hRaw φ hφ hc).mono hRawBall, ?_⟩
  intro g hg Jhat hc φ hφ hcompact hφ₀ B a W uv z C planeUV S T plane
  have hgBall : (g : ℂ) ∈ ball 0 r := by
    apply mem_ball_zero_iff.mpr
    have h := hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [norm_div] at h
    exact (div_lt_div_iff_of_pos_right hΔ).mp h
  obtain ⟨F, hF, hSplit⟩ := hFixed g (hg.trans_le (min_le_left _ _))
    (ω 0) (ω 1) (Jhat 0) (Jhat 1) (hc 0) (hc 1) hφ hcompact hφ₀
  have hU : Tendsto uv atTop (𝓝 planeUV) :=
    hVol (g : ℂ) (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))) Jhat hc hφ hcompact
  have hPrefix (H : ℕ)
      (hShell : ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
        let V := gmt20NativePotential A packet7C3UVProfile c packet7Gaussian g
        let M := packet7C3WardAbsorbedMarks G g L.val (ω 0) (ω 1) (a 0 L) (a 1 L)
        ∀ k < H, ‖A.scalarRatio (limitLocalValues c (V k))‖ < 1 ∧
          scalarPart (packet7C3WardAbsorbedWeight G g L.val k (M k)).ordinary ≠ 0) :
      Tendsto (fun L => (∑ k ∈ Finset.range H, S L k) + T L H) atTop (𝓝 plane) := by
    refine (hF.sub hU).congr' ?_
    filter_upwards [hSplit H, hShell,
      eventually_ge_atTop (⟨max 1 L₀, le_max_left _ _⟩ : Set.Ici (1 : ℝ))] with L hL hS hLarge
    have hG := hGuard L.val ((le_max_right _ _).trans hLarge) g hgBall
      (ω 0) (ω 1) (a 0 L) (a 1 L) H hS
    change F L - uv L = _
    rw [(hL hG).2, add_assoc, add_sub_cancel_left]
  refine ⟨hU, ?_, hPrefix⟩
  have hZero := hPrefix 0 (Eventually.of_forall fun _ _ hk => (Nat.not_lt_zero _ hk).elim)
  simpa only [Finset.range_zero, Finset.sum_empty, zero_add] using hZero

end TiltedIsing.Impl.Reference

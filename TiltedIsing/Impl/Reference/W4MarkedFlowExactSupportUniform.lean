-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedExactSupport
public import TiltedIsing.Impl.Reference.W4MarkedPiecesUniform
public import TiltedIsing.Impl.Reference.W1MarkedRawSeedNormUniform
public import TiltedIsing.Impl.Reference.W4MarkedSumsZeroSelected
import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import Mathlib.Tactic

/-! # Exact momentum support of the marked flow at shell one, uniformly in the chart

`markedFlow_exactMomentumSupport_one` carries the norm cap `hJ` of the normalized marked seed at
shell zero as a hypothesis and its coupling disc depends on the chart and on the marked colour.
Here the cap is proved, uniformly in the selected chart and in the colour, from
`markedUVRaw_normAt_bound_uniform` and the lower bound `95 / 96` of `‖nativeDivisor G g 0‖` on the
disc of small first ratio; the exponent `κ` has to be at most a threshold `η` chosen after the
degree weight `ρ`, before the chart.  Combined with the chart-uniform exact support of the raw
marked seed (`markedUVRaw_exactMomentumSupport_uniform`) this gives one disc and one threshold
for all selected charts and both colours, and no hypothesis on the marked seed. -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- **The raw marked seed cap of `markedUVRaw_normAt_bound_uniform`, for both colours.**  One
threshold `η`, one coupling radius `R` and one cap `M` serve both marked colours and all selected
charts of the member. -/
theorem markedUVRaw_normAt_bound_uniform_colours
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η R M : ℝ, 0 < η ∧ 0 < R ∧ 0 ≤ M ∧
      ∀ (w : ℤˣ) (i : W.weights × DressedSourceParameter s.val b),
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ η → ∀ g ∈ ball (0 : ℂ) R,
        (markedUVRaw (packet7C3SelectedChart P i) g w).normAt κ ρ
          (infraredScale (packet7C3SelectedChart P i).shell 0) ≤ ENNReal.ofReal M := by
  obtain ⟨η₁, R₁, M₁, hη₁, hR₁, hM₁, h₁⟩ := markedUVRaw_normAt_bound_uniform P hsupport 1 ρ hρ
  obtain ⟨η₂, R₂, M₂, hη₂, hR₂, hM₂, h₂⟩ := markedUVRaw_normAt_bound_uniform P hsupport (-1) ρ hρ
  refine ⟨min η₁ η₂, min R₁ R₂, max M₁ M₂, lt_min hη₁ hη₂, lt_min hR₁ hR₂,
    hM₁.trans (le_max_left _ _), fun w i κ hκ hκη g hg => ?_⟩
  rcases Int.units_eq_one_or w with rfl | rfl
  · exact (h₁ i κ hκ (hκη.trans (min_le_left _ _)) g
      (ball_subset_ball (min_le_left _ _) hg)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact (h₂ i κ hκ (hκη.trans (min_le_right _ _)) g
      (ball_subset_ball (min_le_right _ _) hg)).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- **The norm cap `hJ` of the normalized raw marked seed at shell zero, uniformly in the chart.**
For every degree weight `ρ > 0` there are a threshold `η`, a coupling radius `d` and a cap `M`,
depending only on the member and on `ρ`, such that for every selected chart, both marked colours,
every `0 ≤ κ ≤ η` and every coupling of modulus below `d` the normalization of `markedUVRaw` by
`nativeDivisor G g 0` has norm at most `M` at `(κ, ρ)` and the shell-zero scale.  This discharges
the hypothesis `hJ` of `markedFlow_exactMomentumSupport_one`. -/
theorem markedUVRaw_normalize_normAt_le_uniform
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η d M : ℝ, 0 < η ∧ 0 < d ∧ 0 ≤ M ∧
      ∀ (w : ℤˣ) (i : W.weights × DressedSourceParameter s.val b),
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ η → ∀ g ∈ ball (0 : ℂ) d,
        ((markedUVRaw (packet7C3SelectedChart P i) g w).normalize
          (nativeDivisor (packet7C3SelectedChart P i) g 0)).normAt κ ρ
          (infraredScale (packet7C3SelectedChart P i).shell 0) ≤ ENNReal.ofReal M := by
  obtain ⟨η, R, M, hη, hR, hM, h⟩ :=
    markedUVRaw_normAt_bound_uniform_colours P hsupport (ρ * (17 / 16)) (by positivity)
  obtain ⟨r, hr, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  refine ⟨η, min R r, M, hη, lt_min hR hr, hM, fun w i κ hκ hκη g hg => ?_⟩
  have hσ : 0 < infraredScale (packet7C3SelectedChart P i).shell 0 :=
    div_pos (packet7C3SelectedChart P i).shell.dStar.property (by positivity)
  have hζ := nativeDivisor_zero_inv_norm_le (packet7C3SelectedChart P i) g
    (hratio i g (ball_subset_ball (min_le_right _ _) hg))
  exact (normalize_normAt_le_of_degree_reserve _ _ hρ.le hσ.le (by norm_num) hζ).trans
    (h w i κ hκ hκη g (ball_subset_ball (min_le_left _ _) hg))

/-- **Exact momentum support of `markedFlow … 1` with the raw marked seed, uniformly in the chart
and without a hypothesis on the marked seed.**  Fix a member `P` and a degree weight `ρ > 0`.
There are a threshold `η` for the exponent `κ` and a coupling radius `d`, depending only on `P` and
`ρ`, such that for every selected chart, both marked colours, every ordinary endpoint family `ν`,
every coupling in the disc of radius `d` and every `0 < κ ≤ η`, the marked flow with seed
`markedUVRaw` has exact momentum support on the carrier of shell one, under the shell bounds and the
norm cap at shell zero of the ordinary step and the exact support of the ordinary input.  The
marked seed enters through no hypothesis: its exact support is
`markedUVRaw_exactMomentumSupport_uniform`, its cap is `markedUVRaw_normalize_normAt_le_uniform`
and the first ratio bound `‖ratio‖ ≤ 1 / 96` is built into the disc. -/
theorem markedFlow_exactMomentumSupport_one_uniform
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η d : ℝ, 0 < η ∧ 0 < d ∧ ∀ (w : ℤˣ) (G : AdaptedInfraredCutoffData),
    (∃ i : W.weights × DressedSourceParameter s.val b, G = packet7C3SelectedChart P i) →
    ∀ ν : ℂ → OrdinaryEndpoint, ∀ g ∈ ball (0 : ℂ) d,
    ∀ {κ c₁ cΓ x : ℝ}, 0 < κ → κ ≤ η → 0 ≤ x → c₁ / cΓ * x ≤ 1 →
    (packet7C3SampledOrdinarySeed G (ν g)
      (1 + packet7C3SelectedNativeRatios G g 0)).ExactMomentumSupport
        (jetEnlargedSamplingRadius G 0) →
    (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing G (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true 0))
      κ (infraredScale G.shell 0) c₁ cΓ) →
    (bulk G ν g 0).normAt κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal x →
    (markedFlow G ν (markedUVRaw G) g w 1).ExactMomentumSupport
      (jetEnlargedSamplingRadius G 1) := by
  obtain ⟨η, d₁, M, hη, hd₁, hM, hJ⟩ := markedUVRaw_normalize_normAt_le_uniform P hsupport ρ hρ
  obtain ⟨d₂, hd₂, hIm⟩ := markedUVRaw_exactMomentumSupport_uniform P
  obtain ⟨r, hr, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  refine ⟨η, min d₁ (min d₂ r), hη, lt_min hd₁ (lt_min hd₂ hr), ?_⟩
  rintro w G ⟨i, rfl⟩ ν g hg κ c₁ cΓ x hκ hκη hx hsmall hI hreserve hS hV
  have hg₁ : g ∈ ball (0 : ℂ) d₁ := ball_subset_ball (min_le_left _ _) hg
  have hg₂ : g ∈ ball (0 : ℂ) d₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hg
  have hg₃ : g ∈ ball (0 : ℂ) r :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hg
  exact markedFlow_exactMomentumSupport_one_of_shellBounds (packet7C3SelectedChart P i) ν
    (markedUVRaw (packet7C3SelectedChart P i)) g w hκ hρ hx hM hsmall hI (hIm w i g hg₂)
    ((hratio i g hg₃).trans_lt (by norm_num)) hreserve hS hV (hJ w i κ hκ.le hκη g hg₁)

/-- **The same for the normalized selected marked endpoint
`packet7C3SelectedMarkedUVEndpoint`.**  The cap of the normalized endpoint is the cap of the raw
seed times the norm of the inverse outgoing density, which is finite for every coupling. -/
theorem markedFlow_selectedEndpoint_exactMomentumSupport_one_uniform
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η d : ℝ, 0 < η ∧ 0 < d ∧ ∀ (w : ℤˣ) (G : AdaptedInfraredCutoffData),
    (∃ i : W.weights × DressedSourceParameter s.val b, G = packet7C3SelectedChart P i) →
    ∀ ν : ℂ → OrdinaryEndpoint, ∀ g ∈ ball (0 : ℂ) d,
    ∀ {κ c₁ cΓ x : ℝ}, 0 < κ → κ ≤ η → 0 ≤ x → c₁ / cΓ * x ≤ 1 →
    (packet7C3SampledOrdinarySeed G (ν g)
      (1 + packet7C3SelectedNativeRatios G g 0)).ExactMomentumSupport
        (jetEnlargedSamplingRadius G 0) →
    (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing G (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true 0))
      κ (infraredScale G.shell 0) c₁ cΓ) →
    (bulk G ν g 0).normAt κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal x →
    (markedFlow G ν (packet7C3SelectedMarkedUVEndpoint G) g w 1).ExactMomentumSupport
      (jetEnlargedSamplingRadius G 1) := by
  obtain ⟨η, d₁, M, hη, hd₁, hM, hRaw⟩ :=
    markedUVRaw_normAt_bound_uniform_colours P hsupport (ρ * (17 / 16)) (by positivity)
  obtain ⟨d₂, hd₂, hIm⟩ := packet7C3SelectedMarkedUVEndpoint_exactMomentumSupport_uniform P
  obtain ⟨r, hr, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  refine ⟨η, min d₁ (min d₂ r), hη, lt_min hd₁ (lt_min hd₂ hr), ?_⟩
  rintro w G ⟨i, rfl⟩ ν g hg κ c₁ cΓ x hκ hκη hx hsmall hI hreserve hS hV
  have hg₁ : g ∈ ball (0 : ℂ) d₁ := ball_subset_ball (min_le_left _ _) hg
  have hg₂ : g ∈ ball (0 : ℂ) d₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hg
  have hg₃ : g ∈ ball (0 : ℂ) r :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hg
  have hσ : 0 < infraredScale (packet7C3SelectedChart P i).shell 0 :=
    div_pos (packet7C3SelectedChart P i).shell.dStar.property (by positivity)
  have hζ := nativeDivisor_zero_inv_norm_le (packet7C3SelectedChart P i) g (hratio i g hg₃)
  refine markedFlow_exactMomentumSupport_one_of_shellBounds (packet7C3SelectedChart P i) ν
    (packet7C3SelectedMarkedUVEndpoint (packet7C3SelectedChart P i)) g w hκ hρ hx
    (m := ‖(packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 w)⁻¹‖ * M)
    (mul_nonneg (norm_nonneg _) hM) hsmall hI (hIm w i g hg₂)
    ((hratio i g hg₃).trans_lt (by norm_num)) hreserve hS hV ?_
  refine (normalize_normAt_le_of_degree_reserve _ _ hρ.le hσ.le (by norm_num) hζ).trans ?_
  change ((markedUVRaw (packet7C3SelectedChart P i) g w).smul
    (packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 w)⁻¹).normAt
      κ (ρ * (17 / 16)) (infraredScale (packet7C3SelectedChart P i).shell 0) ≤ _
  rw [JetKernel.smul_normAt, ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul' le_rfl (hRaw w i κ hκ.le hκη g hg₁)

end TiltedIsing.Impl.Reference.Packet7R1

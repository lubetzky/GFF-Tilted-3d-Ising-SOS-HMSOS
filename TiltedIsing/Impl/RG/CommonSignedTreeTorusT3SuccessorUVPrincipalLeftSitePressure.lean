-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPressure
import Mathlib.Tactic

/-! # The left-input site cap of the principal long mass from the pressure

The premises `hdet` and `hsite` of
`uvTaggedPrincipalQuartet_fullLongMass_le_of_sectionJet_endToEnd` are supplied, for every
`M` up to a uniform bound `Mbar`, by the eventual site cap
`uvUnaryTorusPatchActivity_siteCap_eventually` (evaluated at `Mbar`) and the monotonicity of
the patch activity in `M`. The numerical reserve `η + 2 s₀ (4 e⁴) + 2 v ≤ rate` holds for
`η = p/16`, `rate = p/4`, `v = p/32` as soon as `s₀ ≤ p/(64 e⁴)`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge
open scoped Classical ENNReal Topology

/-- The native patch activity is monotone in the mass parameter `M`. -/
theorem uvUnaryTorusPatchActivity_mono_M
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) {η M M' : ℝ}
    (hM : 0 ≤ M) (hMM : M ≤ M') (hη : 0 < η)
    (chart : ∀ x : TorusFirstTreesInput T J, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern x))
    (x : TorusFirstTreesInput T J) :
    uvUnaryTorusPatchActivity Q hT w y η M chart x ≤
      uvUnaryTorusPatchActivity Q hT w y η M' chart x := by
  unfold uvUnaryTorusPatchActivity
  refine Finset.sum_le_sum fun tag _ => ?_
  have hcoeff : 0 ≤ vacuumTorusEndpointSplitMass Q hT w y tag x := by
    cases x <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hcoeff (norm_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hs : Real.sqrt M ≤ Real.sqrt M' := Real.sqrt_le_sqrt hMM
  have hs0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  refine pow_le_pow_left₀ (by positivity) ?_ _
  gcongr

/-- Chart existence and the left-input site cap at every `M ≤ Mbar`, for large `β`, large
tori and pressure at least `p`: the form of the premises `hdet` and `hsite` of the
end-to-end principal long mass. The charts are those of
`uvUnaryTorusPatchActivity_siteCap_eventually`; they are not claimed to be lifted into the
root ball. -/
theorem uvPrincipalLeftSite_chart_of_pressure
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p Mbar σ B : ℝ} (hp : 0 < p) (hMbar : 0 ≤ Mbar) (hσ : 0 ≤ σ) (hσp : σ ≤ p / 4)
    (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ η = p / 16 ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
            ∀ (w : LiquidHoneycombWeights), p ≤ freeDimerPressure w →
            ∀ J : Finset (RGTorusEdgeOrbit T),
            ∃ chart : ∀ x : TorusFirstTreesInput T J, Bool →
                TorusFirstTreesInputChart (torusFirstTreesInputPattern x),
              ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                (∀ x tag, vacuumTorusEndpointSplitMass Q hT w y tag x ≠ 0 →
                  ‖((chart x tag).patchMatrix w y).det‖ ≠ 0) ∧
                ∀ M : ℝ, 0 ≤ M → M ≤ Mbar → ∀ z, (∑' x : TorusFirstTreesInput T J,
                  if z ∈ torusFirstTreesInputSupport x ∧ x.isLeft then
                    ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
                      ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x)
                  else 0) ≤ ENNReal.ofReal B := by
  obtain ⟨η, hη, hηp, hev⟩ := uvUnaryTorusPatchActivity_siteCap_eventually F hexistence hparity
    hp hMbar hσ hσp hB
  refine ⟨η, hη, hηp, ?_⟩
  filter_upwards [hev] with β hβ
  intro D hβ'
  obtain ⟨N₀, hN⟩ := hβ hβ'
  refine ⟨N₀, ?_⟩
  intro ξ hξ Q T hT hN₀ w hw J
  obtain ⟨chart, hchart⟩ := hN ξ hξ Q hT hN₀ w hw J
  refine ⟨chart, fun y hy₀ hy₁ hy₂ => ?_⟩
  obtain ⟨hdet, hsite⟩ := hchart y hy₀ hy₁ hy₂
  refine ⟨hdet, fun M hM hMM z => ?_⟩
  refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) (hsite z)
  by_cases hx : z ∈ torusFirstTreesInputSupport x ∧ x.isLeft
  · simp only [hx, and_self, ite_true]
    gcongr
    exact uvUnaryTorusPatchActivity_mono_M Q hT w y hM hMM hη chart x
  · simp only [hx, ite_false, le_refl]

/-- The activity reserve of the principal long mass at the pressure parameters. -/
theorem uvPrincipalReserve_of_pressure {p sMax s₀ v : ℝ} (hp : 0 < p)
    (hs₀ : s₀ ≤ 2 * sMax) (hsMax : sMax ≤ p / (128 * Real.exp 4)) (hv : v = p / 32) :
    p / 16 + 2 * (s₀ * (4 * Real.exp 4)) + 2 * v ≤ p / 4 := by
  have he : 0 < Real.exp 4 := Real.exp_pos 4
  have h1 : sMax * (128 * Real.exp 4) ≤ p := (le_div_iff₀ (by positivity)).mp hsMax
  have h2 : Real.exp 4 * s₀ ≤ Real.exp 4 * (2 * sMax) := mul_le_mul_of_nonneg_left hs₀ he.le
  subst hv
  nlinarith

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWeightedEndpoint
import Mathlib.Tactic

/-! # Statement for the reference model

Statement for `referencePlanar_p115_f57`, §5.7.3 [`sec:height-gaussianity`].
* The parameter `y` fixes the initial scale and the adapted cutoff.
 The honeycomb profile equality is `referencePlanar_honeycomb_adapted_profile`.
* `ReferencePlanarP115Endpoint` uses the full potential at every coupling order.
 The physical Gaussian has unit width in GMT20 coordinates, hence width
 `s / √Δ` in the unit frame. Its Fourier identification is
 `referencePlanar_p115_dressedGaussian_fourier`.
* A single `C` supplies the shell and trim estimates and the initial budget.
* `δ` and `θ` precede the coupling threshold, with the budget `θ * 3 * C.cS * δ`.
 The bound, irrelevance, and the finite-index subgroup character clauses implement
 the periodized planar mark.
* The combined budget with all other marks belongs to eq. (5.70) [`eq:smooth-source-kernel-comparison`].
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The marked history estimates with trimming on the actual sampler. -/
structure ReferencePlanarP115MarkedTreeFlow (D : AdaptedInfraredCutoffData)
    (C : JetFlowConstants) (G : JetKernelIntegration D.shell.p)
    (H : JetKernelPrescribedHistory) (j : ℕ) (ε δ : ℝ) : Prop where
  δε : δ ≤ ε
  εbound : ε ≤ C.ε₀
  step : ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D.shell h) C.c₁ C.cΓ
    jetKernelOneStepSelfConstant ε (H.normalization h)
  norm : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε
  reserve : ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
    4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1
  trim : letI : JetSamplingKernel := jetF54SamplingKernel D
    ∀ h ≤ j, ∀ K : JetKernel D.shell.p,
      (K.trim D.shell (h + 1)).normAt C.κ C.ρ (infraredScale D.shell h / 2) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D.shell h)
  localBound : ∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε
  small : ∀ h ≤ j, (C.c₁ / C.cΓ) *
    (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1

/-- The full physical reference initial mark and every gauged
periodization fit any prescribed positive share of the initial budget at
the same flow constants, following. -/
theorem referencePlanar_p115_f57
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar)
    (CL r : ℝ) (hCL : 0 < CL) (hr : 0 < r) :
    let D := honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    ∃ (C : JetFlowConstants) (a : ℝ), 0 < a ∧ a ≤ C.ε₀ ∧
    C.CL = CL ∧ C.ε₀ ≤ r ∧
    (∀ (H : JetKernelPrescribedHistory) (j : ℕ) (ε δ : ℝ),
      0 ≤ δ → δ ≤ ε → ε ≤ a →
      (∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε) →
      (∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε) →
      ReferencePlanarP115MarkedTreeFlow D C
        (jetKernelCanonicalIntegration (fun k => sourceRGShellPairing D
          (fun w => adaptedInfraredShellMultiplier D k w))) H j ε δ) ∧
    ∀ δ θ : ℝ, 0 < δ → 0 < θ → θ ≤ 1 → ∃ η : ℝ≥0∞, 0 < η ∧
    ∀ g : ℂ, ‖g / (Δ : ℂ)‖ₑ ≤ η →
    ∃ ν, ReferencePlanarP115Endpoint D g ν ∧
    let V := referencePlanar_p115_initialMark D ν
    V.IsIrrelevant ∧
    (∑' _ : Unit, V.normAt C.κ C.ρ (infraredScale D.shell 0)) ≤
      ENNReal.ofReal (θ * 3 * C.cS * δ) ∧
    ∃ hV : V.FiniteAt C.κ C.ρ (infraredScale D.shell 0),
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
      (χ : AddChar Γ ℂ) (hχ : ∀ x, ‖χ x‖ = 1),
    ∃ (ω : AddChar (ℤ × ℤ) ℂ) (hω : ∀ x, ‖ω x‖ = 1),
      (∀ x : Γ, ω x = χ x) ∧
      ENNReal.ofReal ‖referencePlanar_periodize V Γ ω hω C.κ C.ρ
        (infraredScale D.shell 0) C.κ_pos.le (by linarith [C.rho_ge_one])
        (div_pos D.shell.dStar.property (by positivity)) hV‖ ≤
          ENNReal.ofReal (θ * 3 * C.cS * δ) := by
  intro D Δ
  letI : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨b, hb, hmark⟩ := referencePlanar_p115_weightedEndpoint_smallCoupling D
    (referencePlanar_honeycomb_adapted_profile y)
  obtain ⟨k, c₁, cΓ, hk, h₁, hΓ, hs⟩ :=
    referencePlanar_actualSourceShell_bounds honeycombDressedDispersionFastFamily.toSmall
  obtain ⟨cS, c, hcS, hc, HT⟩ := JetKernel.trim_normAt_le
  let κ := min b (min k c)
  have hκ : 0 < κ := lt_min hb (lt_min hk hc)
  have hκk : κ ≤ k := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ :=
    HT κ hκ ((min_le_right _ _).trans (min_le_right _ _))
  let cR := 6*cS*max M₁ M₂
  have hcR : 0 < cR := by
    have := hM₁.trans (le_max_left M₁ M₂)
    dsimp [cR]
    positivity
  obtain ⟨ρ, hρ, hgram, hself⟩ := jetFlow_choose_degree cR cΓ
  obtain ⟨C, hCκ, hCS, hCR, hC₁, hCΓ, hCρ, hCCL, hCr⟩ :=
    jetFlow_choose_constants κ cS cR c₁ cΓ ρ CL r hκ (by linarith) hcR
      h₁ hΓ hρ hCL hr hgram hself
  obtain ⟨a, ha, haC, hsmall⟩ := referencePlanar_preabsorption_smallness C
  refine ⟨C, a, ha, haC, hCCL, hCr, ?_, ?_⟩
  · intro H j ε δ hδ hδε hε hn hl
    refine ⟨hδε, hε.trans haC, ?_, hn,
      referencePlanar_markedTree_normalization_reserve C H j ε (hε.trans haC) hn, ?_,
      hl, fun h _ => hsmall ε δ hδ hδε hε h⟩
    · intro h hh
      have hs' := (hs y h).1
      rw [← hC₁, ← hCΓ] at hs'
      obtain ⟨S₀⟩ := hs'.2
      obtain ⟨S⟩ := referencePlanar_shellControl_mono S₀ C.κ_pos.le
        (hCκ ▸ hκk)
      exact S.oneStepEstimate C.ρ ε (H.normalization h) (by linarith [C.rho_ge_one])
        ((hε.trans haC).trans (C.epsilon_le.trans (min_le_left _ _)))
    · intro h hh K
      have hh' := htrim D.shell h (jetF54SamplingKernel_valid D (h+1)) C.ρ D.shell.p K
      simpa only [hCκ, hCR, cR, infraredScale_succ] using hh'
  intro δ θ hδ hθ hθone
  let budget := θ * 3 * C.cS * δ
  obtain ⟨η, hη, Hη⟩ := hmark C (hCκ ▸ min_le_left _ _) budget
    (by positivity [C.cS_pos])
  refine ⟨η, hη, ?_⟩
  intro g hg
  obtain ⟨ν, hν, hi, hn⟩ := Hη g hg
  let V := referencePlanar_p115_initialMark D ν
  have hV : V.FiniteAt C.κ C.ρ (infraredScale D.shell 0) :=
    hn.trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
  refine ⟨ν, hν, hi, by simpa using hn, hV, ?_⟩
  intro Γ inst χ hχ
  obtain ⟨ω, hω, he, hnorm⟩ := referencePlanar_periodize_subgroup_character_norm_le
    V Γ χ hχ C.κ C.ρ _ C.κ_pos.le (by linarith [C.rho_ge_one])
    (div_pos D.shell.dStar.property (by positivity)) hV
  exact ⟨ω, hω, he, hnorm.trans hn⟩

end TiltedIsing.Impl.RG

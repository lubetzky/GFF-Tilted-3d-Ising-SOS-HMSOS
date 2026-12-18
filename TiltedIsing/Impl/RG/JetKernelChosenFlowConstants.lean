-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowStatements
public import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-!
# Nonempty numerical regime for the flow record

 Both reserves and the smaller polydisc are chosen
before the history. This module constructs the record; it does not
postulate the existence of compatible numerical constants.
-/

public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- The exact two degree reserves in the record can be chosen
simultaneously, before the history and every cutoff. -/
theorem jetFlow_choose_degree (cR cΓ : ℝ) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧
      4 * (Real.sqrt cΓ / ρ) ≤ 0.09 ∧
      4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
  let f : ℝ → ℝ := fun t => 4 * (Real.sqrt cΓ * t)
  let g : ℝ → ℝ := fun t => 4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ * t) ^ 2
  have hf : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hg : ContinuousAt g 0 := by dsimp [g]; fun_prop
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), f t < 0.09 ∧
      g t < (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
    apply (hf.tendsto.eventually_lt_const (by norm_num [f])).and
    apply hg.tendsto.eventually_lt_const
    have hh := jetSharp_rate_gap
    change (2 : ℝ) ^ (-(15 / 16 : ℝ)) < jetFlowDecay at hh
    simp only [g, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    linarith
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp he
  let t := min (r / 2) (1 / 2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htr : t < r := (min_le_left _ _).trans_lt (by linarith)
  have hdist : dist t 0 < r := by simpa [Real.dist_eq, abs_of_pos ht] using htr
  obtain ⟨hf', hg'⟩ := hb hdist
  refine ⟨t⁻¹, (one_le_inv₀ ht).mpr ht1, ?_, ?_⟩
  · simpa [f, div_inv_eq_mul] using hf'.le
  · simpa [g, div_inv_eq_mul] using hg'.le

/-- Given the degree reserves and any positive upstream radius, construct
an actual compatible constant record with an even smaller positive radius.
The moment coordinates encode the already chosen trimming constant;
no estimate is asserted for arbitrary values of those coordinates. -/
theorem jetFlow_choose_constants (κ cS cR c₁ cΓ ρ CL r : ℝ)
    (hκ : 0 < κ) (hS : 0 < cS) (hR : 0 < cR)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hρ : 1 ≤ ρ) (hCL : 0 < CL) (hr : 0 < r)
    (hgram : 4 * (Real.sqrt cΓ / ρ) ≤ 0.09)
    (hself : 4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ≤
      (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2) :
    ∃ C : JetFlowConstants,
      C.κ = κ ∧ C.cS = cS ∧ C.cR = cR ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧
      C.ρ = ρ ∧ C.CL = CL ∧ C.ε₀ ≤ r := by
  let L := 6 * ρ ^ 2 + ρ ^ 4
  let F := 4 * cR * (c₁ / cΓ) / (1 - jetFlowDecay)
  let f : ℝ → ℝ := fun ε => 8 * cR * (c₁ / cΓ) * (L + 3 * cS + F * L ^ 2 * ε) * ε
  have hf : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ),
      f ε < (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
    apply hf.tendsto.eventually_lt_const
    have hh := jetSharp_rate_gap
    change (2 : ℝ) ^ (-(15 / 16 : ℝ)) < jetFlowDecay at hh
    simp only [f, mul_zero]
    linarith
  obtain ⟨a, ha, hb⟩ := Metric.eventually_nhds_iff.mp he
  let ε₀ := min (min (a / 2) r) (min (1 / 96) ρ⁻¹)
  have hρ0 : 0 < ρ := by linarith
  have hε : 0 < ε₀ := lt_min (lt_min (by positivity) hr)
    (lt_min (by norm_num) (inv_pos.mpr hρ0))
  have hεa : ε₀ < a := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hdist : dist ε₀ 0 < a := by simpa [Real.dist_eq, abs_of_pos hε] using hεa
  have hnum := (hb hdist).le
  let m := cR / (6 * cS)
  have hm : 0 < m := by dsimp [m]; positivity
  have htrim : 6 * cS * max m m = cR := by
    simp only [max_self, m]
    field_simp
  let C : JetFlowConstants :=
    { c₁ := c₁, cΓ := cΓ, κ := κ, cS := cS, mom₁ := m, mom₂ := m,
      ρ := ρ, ε₀ := ε₀, CL := CL,
      c₁_pos := h₁, cΓ_pos := hΓ, κ_pos := hκ, cS_pos := hS,
      mom₁_pos := hm, mom₂_pos := hm, rho_ge_one := hρ,
      epsilon_pos := hε, epsilon_le := min_le_right _ _, CL_pos := hCL,
      gram_reserve := hgram,
      self_reserve := by simpa only [htrim, jetFlowDecay] using hself,
      nonlinear_reserve := by simpa only [htrim, jetFlowDecay, f, F, L] using hnum }
  refine ⟨C, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · exact htrim
  · exact (min_le_left _ _).trans (min_le_right _ _)

end TiltedIsing.Impl.RG

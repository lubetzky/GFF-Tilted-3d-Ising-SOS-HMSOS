-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardChainAux
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! # Tested Fourier uniqueness on the selected punctured band -/

@[expose] public section

open MeasureTheory Metric
open scoped ContDiff

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => TiltedIsing.Impl.Height.HeightTestPlane

/-- Smooth compactly supported tests on an open momentum region determine a continuous multiplier
there pointwise. The proof passes through the locally integrable tested-to-a.e. result and then
uses openness and continuity. -/
theorem continuous_eq_on_of_tested_eq_on_open
    {U : Set Plane} (hU : IsOpen U) {f g : Plane → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (htest : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ p, ψ p • f p = ∫ p, ψ p • g p) :
    Set.EqOn f g U := by
  have hlocf : LocallyIntegrableOn f U (volume : Measure Plane) :=
    hf.continuousOn.locallyIntegrableOn hU.measurableSet
  have hlocg : LocallyIntegrableOn g U (volume : Measure Plane) :=
    hg.continuousOn.locallyIntegrableOn hU.measurableSet
  have hae := TiltedIsing.Impl.Height.ae_eq_of_tested_eq hU hlocf hlocg htest
  have hrestrict : f =ᵐ[volume.restrict U] g := by
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [hae] with p hp
    exact hp
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hrestrict hU hf.continuousOn hg.continuousOn

/-- When the tests avoid the origin, continuity fills the missing point: tested equality on the
punctured open ball determines continuous multipliers on the whole ball. -/
theorem continuous_eq_on_ball_of_tested_eq_off_zero
    {r : ℝ} (hr : 0 < r) {f g : Plane → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (htest : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : Plane) r \ ({0} : Set Plane) →
      ∫ p, ψ p • f p = ∫ p, ψ p • g p) :
    Set.EqOn f g (Metric.ball (0 : Plane) r) := by
  let U : Set Plane := Metric.ball (0 : Plane) r \ ({0} : Set Plane)
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hpunctured : Set.EqOn f g U :=
    continuous_eq_on_of_tested_eq_on_open hU hf hg (by simpa [U] using htest)
  have hzero : (0 : Plane) ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hexis : ∃ u : Plane, u ≠ 0 := by
      refine ⟨WithLp.toLp 2 ![(1 : ℝ), 0], ?_⟩
      intro hu
      have hval := congrArg (fun x : Plane => x 0) hu
      norm_num at hval
    let u : Plane := Classical.choose hexis
    have hu : u ≠ 0 := Classical.choose_spec hexis
    let e : Plane := (‖u‖)⁻¹ • u
    have hnormu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have he : ‖e‖ = 1 := by
      calc
        ‖e‖ = ‖‖u‖⁻¹‖ * ‖u‖ := norm_smul _ _
        _ = 1 := by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormu)]; field_simp
    let δ : ℝ := min r ε / 2
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    have hδr : δ < r := by
      dsimp [δ]
      linarith [min_le_left r ε]
    have hδε : δ < ε := by
      dsimp [δ]
      linarith [min_le_right r ε]
    let q : Plane := δ • e
    have hqnorm : ‖q‖ = δ := by
      calc
        ‖q‖ = ‖δ‖ * ‖e‖ := norm_smul _ _
        _ = δ := by simp [he, abs_of_pos hδ]
    have hq : q ∈ U := by
      refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
      · simpa [dist_eq_norm, hqnorm] using hδr
      · intro hq0
        have hnorm0 : ‖q‖ = 0 := by simpa [hq0]
        rw [hqnorm] at hnorm0
        linarith
    refine ⟨q, hq, ?_⟩
    simpa [dist_eq_norm, hqnorm] using hδε
  have hball : Metric.ball (0 : Plane) r ⊆ closure U := by
    intro p hp
    by_cases hp0 : p = 0
    · simpa [hp0] using hzero
    · exact subset_closure ⟨hp, hp0⟩
  exact hpunctured.closure hf hg |>.mono hball

end TiltedIsing.Impl.RG.Weak51

end

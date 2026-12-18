-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLine
import Mathlib.Tactic

/-! # The small chart parameter pays the spatial inverse reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer MeasureTheory

/-- On an unabsorbed shell controlled at half the compensator scale,
the strict row reserve follows by making the chart parameter small.
The mass coefficient pays one inverse scale and the two slopes
each pay the differentiated line bound. -/
theorem vacuumPlanarSpatial_compensatedSymbol_mass_of_control
    (O : AdaptedInfraredCutoffData) (C : Fin 2 → ℝ × ℝ → ℂ) (P : PhysicalDispersionSetup)
    {κ s Cint Cgram : ℝ}
    (G : JetKernelTreeShellControl (sourceRGShellPairing O C) κ s Cint Cgram)
    (hscale : P.s0.val = 2*s) (hpar : ‖P.y‖ ≤ P.s0.val)
    (w : Fin 2)
    (h : ∀ a : Option (Fin 2), Integrable
      (fun q => jetLegMultiplier (jetWhiteLabel w)
        (a.elim JetMultiIndex.zero JetMultiIndex.unit) q * C w q) (volume.prod volume)) :
    let A := fun q => C w q * (if w = 0 then physicalDispersionJetPlus P q
      else physicalDispersionJetMinus P q)
    let a (x : ℤ × ℤ) := shellInverseFourierInterpolation A (rgIntegerDisplacement x)
    Summable (fun x => ‖a x‖) ∧ (∑' x, ‖a x‖) ≤ 4 * Cint * P.s0.val := by
  intro A a
  have he (x : ℤ × ℤ) : a x = ∑ d : Option (Fin 2),
      lastMode_compensatingJetCoefficient P w d *
        (sourceRGShellPairing O C).value ((jetBlackLabel w, JetMultiIndex.zero), x)
          ((jetWhiteLabel w, d.elim JetMultiIndex.zero JetMultiIndex.unit), 0) :=
    (vacuumPlanarSpatial_compensatedLine_eq_inverse O C P w x h).symm
  have H := vacuumPlanarSpatial_compensatedLine_mass_of_control O C P G w
  dsimp only at H
  simp_rw [← he] at H
  refine ⟨H.1, H.2.trans ?_⟩
  have hn : ‖P.y.1‖ ≤ P.s0.val ∧ ‖P.y.2.1‖ ≤ P.s0.val ∧ ‖P.y.2.2‖ ≤ P.s0.val := by
    simpa only [Prod.norm_def, max_le_iff] using hpar
  have hc : ‖lastMode_compensatingJetCoefficient P w none‖ ≤ P.s0.val * P.s0.val := by
    have hh := mul_le_mul_of_nonneg_left hn.1 P.s0.property.le
    fin_cases w <;> simpa [lastMode_compensatingJetCoefficient, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg P.s0.property.le] using hh
  have hl₀ : ‖lastMode_compensatingJetCoefficient P w (some 0)‖ ≤ P.s0.val := by
    fin_cases w <;> simpa [lastMode_compensatingJetCoefficient, norm_mul] using hn.2.1
  have hl₁ : ‖lastMode_compensatingJetCoefficient P w (some 1)‖ ≤ P.s0.val := by
    fin_cases w <;> simpa [lastMode_compensatingJetCoefficient, norm_mul] using hn.2.2
  have hz : JetMultiIndex.zero.order = 0 := rfl
  have ho (i : Fin 2) : (JetMultiIndex.unit i).order = 1 := by
    fin_cases i <;> rfl
  have hss : Cint * s / s = Cint := mul_div_cancel_right₀ _ G.scale_pos.ne'
  rw [Fintype.sum_option, Fin.sum_univ_two]
  simp only [Option.elim_none, Option.elim_some, hz, ho, pow_zero, pow_one, mul_one, hss]
  have hc' := mul_le_mul_of_nonneg_right hc (div_nonneg G.line_pos.le G.scale_pos.le)
  have h0 := mul_le_mul_of_nonneg_right hl₀ G.line_pos.le
  have h1 := mul_le_mul_of_nonneg_right hl₁ G.line_pos.le
  have hsc : P.s0.val * P.s0.val * (Cint / s) = 2 * (P.s0.val * Cint) := by
    nth_rw 2 [hscale]
    field_simp [G.scale_pos.ne']
  linarith
end TiltedIsing.Impl.RG.Packet3


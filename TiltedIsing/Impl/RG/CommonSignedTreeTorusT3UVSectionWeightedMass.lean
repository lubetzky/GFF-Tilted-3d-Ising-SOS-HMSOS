-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLine
import Mathlib.Tactic

/-! # The compensated spatial line keeps its distance weight

The `vacuumPlanarSpatial_compensatedLine_mass_of_control` and
`vacuumPlanarSpatial_compensatedSymbol_mass_of_control` drop the distance weight
`jetKernelOneStepLineWeight κ s` of the shell control (using `1 ≤ weight`). Here the same proofs keep
it. We also record that the weight is submultiplicative, equals `1` at the origin and is at least `1`,
which are the hypotheses of the weighted Neumann bound `uvKernelRes_weighted_l1`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Transfer

theorem jetKernelOneStepLineWeight_nonneg (κ s : ℝ) (x : ℤ × ℤ) :
    0 ≤ jetKernelOneStepLineWeight κ s x := by
  unfold jetKernelOneStepLineWeight
  positivity

theorem one_le_jetKernelOneStepLineWeight {κ s : ℝ} (hκ : 0 ≤ κ) (x : ℤ × ℤ) :
    1 ≤ jetKernelOneStepLineWeight κ s x := by
  unfold jetKernelOneStepLineWeight
  exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))

theorem jetKernelOneStepLineWeight_zero (κ s : ℝ) :
    jetKernelOneStepLineWeight κ s 0 = 1 := by
  simp [jetKernelOneStepLineWeight, rgIntegerDisplacement]

/-- The distance weight is submultiplicative. -/
theorem jetKernelOneStepLineWeight_add_le {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (x y : ℤ × ℤ) :
    jetKernelOneStepLineWeight κ s (x + y) ≤
      jetKernelOneStepLineWeight κ s x * jetKernelOneStepLineWeight κ s y := by
  have hd : rgIntegerDisplacement (x + y) = rgIntegerDisplacement x + rgIntegerDisplacement y := by
    ext <;> simp [rgIntegerDisplacement]
  unfold jetKernelOneStepLineWeight
  rw [← Real.exp_add, hd]
  refine Real.exp_le_exp.mpr ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have hn : ‖rgIntegerDisplacement x + rgIntegerDisplacement y‖ ≤
      ‖rgIntegerDisplacement x‖ + ‖rgIntegerDisplacement y‖ := norm_add_le _ _
  have h1 : s * ‖rgIntegerDisplacement x + rgIntegerDisplacement y‖ ≤
      s * ‖rgIntegerDisplacement x‖ + s * ‖rgIntegerDisplacement y‖ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hn hs
  have ha : 0 ≤ s * ‖rgIntegerDisplacement x‖ := by positivity
  have hb : 0 ≤ s * ‖rgIntegerDisplacement y‖ := by positivity
  refine (Real.sqrt_le_sqrt h1).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (s * ‖rgIntegerDisplacement x‖),
    Real.sqrt_nonneg (s * ‖rgIntegerDisplacement y‖),
    mul_nonneg (Real.sqrt_nonneg (s * ‖rgIntegerDisplacement x‖))
      (Real.sqrt_nonneg (s * ‖rgIntegerDisplacement y‖))]

/-- The weighted version of `vacuumPlanarSpatial_compensatedLine_mass_of_control`: the reduced row is
absolutely summable against the distance weight, with the same constant. -/
theorem vacuumPlanarSpatial_compensatedLine_weightedMass_of_control
    (O : AdaptedInfraredCutoffData) (C : Fin 2 → ℝ × ℝ → ℂ) (P : PhysicalDispersionSetup)
    {κ s Cint Cgram : ℝ}
    (G : JetKernelTreeShellControl (sourceRGShellPairing O C) κ s Cint Cgram) (w : Fin 2) :
    let J (a : Option (Fin 2)) := lastMode_compensatingJetCoefficient P w a
    let m (a : Option (Fin 2)) := a.elim JetMultiIndex.zero JetMultiIndex.unit
    let L (a : Option (Fin 2)) (x : ℤ × ℤ) :=
      (sourceRGShellPairing O C).value ((jetBlackLabel w, JetMultiIndex.zero), x)
        ((jetWhiteLabel w, m a), 0)
    let row (x : ℤ × ℤ) := ∑ a, J a * L a x
    Summable (fun x => ‖row x‖ * jetKernelOneStepLineWeight κ s x) ∧
      (∑' x, ‖row x‖ * jetKernelOneStepLineWeight κ s x) ≤
        ∑ a, ‖J a‖ * (Cint * s ^ (m a).order / s) := by
  intro J m L row
  have hn (a : Option (Fin 2)) :
      Summable fun x => ‖L a x‖ * jetKernelOneStepLineWeight κ s x :=
    G.line_summable (jetBlackLabel w, JetMultiIndex.zero) (jetWhiteLabel w, m a)
  have hi (a : Option (Fin 2)) :
      (∑' x, ‖L a x‖ * jetKernelOneStepLineWeight κ s x) ≤ Cint * s ^ (m a).order / s := by
    have hz : JetMultiIndex.zero.order = 0 := rfl
    simpa only [hz, zero_add] using
      G.line_bound (jetBlackLabel w, JetMultiIndex.zero) (jetWhiteLabel w, m a)
  have hsum : Summable (fun x => ∑ a, ‖J a‖ * (‖L a x‖ * jetKernelOneStepLineWeight κ s x)) :=
    summable_sum (fun a _ => (hn a).mul_left _)
  have hle (x : ℤ × ℤ) : ‖row x‖ * jetKernelOneStepLineWeight κ s x ≤
      ∑ a, ‖J a‖ * (‖L a x‖ * jetKernelOneStepLineWeight κ s x) := by
    have h1 : ‖row x‖ ≤ ∑ a, ‖J a‖ * ‖L a x‖ := by
      simpa only [row, norm_mul] using norm_sum_le Finset.univ (fun a => J a * L a x)
    calc ‖row x‖ * jetKernelOneStepLineWeight κ s x
        ≤ (∑ a, ‖J a‖ * ‖L a x‖) * jetKernelOneStepLineWeight κ s x :=
          mul_le_mul_of_nonneg_right h1 (jetKernelOneStepLineWeight_nonneg κ s x)
      _ = ∑ a, ‖J a‖ * (‖L a x‖ * jetKernelOneStepLineWeight κ s x) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
  have hrow := hsum.of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _) (jetKernelOneStepLineWeight_nonneg κ s x)) hle
  refine ⟨hrow, (hrow.tsum_le_tsum hle hsum).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun a _ => (hn a).mul_left _)]
  simp_rw [tsum_mul_left]
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (hi a) (norm_nonneg _)

/-- The weighted version of `vacuumPlanarSpatial_compensatedSymbol_mass_of_control`. -/
theorem vacuumPlanarSpatial_compensatedSymbol_weightedMass_of_control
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
    Summable (fun x => ‖a x‖ * jetKernelOneStepLineWeight κ s x) ∧
      (∑' x, ‖a x‖ * jetKernelOneStepLineWeight κ s x) ≤ 4 * Cint * P.s0.val := by
  intro A a
  have he (x : ℤ × ℤ) : a x = ∑ d : Option (Fin 2),
      lastMode_compensatingJetCoefficient P w d *
        (sourceRGShellPairing O C).value ((jetBlackLabel w, JetMultiIndex.zero), x)
          ((jetWhiteLabel w, d.elim JetMultiIndex.zero JetMultiIndex.unit), 0) :=
    (vacuumPlanarSpatial_compensatedLine_eq_inverse O C P w x h).symm
  have H := vacuumPlanarSpatial_compensatedLine_weightedMass_of_control O C P G w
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


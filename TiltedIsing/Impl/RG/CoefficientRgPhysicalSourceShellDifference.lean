-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # First-difference gain for the physical source shell pairings -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace TiltedIsing.Impl.RG

/-- Changing the displacement of a physical shell line costs its momentum
times the displacement, with the same bound for either Fermi flavor. The
estimate uses the envelope momentum in the running chart (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem norm_jetShellBlackPhase_sub_le
    (w : Fin 2) (q : ℂ) (x y : ℤ × ℤ) :
    ‖jetShellPhase (jetBlackLabel w) q (jetShellSite x) -
      jetShellPhase (jetBlackLabel w) q (jetShellSite y)‖ ≤
      ‖q‖ * ‖jetShellSite x - jetShellSite y‖ := by
  let a : ℝ := inner ℝ q (jetShellSite x)
  let b : ℝ := inner ℝ q (jetShellSite y)
  have hs : jetLabelSign (jetBlackLabel w) = 1 := by
    fin_cases w <;> rfl
  simp only [jetShellPhase, hs, one_mul]
  change ‖Complex.exp (Complex.I * (a : ℂ)) -
    Complex.exp (Complex.I * (b : ℂ))‖ ≤ _
  have hfactor :
      Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) *
          Complex.exp (Complex.I * (b : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  calc
    _ ≤ ‖a - b‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = ‖inner ℝ q (jetShellSite x - jetShellSite y)‖ := by
      rw [inner_sub_right]
    _ ≤ _ := norm_inner_le_norm _ _

/-- A displacement difference of the actual Fourier shell jets is bounded
by the first momentum moment of the *same* differentiated shell density.
The estimate also applies when the physical multiplier is absorbed into
the covariance, since the density retains that multiplier. -/
theorem norm_jetShellMultiplierJets_sub_le_integral
    (f : Fin 2 → ℂ → ℂ) (m m' : JetMultiIndex) (w : Fin 2)
    (x y : ℤ × ℤ)
    (hL1 : Integrable fun q : ℂ =>
      jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * f w q)
    (hmomentum : Integrable fun q : ℂ => ‖q‖ *
      ‖jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * f w q‖) :
    ‖jetShellMultiplierJets f m m' w x - jetShellMultiplierJets f m m' w y‖ ≤
      ‖jetShellSite x - jetShellSite y‖ *
        ∫ q : ℂ, ‖q‖ * ‖jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
          jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * f w q‖ := by
  let g (q : ℂ) := jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
    jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * f w q
  let phase (z : ℤ × ℤ) (q : ℂ) := jetShellPhase (jetBlackLabel w) q (jetShellSite z)
  have hphase (z : ℤ × ℤ) : Integrable fun q => phase z q * g q := by
    have hc : Continuous (phase z) := by
      unfold phase jetShellPhase
      fun_prop
    exact hL1.bdd_mul hc.aestronglyMeasurable (c := 1) (Eventually.of_forall fun q => by
      change ‖jetShellPhase (jetBlackLabel w) q (jetShellSite z)‖ ≤ 1
      rw [jetShellPhase, Complex.norm_exp_I_mul_ofReal])
  change ‖(∫ q, phase x q * g q) - (∫ q, phase y q * g q)‖ ≤
    ‖jetShellSite x - jetShellSite y‖ * ∫ q, ‖q‖ * ‖g q‖
  rw [← integral_sub (hphase x) (hphase y), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((hphase x).sub (hphase y)).norm (hmomentum.const_mul _)
  intro q
  change ‖phase x q * g q - phase y q * g q‖ ≤
    ‖jetShellSite x - jetShellSite y‖ * (‖q‖ * ‖g q‖)
  rw [← sub_mul, norm_mul]
  calc
    _ ≤ (‖q‖ * ‖jetShellSite x - jetShellSite y‖) * ‖g q‖ :=
      mul_le_mul_of_nonneg_right (norm_jetShellBlackPhase_sub_le w q x y) (norm_nonneg _)
    _ = _ := by ac_rfl

/-- The first momentum moment is bounded by the shell radius times the
unmodified differentiated shell mass. This yields the single-line scale
gain in the centered bilinear test (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_jetShellMultiplierJets_sub_le_of_support_radius
    (f : Fin 2 → ℂ → ℂ) (m m' : JetMultiIndex) (w : Fin 2)
    (x y : ℤ × ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ q, f w q ≠ 0 → ‖q‖ ≤ R)
    (hL1 : Integrable fun q : ℂ =>
      jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * f w q) :
    ‖jetShellMultiplierJets f m m' w x - jetShellMultiplierJets f m m' w y‖ ≤
      R * ‖jetShellSite x - jetShellSite y‖ *
        ∫ q : ℂ, ‖jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
          jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * f w q‖ := by
  let g (q : ℂ) := jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
    jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * f w q
  have hbound (q : ℂ) : ‖q‖ * ‖g q‖ ≤ R * ‖g q‖ := by
    by_cases hq : f w q = 0
    · simp [g, hq]
    · exact mul_le_mul_of_nonneg_right (hsupp q hq) (norm_nonneg _)
  have hscaled : Integrable (fun q => R * ‖g q‖) := hL1.norm.const_mul R
  have hm : Integrable fun q => ‖q‖ * ‖g q‖ := by
    apply hscaled.mono' (continuous_norm.aestronglyMeasurable.mul hL1.norm.aestronglyMeasurable)
    exact Eventually.of_forall fun q => by
      change ‖‖q‖ * ‖g q‖‖ ≤ R * ‖g q‖
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hbound q
  calc
    _ ≤ ‖jetShellSite x - jetShellSite y‖ * ∫ q, ‖q‖ * ‖g q‖ :=
      norm_jetShellMultiplierJets_sub_le_integral f m m' w x y hL1 hm
    _ ≤ ‖jetShellSite x - jetShellSite y‖ * ∫ q, R * ‖g q‖ :=
      mul_le_mul_of_nonneg_left (integral_mono hm hscaled hbound) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; ring

/-! ## Statement

The shell jets integrate the multiplier and both derivative labels of the
physical Gaussian step. When the displacement changes, the Fourier density
is identical and only its signed plane wave changes. Integrating the phase
difference gives the first momentum moment, then the shell support bounds
that moment by the radius times the original mass. The conclusion is for
one line. A weighted BBF tree estimate still has to retain the external
position weight and sum the possible changed lines.
-/

end TiltedIsing.Impl.RG

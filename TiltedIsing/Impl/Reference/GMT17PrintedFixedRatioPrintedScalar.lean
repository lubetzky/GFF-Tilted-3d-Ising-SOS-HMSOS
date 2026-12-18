-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioQuadraticOdd
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticJetGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedJets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import TiltedIsing.Impl.RG.CoefficientRgReferenceDirectionalSlope
import Mathlib.Tactic

/-! # The horizontal printed jet in folded momenta -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory Filter Set
open scoped Topology

/-- The horizontal physical line is the diagonal line in cell coordinates.
The printed diagonal Majorana derivative reads the full chart symbol
along that line. The white offset is removed at the derivative by oddness
of the conserving two-leg germ. -/
theorem printedScalar_cellSymbol_hasDerivAt_of_chargeForm
    (D : InfraredShellData) {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)}
    {V : Action (j + 2)} (hV : Functional.Step a (j + 1) s V)
    (K : JetKernel chartCellFermi) {κ b t : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) (hK : K.FiniteAt κ b t)
    (hform : ∀ q : Probe (j + 2) 2, K.lowForm 0 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, V 0 (preparedParentChargeProbe q γ))
    {ell z : ℝ} (hjets : Jets (j + 2) V ell z) :
    HasDerivAt (fun x : ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => (x, x)))
      (2 * Complex.I * (z : ℂ)) 0 := by
  obtain ⟨_, G, _, hG, _, hDeriv⟩ := hjets
  have hG0 : G 0 = 0 := by
    have h := (printedDiagonal_germ_odd_of_step hV hG).eq_of_nhds
    simp only [neg_zero] at h
    linear_combination (1 / 2 : ℂ) * h
  let phase (p : FreeMomenta 1) := positionCharacter (p 0) e₁
  have hphase : Continuous phase := (continuous_positionCharacter_site _).comp (continuous_apply 0)
  have hVgerm : HasConservingGerm (fun q : Probe (j + 2) 2 => K.lowForm 0 (preparedParentCellProbe D q))
      (jetQuadraticLabels 0) (fun p => (1 / 4 : ℂ) * (phase p * G p)) := by
    obtain ⟨r, hr, hcont, htest⟩ := hG
    refine ⟨r, hr, (hphase.continuousOn.mul hcont).const_mul _, ?_⟩
    intro q hc hs
    let Q := printedQuadraticOffsetProbe q 0
    have hsupport (i : Fin 2) : tsupport (Q.packet i).density ⊆ Metric.ball 0 r := by
      apply (closure_mono (s := Function.support (Q.packet i).density)
        (t := Function.support (q.packet i).density) ?_).trans (hs i)
      exact fun p hp => right_ne_zero_of_mul hp
    change K.lowForm 0 (preparedParentCellProbe D q) = _
    rw [printedQuadratic_eq_cellChargeForm_of_step D hV K hform q hc, htest Q rfl hsupport]
    have hweight (p : FreeMomenta 1) : conservingWeight Q p = phase p * conservingWeight q p := by
      rw [conservingWeight, conservingWeight, quadratic_conserving_tuple, Fin.prod_univ_two, Fin.prod_univ_two]
      have hc₀ : chartCellSite (q.color 0) 0 = 0 := by rw [hc]; rfl
      have hc₁ : chartCellSite (q.color 1) 0 = e₁ := by rw [hc]; rfl
      simp only [Q, printedQuadraticOffsetProbe, Matrix.cons_val_zero, Matrix.cons_val_one, hc₀, hc₁]
      simp [phase, positionCharacter, e₁] <;> ring
    have hmul (p : FreeMomenta 1) :
        (1 / 4 : ℂ) * (phase p * G p) * conservingWeight q p =
          (1 / 4 : ℂ) * (G p * conservingWeight Q p) := by
      rw [hweight]
      ring
    unfold conservingPairing
    simp_rw [hmul, integral_const_mul]
    ring
  have hChart := preparedParent_quadraticJet_hasConservingGerm D (j + 1) K 0
    (fun m => hK.pinned_summable hκ hb ht 0 (fun i => (jetQuadraticLabels 0 i, m i)))
  have hH : Tendsto horizontal (𝓝 0) (𝓝 0) := by
    have h : Continuous horizontal := by unfold horizontal; fun_prop
    exact h.continuousAt.tendsto
  have he :
      (fun x : ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => (x, x))) =ᶠ[𝓝 0]
      fun x => Complex.exp ((x : ℂ) * Complex.I) * G (horizontal x) := by
    filter_upwards [(hChart.eventuallyEq hVgerm).comp_tendsto hH] with x hx
    simp only [Function.comp_apply, horizontal, add_zero, sub_zero, phase, positionCharacter, e₁,
      Int.cast_one, Int.cast_zero, mul_one, mul_zero,
      printedPreparedFibreFactor_two] at hx
    linear_combination 4 * hx
  have hdG : HasDerivAt (fun x => G (horizontal x)) (2 * Complex.I * (z : ℂ)) 0 := by
    convert hDeriv.const_mul (2 : ℂ) using 1
    · funext x
      ring
    · ring
  have hExp := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp
  have hd : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) * G (horizontal x))
      (2 * Complex.I * (z : ℂ)) 0 := by
    have hz0 : horizontal (0 : ℝ) = 0 := rfl
    have h := hExp.mul hdG
    change HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) * G (horizontal x)) _ 0 at h
    simpa [hz0, hG0] using h
  exact hd.congr_of_eventuallyEq he

/-- The physical horizontal projection adds the two cell slopes.
The conversion uses the full chart symbol and the native convention
that halves the ordered two-leg coefficient in the kinetic jet. -/
theorem printedScalar_eq_cellReadout_of_chargeForm
    (D : InfraredShellData) {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)}
    {V : Action (j + 2)} (hV : Functional.Step a (j + 1) s V)
    (K : JetKernel chartCellFermi) {κ b t : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (ht : 0 < t) (hK : K.FiniteAt κ b t)
    (hform : ∀ q : Probe (j + 2) 2, K.lowForm 0 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, V 0 (preparedParentChargeProbe q γ))
    {ell z : ℝ} (hjets : Jets (j + 2) V ell z) :
    ((K.localReadout t).slope 0 0 + (K.localReadout t).slope 0 1) / (2 * Complex.I) = (z : ℂ) := by
  have hd := printedScalar_cellSymbol_hasDerivAt_of_chargeForm D hV K hκ.le hb ht hK hform hjets
  have hs := hK.quadratic_symbolLine_deriv_eq_slope hκ hb ht 0 (1, 1)
  have hx : (fun x : ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => x • ((1, 1) : Momentum))) =
      (fun x : ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => (x, x))) := by
    simp [Prod.smul_def]
  rw [hx, hd.deriv] at hs
  norm_num at hs
  rw [← hs, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]

end TiltedIsing.Impl.Reference.GMT17Printed

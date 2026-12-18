-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumPairCarry
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMergerCarry
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumMass
import Mathlib.Tactic

/-! # The two contributions to the native pair response -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Filter Lozenge
open scoped ENNReal NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The new merger in the vacuum is controlled by the running fixed-tuple
field budget. Each marked child pays its own vacuum scale. -/
theorem runningVacuumCurrentMerger_of_wordBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hDegree : 16 * Real.sqrt Cgram ≤ ρ)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt κ ρ (infraredScale T.native.shell j)).toReal ≤ 1 / 4)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) {Cmark R : ℝ}
    (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R) :
    let s := infraredScale T.native.shell j
    let damp := (2 : ℝ) ^ (-(3 : ℝ) * j / 4)
    let word {m : ℕ} (e' : Fin m → CoefficientRgEdge) := T.runningSourceWordRow j κ ρ e'
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge,
      Summable (word e') ∧ s * (∑' z, word e' z) ≤ Cmark * damp * R ^ m) →
    let L := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * R
    let row (u : SourceRGRunningVacuumIndex) :=
      if 2 ≤ u.2.2.1.val.card then coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
          T.sourceField j A u) e else 0
    (Summable fun u => ‖row u‖) ∧ ‖∑' u, row u‖ ≤
      L ^ 2 * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * j) *
        Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e)))) := by
  intro s damp word hAnalytic hWord L row
  have hs := G.scale_pos
  have hcg := G.gram_pos
  have hOrdinary : 4 * Real.sqrt Cgram ≤ ρ :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)).trans hDegree
  let b (m : ℕ) := Cmark * damp * R ^ m / s
  have hb (m : ℕ) : 0 ≤ b m := by unfold b damp; positivity
  let cap (f m : ℕ) := s * b m / (ρ * Real.sqrt s) ^ f
  have hcap (f m : ℕ) : 0 ≤ cap f m := by unfold cap; positivity
  obtain ⟨hB, hCaps⟩ := T.runningVacuum_degreeCap_of_wordBound j κ hρ
    (fun m _ => b m) (fun hm e' => ⟨(hWord hm e').1, (le_div_iff₀ hs).mpr (by
      simpa only [mul_comm] using (hWord hm e').2)⟩)
  let Bfix (f m : ℕ) (e' : Fin m → CoefficientRgEdge) :=
    if m = 0 then 0 else
      (∑' z, T.runningSourceFixedRow j κ (n := f) (fun _ => True) e' z) /
        (f.factorial : ℝ)
  have hBfix : T.RunningVacuumFixedMarkBudget j κ Bfix := by
    intro f m e' hf hm
    simpa only [Bfix, ite_eq_right hm] using hB f m e' hf hm
  have hBudget (m : ℕ) (_ : m ≠ 0) :
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * s)) ^ (n + 2) * cap (n + 2) m
      Summable a ∧ ∑' n, a n ≤ Cmark * damp * R ^ m := by
    have h := sourceRGFixedMarkVacuum_degreeCap_sum hs hρ hcg.le hDegree (hb m)
    exact ⟨h.1, h.2.trans_eq (by
      change s * b m = _
      unfold b
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne'])⟩
  refine T.runningVacuumCurrentMerger_sum_le_of_fixedMarkBudgets j σ hσ hMarkedNorm hρ hCpoint G hpoint hU cap hcap Bfix hOrdinary hCmark hR
    hBudget hSmall e ?_ hAnalytic hBfix
  intro f l i hf
  by_cases hl : l = 0
  · simpa only [Bfix, ite_eq_left hl] using hcap f l
  · simpa only [Bfix, ite_eq_right hl] using hCaps f l (fun k => (e (i k)).val) hf hl

/-- The actual signed two-source readout splits by whether the vacuum
root has one or at least two marked children. Both sums use exactly
the signed Taylor rows on the same finite support. -/
theorem shellPairReadout_le_of_vacuumSectors
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) {E : Finset CoefficientRgEdge} (e : Fin 2 → E) {X Y : ℝ} :
    let row (u : SourceRGRunningVacuumIndex) :=
      coefficientRgSourceTaylorReadout (fun A => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated T.sourceField j A u) e
    let carry (u : SourceRGRunningVacuumIndex) := if u.2.2.1.val.card = 1 then row u else 0
    let fresh (u : SourceRGRunningVacuumIndex) := if 2 ≤ u.2.2.1.val.card then row u else 0
    coefficientRgSourceTaylorReadout (T.shellSource j) e = ∑' u, row u →
    (Summable (fun u => ‖carry u‖) ∧ ‖∑' u, carry u‖ ≤ X) →
    (Summable (fun u => ‖fresh u‖) ∧ ‖∑' u, fresh u‖ ≤ Y) →
    ‖coefficientRgSourceTaylorReadout (T.shellSource j) e‖ ≤ X + Y := by
  intro row carry fresh hReadout hCarry hFresh
  have hrow : row = fun u => carry u + fresh u := by
    funext u
    have hp := Finset.card_pos.mpr (Finset.mem_filter.mp u.2.2.1.property).2
    by_cases h : u.2.2.1.val.card = 1
    · have he : ¬ 2 ≤ u.2.2.1.val.card := by omega
      simp only [carry, fresh, ite_eq_left h, ite_eq_right he, add_zero]
    · have he : 2 ≤ u.2.2.1.val.card := by omega
      simp only [carry, fresh, ite_eq_right h, ite_eq_left he, zero_add]
  rw [hReadout, hrow, Summable.tsum_add hCarry.1.of_norm hFresh.1.of_norm]
  exact (norm_add_le _ _).trans (add_le_add hCarry.2 hFresh.2)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumArity
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import Mathlib.Tactic

/-! # The current-shell part of the two-source merger sum -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- A Taylor row vanishes if the pattern requires more marked children
than the labelled derivative can visit, including when the physical
edge labels repeat. -/
theorem sourceRGRunningVacuumTerm_taylorReadout_eq_zero_of_markedCard
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E)
    (hAnalytic : ∀ n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0)
    (u : SourceRGRunningVacuumIndex) (hCard : m < u.2.2.1.val.card) :
    coefficientRgSourceTaylorReadout (fun A => sourceRGRunningVacuumTerm D g H V
      (coefficientRgFirstStepSourceField w D.shell.p) j A u) e = 0 := by
  classical
  rcases u with ⟨r, d, M, z⟩
  dsimp only at hCard
  let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
    ∀ i, i ∈ M.val ↔ ∃ l, owner l = i)
  haveI : IsEmpty S := ⟨fun owner => by
    have hM : M.val = Finset.univ.image owner.val := by
      ext i
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using
        (Finset.mem_filter.mp owner.property).2 i
    exact (not_le_of_gt hCard) (hM ▸ (Finset.card_image_le.trans_eq (by simp)))⟩
  obtain ⟨count, labels, hd⟩ :=
    sourceRGRunningVacuumTerm_taylorReadout_eq_mixedChildren_of_analytic D g H V w j r d M e hAnalytic
  have hz := hd z
  dsimp only at hz
  rw [hz, Finset.sum_of_isEmpty (ι := S), mul_zero]

/-- Keep only Taylor rows with the two marks on distinct children of
the vacuum root. The two factors from these children give the
`k = j` term of the merger estimate, with its spatial exponential
evaluated at that same scale (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGTwoSourceCurrentMerger_sum_le_of_sampledBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D shells H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : ℕ → ℕ → ℝ) (hB : ∀ f m, 0 ≤ B f m)
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρ)
    {Cmark R : ℝ} (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R)
    (hDegree : ∀ m : ℕ, m ≠ 0 →
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * infraredScale D.shell j)) ^ (n + 2) * B (n + 2) m
      Summable a ∧ ∑' n, a n ≤ Cmark * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) * R ^ m)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 4)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningMarkedChildMassBound D shells H V w j κ B →
    let L := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * R
    let row (u : SourceRGRunningVacuumIndex) :=
      if 2 ≤ u.2.2.1.val.card then coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm D shells H V
          (coefficientRgFirstStepSourceField w D.shell.p) j A u) e else 0
    (Summable fun u => ‖row u‖) ∧ ‖∑' u, row u‖ ≤
      L ^ 2 * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * j) *
        Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e)))) := by
  intro s w hAnalytic hMarked L row
  let t := κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e))
  let damp := (2 : ℝ) ^ (-(3 : ℝ) * j / 4)
  have hdamp : 0 < damp := Real.rpow_pos_of_pos (by norm_num) _
  have hdamp₁ : damp ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith)
  have h := sourceRGRunningVacuumTaylorRows_summable_of_sampledBudgets_and_markedCard
    Q Kf L₀ M₀ sites y D shells H V j hρ hCpoint G hpoint hU B hB hOrdinary
    hCmark hR hdamp hdamp₁ hDegree hSmall 2 (0 : Fin 2) e hAnalytic hMarked
  let f (u : SourceRGRunningVacuumIndex) :=
    coefficientRgSourceTaylorReadout
      (fun A => sourceRGRunningVacuumTerm D shells H V
        (coefficientRgFirstStepSourceField w D.shell.p) j A u) e
  let a (u : SourceRGRunningVacuumIndex) :=
    if 2 ≤ u.2.2.1.val.card then Real.exp t * ‖f u‖ else 0
  have ha : Summable a ∧ ∑' u, a u ≤ L ^ 2 * damp ^ 2 := h
  have he (u : SourceRGRunningVacuumIndex) : a u = Real.exp t * ‖row u‖ := by
    dsimp only [a, row, f]
    split_ifs <;> simp
  rw [show a = _ from funext he] at ha
  have hSum : Summable (fun u => ‖row u‖) := by
    simpa only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] using
      ha.1.mul_left (Real.exp (-t))
  refine ⟨hSum, (norm_tsum_le_tsum_norm hSum).trans ?_⟩
  have hBound := ha.2
  rw [tsum_mul_left] at hBound
  have hd : damp ^ 2 = ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * j) := by
    dsimp only [damp]
    rw [two_rpow_neg_three_mul_div_four_eq, ← pow_mul, mul_comm j 2]
  rw [← hd, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos t)).mpr ((mul_comm _ _).trans_le hBound)

end TiltedIsing.Impl.RG

end

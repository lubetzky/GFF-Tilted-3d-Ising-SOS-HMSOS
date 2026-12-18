-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumDegreeSums
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumMajorant
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMergerCarry
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumArity
import Mathlib.Tactic

/-! # All vacuum arities at fixed physical source positions -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal NNReal

/-- Count all arities on a prescribed physical tuple, keeping the
scale decay for each marked child retained by the mask. -/
theorem sourceRGRunningVacuumTaylorRows_summable_of_fixedMarkBudgets_and_markedCard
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
    (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρ)
    {Cmark R damp : ℝ} (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R) (hdamp : 0 < damp) (hdamp₁ : damp ≤ 1)
    (hDegree : ∀ m : ℕ, m ≠ 0 →
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * infraredScale D.shell j)) ^ (n + 2) * B (n + 2) m
      Summable a ∧ ∑' n, a n ≤ (Cmark * damp) * R ^ m)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 4)
    (k : ℕ) {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E)
    (hCap : ∀ (f l : ℕ) (i : Fin l ↪ Fin m), 2 ≤ f →
      Bfix f l (fun k => (e (i k)).val) ≤ B f l) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningFixedMarkBudget D shells H V w j κ Bfix →
    let L := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * R
    let mass (u : SourceRGRunningVacuumIndex) :=
      sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) j A u) e‖
    let row (u : SourceRGRunningVacuumIndex) :=
      if k ≤ u.2.2.1.val.card then mass u else 0
    Summable row ∧ ∑' u, row u ≤ L ^ m * damp ^ k := by
  intro s w hAnalytic hMarked L mass row
  let S := VacuumMarkedSets
  let Z (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) := VacuumPositions d
  let f (r : ℕ) (M : S r) (d : SourceRGVacuumColorDatum (r + 1)) (z : Z r d) :=
    row ⟨r, d, M, z⟩
  let v (r : ℕ) (M : S r) := ∑' d, ∑' z, f r M d z
  let U := (Cint / Cgram) *
    ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ s).toReal
  have hs := G.scale_pos
  have hCg := G.gram_pos
  have hCi := G.line_pos
  have hDamp : 0 < damp ^ k := pow_pos hdamp _
  have hf₀ (r : ℕ) (M : S r) (d) (z) : 0 ≤ f r M d z := by
    dsimp only [f, row, mass, sourceRGFixedMarkOutgoingWeight]
    split_ifs <;> positivity
  have hf (r : ℕ) (M : S r) (d) : Summable (f r M d) := by
    by_cases hk : k ≤ M.val.card
    · have ht := (sourceRGRunningVacuumTaylorRow_sum_le_of_fixedMarkBudget Q Kf L₀ M₀ sites y
        D shells H V j hρ hCpoint G hpoint hU Bfix B r d M rootMark e (fun f l i hf _ => hCap f l i hf) hAnalytic hMarked).1.mul_left
          (((s ^ 2) ^ r)⁻¹)
      have hsn : (s ^ 2) ^ r ≠ 0 := by positivity
      simpa only [f, row, mass, ite_eq_left hk, ← mul_assoc, inv_mul_cancel₀ hsn, one_mul, s, w] using ht
    · simpa only [f, row, ite_eq_right hk] using
        (summable_zero : Summable (fun _ : Z r d => (0 : ℝ)))
  have hv (r : ℕ) (M : S r) : (Summable fun d => ∑' z, f r M d z) ∧
      v r M ≤ if M.val.card ≤ m then
        (Cpoint / Cgram) ^ (M.val.card - 1) * U ^ (r + 1 - M.val.card) * (Cmark * damp) ^ M.val.card *
          R ^ m * (2 : ℝ) ^ (m + M.val.card - 1) else 0 := by
    by_cases hk : k ≤ M.val.card
    · simpa only [v, f, row, mass, ite_eq_left hk] using
        sourceRGRunningVacuumTaylorDegrees_sum_le_of_fixedMarkBudgets Q Kf L₀ M₀ sites y
          D shells H V j hρ hCpoint G hpoint hU B hB Bfix hOrdinary (mul_nonneg hCmark hdamp.le) hR
          r M rootMark e (fun l hl _ => hDegree l hl)
          (fun f l i hf _ => hCap f l i hf) hAnalytic hMarked
    · simp only [v, f, row, ite_eq_right hk, tsum_zero]
      exact ⟨summable_zero, by split_ifs <;> positivity⟩
  have hsum (r : ℕ) : (∑ M : S r, v r M) ≤ (L ^ m * damp ^ k) * (1 / 2 : ℝ) ^ (r + 1) := by
    let b (M : Finset (Fin (r + 1))) : ℝ :=
      if h : M.Nonempty then v r ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ / damp ^ k else 0
    have hb (M : S r) : b M.val = v r M / damp ^ k := dite_eq_left (Finset.mem_filter.mp M.property).2
    have h := sourceRGVacuum_arity_bound (m := m) b (U := U) (B := Cmark) (R := R)
      (div_nonneg hCpoint hCg.le) (by dsimp [U]; positivity) hSmall hCmark hR
      (fun M hM => by
        dsimp only [b]
        simp only [dite_eq_left hM]
        let A := (Cpoint / Cgram) ^ (M.card - 1) * U ^ (r + 1 - M.card) * Cmark ^ M.card *
          R ^ m * (2 : ℝ) ^ (m + M.card - 1)
        have ht := (hv r ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩).2
        by_cases hk : k ≤ M.card
        · by_cases h : M.card ≤ m
          · simp only [ite_eq_left h] at ht ⊢
            apply (div_le_iff₀ hDamp).mpr
            have hpow : damp ^ M.card ≤ damp ^ k := pow_le_pow_of_le_one hdamp.le hdamp₁ hk
            have ha : 0 ≤ A := by dsimp [A, U]; positivity
            calc
              _ ≤ A * damp ^ M.card := ht.trans_eq (by dsimp only [A]; rw [mul_pow]; ring)
              _ ≤ A * damp ^ k := mul_le_mul_of_nonneg_left hpow ha
          · simpa only [ite_eq_right h, div_le_iff₀ hDamp, zero_mul] using ht
        · simp only [v, f, row, ite_eq_right hk, tsum_zero, zero_div]
          split_ifs <;> positivity)
    rw [← Finset.sum_coe_sort] at h
    simp_rw [hb] at h
    rw [← Finset.sum_div] at h
    convert (div_le_iff₀ hDamp).mp h using 1
    dsimp only [L]
    ring
  exact vacuumRows_sum_of_arity row (fun u => hf₀ u.1 u.2.2.1 u.2.1 u.2.2.2)
    (L ^ m * damp ^ k) hf (fun r M => (hv r M).1) hsum

/-- The vacuum Taylor series of a sampled shell on the packed support
radius. Its pointwise bound is uniform in the ordered physical tuple. -/
theorem sourceRGSourceOnlyScaleTerm_taylor_of_fixedMarkBudgets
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
    (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρ)
    {Cmark R : ℝ} (hCmark : 0 ≤ Cmark) (hR : 0 < R)
    (hDegree : ∀ m : ℕ, m ≠ 0 →
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * infraredScale D.shell j)) ^ (n + 2) * B (n + 2) m
      Summable a ∧ ∑' n, a n ≤ Cmark * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) * R ^ m)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 4)
    (hCap : ∀ f l (e : Fin l → CoefficientRgEdge), 2 ≤ f → Bfix f l e ≤ B f l)
    (E : Finset CoefficientRgEdge) {radius : ℝ} (hradius : 0 < radius) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningFixedMarkBudget D shells H V w j κ Bfix →
    (∀ n α x, AnalyticOnNhd ℂ
      (fun A : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference D shells H V
        (coefficientRgFirstStepSourceField w D.shell.p) j A n α x) (Metric.ball 0 radius)) →
    let C := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * R
    C * (E.card : ℝ) * radius ≤ 1 / 2 →
    let S := sourceRGSourceOnlyScaleTerm D shells H V (F := E)
      (coefficientRgFirstStepSourceField w D.shell.p) j
    (∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) S p 0 (ENNReal.ofReal radius)) ∧
    (∀ (m : ℕ) (e : Fin m → E), coefficientRgSourceTaylorReadout S e =
      ∑' u, coefficientRgSourceTaylorReadout (fun A => sourceRGRunningVacuumTerm D shells H V
        (coefficientRgFirstStepSourceField w D.shell.p) j A u) e) ∧
    ∀ (m : ℕ) (e : Fin m → E), ‖coefficientRgSourceTaylorReadout S e‖ ≤
      C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e)))) := by
  intro s w hAnalytic hMarked hDisc C hPacking S
  let damp := (2 : ℝ) ^ (-(3 : ℝ) * j / 4)
  have hdamp : 0 < damp := Real.rpow_pos_of_pos (by norm_num) _
  have hdamp₁ : damp ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith)
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _)))
      (lt_of_lt_of_le one_pos (le_max_left _ _))) hR
  obtain ⟨hPower, hReadout, hPoint⟩ :=
    sourceRGSourceOnlyScaleTerm_taylor_of_runningRowBounds D shells H V w j E hC
      (div_nonneg G.kappa_nonneg (Real.sqrt_nonneg _)) hradius hPacking hDisc
      (fun rootMark e => by
        have h := sourceRGRunningVacuumTaylorRows_summable_of_fixedMarkBudgets_and_markedCard
          Q Kf L₀ M₀ sites y D shells H V j hρ hCpoint G hpoint hU B hB Bfix hOrdinary
          hCmark hR.le hdamp hdamp₁ hDegree hSmall 1 rootMark e
            (fun f l i hf => hCap f l (fun k => (e (i k)).val) hf) hAnalytic hMarked
        have hcard (u : SourceRGRunningVacuumIndex) : 1 ≤ u.2.2.1.val.card :=
          Finset.card_pos.mpr (Finset.mem_filter.mp u.2.2.1.property).2
        dsimp only at h
        simp only [hcard, ite_true, pow_one] at h
        let t := κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e))
        have hWeight := sourceRGFixedMarkOutgoingWeight_ge_sourceDiameter
          G.kappa_nonneg G.scale_pos.le (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e)
        let f (u : SourceRGRunningVacuumIndex) := ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) j A u) e‖
        let major (u : SourceRGRunningVacuumIndex) :=
          sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e) * f u
        let row (u : SourceRGRunningVacuumIndex) := Real.exp t * f u
        have hDom (u) : row u ≤ major u := mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)
        have hsum : Summable row := h.1.of_nonneg_of_le (fun u => mul_nonneg (Real.exp_nonneg _)
          (norm_nonneg _)) hDom
        exact ⟨hsum, (hsum.tsum_le_tsum hDom h.1).trans h.2⟩)
  exact ⟨hPower, hReadout, hPoint⟩

/-- The current vacuum merger pays the decay of both marked children
and the spatial weight at its own shell, on the actual fixed-tuple
recursion. The same carrier and sign convention include repeated edges. -/
theorem sourceRGTwoSourceCurrentMerger_sum_le_of_fixedMarkBudgets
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
    (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρ)
    {Cmark R : ℝ} (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R)
    (hDegree : ∀ m : ℕ, m ≠ 0 →
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * infraredScale D.shell j)) ^ (n + 2) * B (n + 2) m
      Summable a ∧ ∑' n, a n ≤ Cmark * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) * R ^ m)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 4)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E)
    (hCap : ∀ (f l : ℕ) (i : Fin l ↪ Fin 2), 2 ≤ f →
      Bfix f l (fun k => (e (i k)).val) ≤ B f l) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningFixedMarkBudget D shells H V w j κ Bfix →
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
  have h := sourceRGRunningVacuumTaylorRows_summable_of_fixedMarkBudgets_and_markedCard
    Q Kf L₀ M₀ sites y D shells H V j hρ hCpoint G hpoint hU B hB Bfix hOrdinary
    hCmark hR hdamp hdamp₁ hDegree hSmall 2 (0 : Fin 2) e hCap hAnalytic hMarked
  let f (u : SourceRGRunningVacuumIndex) :=
    coefficientRgSourceTaylorReadout
      (fun A => sourceRGRunningVacuumTerm D shells H V
        (coefficientRgFirstStepSourceField w D.shell.p) j A u) e
  let a (u : SourceRGRunningVacuumIndex) :=
    if 2 ≤ u.2.2.1.val.card then Real.exp t * ‖f u‖ else 0
  let W := sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e)
  let major (u : SourceRGRunningVacuumIndex) := if 2 ≤ u.2.2.1.val.card then W * ‖f u‖ else 0
  have hMajor : Summable major ∧ ∑' u, major u ≤ L ^ 2 * damp ^ 2 := h
  have hW : Real.exp t ≤ W :=
    sourceRGFixedMarkOutgoingWeight_ge_sourceDiameter G.kappa_nonneg G.scale_pos.le _ _
  have hDom (u : SourceRGRunningVacuumIndex) : a u ≤ major u := by
    unfold a major
    split_ifs
    · exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
    · exact le_rfl
  have hSumA : Summable a := hMajor.1.of_nonneg_of_le (fun u => by unfold a; split_ifs <;> positivity) hDom
  have ha : Summable a ∧ ∑' u, a u ≤ L ^ 2 * damp ^ 2 :=
    ⟨hSumA, (hSumA.tsum_le_tsum hDom hMajor.1).trans hMajor.2⟩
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

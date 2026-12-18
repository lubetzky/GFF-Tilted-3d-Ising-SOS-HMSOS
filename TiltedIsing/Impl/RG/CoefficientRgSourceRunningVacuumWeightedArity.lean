-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumWeightedDegrees
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumArity
import Mathlib.Tactic

/-! # Complete-degree reserve over all planar vacuum arities -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal NNReal

/-- Sum the degree-weighted scalar Taylor rows using the two small
incoming masses. At least one child is marked, so its spatial pin
keeps the leading marked mass in the bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem sourceRGRunningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets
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
    {a : ℝ} (ha : 0 ≤ a)
    (hOrdinary : (4 * a) * Real.sqrt Cgram ≤ ρ)
    {Cmark R : ℝ} (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R)
    (hOrdSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 4)
    (hMarkSmall : 2 * (Cpoint / Cgram) * Cmark ≤ 1 / 4)
    {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E)
    (hDegree : ∀ l : ℕ, l ≠ 0 →
      let a (n : ℕ) := ((8 * a) * Real.sqrt (Cgram * infraredScale D.shell j)) ^ (n + 2) * B (n + 2) l
      Summable a ∧ ∑' n, a n ≤ Cmark * R ^ l)
    (hCap : ∀ (f l : ℕ) (i : Fin l ↪ Fin m), 2 ≤ f →
      Bfix f l (fun k => (e (i k)).val) ≤ B f l) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningFixedMarkBudget D shells H V w j κ Bfix →
    let weight (u : SourceRGRunningVacuumIndex) := ∏ i, a ^ (u.2.1.degree i + 2)
    let row (u : SourceRGRunningVacuumIndex) :=
      weight u *
        (sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout
            (fun t => sourceRGRunningVacuumTerm D shells H V
              (coefficientRgFirstStepSourceField w D.shell.p) j t u) e‖)
    Summable row ∧ ∑' u, row u ≤ 4 * Cmark * (2 * R) ^ m := by
  intro s w hAnalytic hMarked weight row
  let S := VacuumMarkedSets
  let Z (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) := VacuumPositions d
  let f (r : ℕ) (M : S r) (d : SourceRGVacuumColorDatum (r + 1)) (z : Z r d) :=
    row ⟨r, d, M, z⟩
  let v (r : ℕ) (M : S r) := ∑' d, ∑' z, f r M d z
  let U := (Cint / Cgram) *
    ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ s).toReal
  let X := 2 * (Cpoint / Cgram) * Cmark
  have hs := G.scale_pos
  have hCg := G.gram_pos
  have hCi := G.line_pos
  have hU₀ : 0 ≤ U := mul_nonneg (div_nonneg hCi.le hCg.le) ENNReal.toReal_nonneg
  have hX₀ : 0 ≤ X := by dsimp only [X]; positivity
  have hrow (u : SourceRGRunningVacuumIndex) : 0 ≤ row u :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg ha _)
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  have hf (r : ℕ) (M : S r) (d : SourceRGVacuumColorDatum (r + 1)) :
      Summable (f r M d) := by
    have ht := (sourceRGRunningVacuumTaylorRow_sum_le_of_fixedMarkBudget Q Kf L₀ M₀ sites y
      D shells H V j hρ hCpoint G hpoint hU Bfix B r d M rootMark e
      (fun f l i hf _ => hCap f l i hf) hAnalytic hMarked).1.mul_left
        ((∏ i, a ^ (d.degree i + 2)) / (s ^ 2) ^ r)
    have hsn : (s ^ 2) ^ r ≠ 0 := by positivity
    apply ht.congr
    intro z
    change ((∏ i, a ^ (d.degree i + 2)) / (s ^ 2) ^ r) *
      (((s ^ 2) ^ r * _) * _) = _
    rw [mul_assoc, ← mul_assoc ((∏ i, a ^ (d.degree i + 2)) / (s ^ 2) ^ r),
      div_mul_cancel₀ _ hsn]
  have hv (r : ℕ) (M : S r) :
      (Summable fun d => ∑' z, f r M d z) ∧
        v r M ≤ Cmark * (2 * R) ^ m * (1 / 4 : ℝ) ^ r := by
    have ht := sourceRGRunningVacuumTaylorDegrees_weighted_le_of_fixedMarkBudgets Q Kf L₀ M₀ sites y
      D shells H V j hρ hCpoint G hpoint hU B hB Bfix ha hOrdinary hCmark hR
      r M rootMark e (fun l hl _ => hDegree l hl) (fun f l i hf _ => hCap f l i hf) hAnalytic hMarked
    have hGroup (d : SourceRGVacuumColorDatum (r + 1)) :
        ∑' z, f r M d z =
          (∏ i, a ^ (d.degree i + 2)) *
            ∑' z : Z r d, sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ)
              (Subtype.val ∘ e) *
              ‖coefficientRgSourceTaylorReadout
                (fun t => sourceRGRunningVacuumTerm D shells H V
                  (coefficientRgFirstStepSourceField w D.shell.p) j t ⟨r, d, M, z⟩) e‖ := by
      let W := ∏ i, a ^ (d.degree i + 2)
      let g (z : Z r d) :=
        sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout
            (fun t => sourceRGRunningVacuumTerm D shells H V
              (coefficientRgFirstStepSourceField w D.shell.p) j t ⟨r, d, M, z⟩) e‖
      change (∑' z, W * g z) = W * ∑' z, g z
      exact tsum_mul_left (α := ℝ) (a := W) (f := g)
    unfold v
    simp_rw [hGroup]
    refine ⟨ht.1, ht.2.trans ?_⟩
    have hPos := Finset.card_pos.mpr (Finset.mem_filter.mp M.property).2
    have hCard : M.val.card ≤ r + 1 := by
      simpa only [Fintype.card_fin] using M.val.card_le_univ
    by_cases hm : M.val.card ≤ m
    · rw [ite_eq_left hm]
      have hAdd : m + M.val.card - 1 = m + (M.val.card - 1) := by omega
      have hPred : Cmark ^ M.val.card = Cmark ^ (M.val.card - 1) * Cmark := by
        rw [← pow_succ]
        congr 1
        omega
      have hDegreeEq : (r + 1 - M.val.card) + (M.val.card - 1) = r := by omega
      calc
        _ = Cmark * (2 * R) ^ m * (U ^ (r + 1 - M.val.card) * X ^ (M.val.card - 1)) := by
          change (Cpoint / Cgram) ^ _ * U ^ _ * Cmark ^ _ * R ^ _ * (2 : ℝ) ^ _ = _
          rw [hAdd, pow_add (2 : ℝ), hPred]
          simp only [X, mul_pow]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (mul_le_mul (pow_le_pow_left₀ hU₀ hOrdSmall _) (pow_le_pow_left₀ hX₀ hMarkSmall _)
            (pow_nonneg hX₀ _) (by positivity)).trans_eq ?_
          rw [← pow_add, hDegreeEq]
    · rw [ite_eq_right hm]
      positivity
  have hsum (r : ℕ) : (∑ M : S r, v r M) ≤
      (4 * Cmark * (2 * R) ^ m) * (1 / 2 : ℝ) ^ (r + 1) := by
    let b := Cmark * (2 * R) ^ m * (1 / 4 : ℝ) ^ r
    have hb : 0 ≤ b := by unfold b; positivity
    have hCard : Fintype.card (S r) ≤ 2 ^ (r + 1) := by
      simpa only [Fintype.card_finset, Fintype.card_fin] using
        Fintype.card_le_of_injective (fun M : S r => M.val) Subtype.val_injective
    calc
      _ ≤ ∑ _ : S r, b := Finset.sum_le_sum fun M _ => (hv r M).2
      _ ≤ (2 : ℝ) ^ (r + 1) * b := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hb
      _ = _ := by
        unfold b
        rw [pow_succ (2 : ℝ), pow_succ (1 / 2 : ℝ), ← mul_assoc (2 ^ r * 2)]
        calc
          _ = (4 * Cmark * (2 * R) ^ m) * ((2 : ℝ) ^ r * (1 / 4 : ℝ) ^ r) * (1 / 2) := by ring
          _ = _ := by rw [← mul_pow, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, mul_assoc]
  exact vacuumRows_sum_of_arity row hrow _ hf (fun r M => (hv r M).1) hsum

end TiltedIsing.Impl.RG

end

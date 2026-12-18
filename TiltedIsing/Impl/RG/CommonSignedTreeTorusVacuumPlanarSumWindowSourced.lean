-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumContactCoefficient
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowLogSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowOrderMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowNonvanishing
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumContactCoefficient
import TiltedIsing.Impl.RG.FirstTreesInputWindowRoot
import Mathlib.Tactic

/-! # The original sourced window uses its rooted activity reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

private theorem vacuumPlanarWindowAmplitude_norm_le_split
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge) (P : TorusFirstTreesPlanarInput)
    (A : Fin 2 → ℂ) {a : ℝ} (hA : ‖A‖ < min (a/2) (1/4)) :
    ‖vacuumPlanarWindowAmplitude D β ξ w e A P‖ ≤
      2 * (∑ c, (if P.isRight then a else 1) * vacuumPlanarSplitCoefficient Q w c P) := by
  classical
  let x := ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0
  have hx : ‖x‖ ≤ 2 * ‖A‖ := by
    calc
      _ ≤ ∑ i : Fin 2, ‖if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin 2, ‖A‖ := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · exact norm_le_pi_norm A i
        · simp
      _ = _ := by simp [two_mul]
  have hx₁ : ‖x‖ ≤ 1/2 := by linarith [hA.trans_le (min_le_right _ _)]
  have hexp : ‖Complex.exp x‖ ≤ 2 :=
    (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.mpr hx₁).trans (by
      have hh := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
      norm_num at hh ⊢
      exact hh))
  have hfree : ‖Complex.exp x - 1‖ ≤ 2*a := by
    have hh := Complex.norm_exp_sub_one_le (hx₁.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    linarith [hA.trans_le (min_le_left _ _)]
  have hraw (hP : P.isRight = false) :
      ‖(-1 : ℂ)^P.edges.card * (P.bareCoefficient D β ξ *
        ∏ t ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) t)‖ ≤
      ∑ c, vacuumPlanarSplitCoefficient Q w c P := by
    have hh := vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q w P []
    simpa only [vacuumPlanarAllocatedAmplitude, hP, Bool.false_eq_true, false_and, ite_false,
      List.map_nil, List.prod_nil, mul_one] using hh
  unfold vacuumPlanarWindowAmplitude
  change ‖_ * (if P.isRight then Complex.exp x - 1 else Complex.exp x)‖ ≤ _
  rw [norm_mul]
  cases P with
  | inl p =>
    have hn := hraw rfl
    simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false, one_mul]
    have hnonneg : 0 ≤ ∑ c, vacuumPlanarSplitCoefficient Q w c (.inl p) :=
      Finset.sum_nonneg (fun c _ => vacuumPlanarSplitCoefficient_nonneg Q w c (.inl p))
    rw [mul_comm 2]
    exact mul_le_mul hn hexp (norm_nonneg _) hnonneg
  | inr f =>
    let P : TorusFirstTreesPlanarInput := .inr f
    let b := ‖P.bareCoefficient D β ξ‖ * ‖∏ t ∈ P.edges,
      rgPlanarBerezinEdgeCoefficient w (fun _ => 1) t‖
    simp only [Sum.isRight_inr, ite_true, Fintype.sum_bool, vacuumPlanarSplitCoefficient,
      Bool.false_eq_true, ite_false, mul_zero, zero_add, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    change b * ‖Complex.exp x - 1‖ ≤ 2 * (a * b)
    calc
      _ ≤ b * (2*a) := mul_le_mul_of_nonneg_left hfree (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring

/-- A single rooted source-disc majorant controls the original connected orders
before the two labelled derivatives are applied. -/
theorem vacuumPlanarWindow_orderMajorant_of_rootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (e : Fin 2 → CoefficientRgEdge) (ha' : 0 < a)
    (window : Finset HexVertex) {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (hsite : ∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let act P := 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let C : Matrix (Fin n) (Fin n) ℂ := fun i l => f (site i - site l)
    let Y (A : Fin 2 → ℂ) := ∑ P ∈ vacuumPlanarWindowInputs window,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e A) P
    let c (k : ℕ) (A : Fin 2 → ℂ) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (Y A)) (k+1)
    (∀ x ∈ window, firstTreePatternSeries TorusFirstTreesPlanarInput.support act
      (vacuumPlanarAbsorbedLine f) x ≠ ⊤) →
    ∃ (R : ℝ) (M : ℕ → ℝ), 0 < R ∧ Summable M ∧ ∀ k A, ‖A‖ < R → ‖c k A‖ ≤ M k := by
  classical
  intro f act C Y c hRoot
  let R := min (a/2) (1/4)
  have hR : 0 < R := lt_min (half_pos ha') (by norm_num)
  let m₀ (k : ℕ) := ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
    if (p 0).support ⊆ window then
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support act (vacuumPlanarAbsorbedLine f) p /
        (k.factorial : ℝ≥0∞) else 0
  have hm₀ : (∑' k, m₀ k) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr hRoot)
    (firstTreePatternTupleWeight_window_le _ _ _ _ vacuumPlanarInput_support_nonempty)
  refine ⟨R, fun k => (m₀ k).toReal, hR, ENNReal.summable_toReal hm₀, ?_⟩
  intro k A hA
  have h := vacuumPlanarWindow_order_le_of_activity Q S O j K hK u W B hGram
    L M m a hm ha hdet hlocal hmass window (vacuumPlanarWindowInputs window)
    (fun P hP => (mem_vacuumPlanarWindowInputs window P).mp hP) site loc hsite
    k (vacuumPlanarWindowAmplitude D β ξ K.weights e A)
    (fun P _ => vacuumPlanarWindowAmplitude_norm_le_split Q K.weights e P A hA)
  have hk : ENNReal.ofReal ‖c k A‖ ≤ m₀ k := h
  have hf : m₀ k ≠ ⊤ := ne_top_of_le_ne_top hm₀ (ENNReal.le_tsum k)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg (c k A))] using ENNReal.toReal_mono hf hk

/-- The original incidence reserve also pays for the doubled
activity needed on the source disc. Each planar endpoint contains an edge. -/
theorem vacuumPlanarWindow_doubledActivity_rooted_ne_top
    (A : TorusFirstTreesPlanarInput → ℝ≥0∞) (g : HexVertex → HexVertex → ℝ≥0∞)
    (x : HexVertex)
    (h : firstTreePatternSeries TorusFirstTreesPlanarInput.support
      (fun P => A P * (1 + (P.edges.card : ℝ≥0∞))) g x ≠ ⊤) :
    firstTreePatternSeries TorusFirstTreesPlanarInput.support (fun P => 2 * A P) g x ≠ ⊤ := by
  refine ne_top_of_le_ne_top h (firstSourcePatternSeries_mono_activity _ _ _ _ (fun P => ?_) x)
  have hc : 1 ≤ P.edges.card := by
    apply Finset.one_le_card.mpr
    cases P with
    | inl p =>
      obtain ⟨e, he⟩ := p.nonempty
      exact ⟨e, p.2.1.mem_toFinset.mpr he⟩
    | inr e => exact Finset.singleton_nonempty e.val
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have hc' : (1 : ℝ≥0∞) ≤ (P.edges.card : ℝ≥0∞) := by exact_mod_cast hc
  simpa only [one_add_one_eq_two, add_comm (P.edges.card : ℝ≥0∞) 1] using add_le_add_left hc' 1

end TiltedIsing.Impl.RG.Packet3


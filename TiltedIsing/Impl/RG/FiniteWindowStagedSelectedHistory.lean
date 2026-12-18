-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedRetainedRow
public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedPairing
import all TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedHaarPin
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import TiltedIsing.Impl.Reference.LabelledPeriodSigns

/-! # Signed selected-vertex histories on the outgoing position carrier -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoRun

/-- A fixed Wick history on mixed vertex measures pairs with the absolute-position
retained row, with the test's image signs and all fast endpoint signs included. -/
theorem stagedSelectedHistory_pair_eq_retainedRow_atPrescribedRatio_of_imageSigns
    (w : Window) (ζ : ℂ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r+1) → StagedTerm w) (o : Fin p ↪ Fin (r+1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
    (τ : Pos K.degree 0 → ℂ) (hτ : Measurable τ) (B : ℝ) (hB : ∀ x, ‖τ x‖ ≤ B)
    (hImage : ∀ (y : Pos K.degree 0) (k : Fin K.degree ⊕ Fin 0 → ℤ × ℤ),
      τ (fun l => y l + referenceUV_imageDisplacement (stagedTorus w) (k l)) =
        referenceUV_liftSign k * τ y) :
    let T := stagedTorus w
    let Y := ∀ i, Pos (tt i).f 0
    let zero : Fin p → ReferenceUVSquareTorus T := 0
    let ord (i : Fin (r+1)) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    (∫ᵛ y : Y, τ (stagedMixedRetainedHistoryPositions tt o K (y,zero)) *
      stagedMixedRetainedHistoryDensity_atPrescribedRatio w ζ j tt o K H 1 (y,zero)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (stagedVertexMeasure tt ord)]) =
      ∫ᵛ x, τ x ∂[ContinuousLinearMap.mul ℝ ℂ; stagedMixedRetainedHistoryRow_atPrescribedRatio w ζ j tt o K H 1] := by
  classical
  intro T Y zero ord
  let x (y : Y) : Pos K.degree 0 :=
    Sum.elim (fun l => y (K.pick (.inr (.inr l))).1 (.inl (K.pick (.inr (.inr l))).2)) Fin.elim0
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let A := K.occurrences
  let pick := K.pick
  let dirs (i : Fin (r+1)) := (tt i).dirs
  let b (i : Fin K.pairs) := pick (.inl i)
  let e (i : Fin K.pairs) := pick (.inr (.inl i))
  let out (l : Fin K.degree) := pick (.inr (.inr l))
  let χ (i : Fin K.pairs) := ((tt (b i).1).β (b i).2).1
  let ψ (i : Fin K.pairs) := ((tt (e i).1).β (e i).2).1
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let : Fact (0 < T) := ⟨hT⟩
  let z := ζ
  let endpoints (y : Y) := ((fun i => y (b i).1 (Sum.inl (b i).2)),
    (fun i => y (e i).1 (Sum.inl (e i).2)))
  let d (i : Fin K.pairs) := dirs (b i).1 (b i).2
  let δ (i : Fin K.pairs) := dirs (e i).1 (e i).2
  obtain ⟨hCov, compact, hK, hMem⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L z j χ ψ d δ
  have hp : Continuous endpoints :=
    (continuous_pi fun i => (continuous_apply (Sum.inl (b i).2)).comp
      (continuous_apply (b i).1)).prodMk
      (continuous_pi fun i => (continuous_apply (Sum.inl (e i).2)).comp
        (continuous_apply (e i).1))
  let cov (y : Y) :=
    torusCovarianceAtRatio w.D z j w.L χ ψ (endpoints y).1 (endpoints y).2 d δ
  have hx : Measurable x := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact (measurable_pi_apply _).comp (measurable_pi_apply (out l).1)
    | inr l => exact l.elim0
  let F (y : Y) := τ (x y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
  have hd := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hb (y : Y) : ‖nativePositionHistoryDensity A (cov y) H.1.val H.2.val‖ ≤ B' :=
    hB' _ (hMem (endpoints y))
  have hF : Measurable F := (hτ.comp hx).mul (hd.comp (hCov.comp hp)).measurable
  have hBound (y : Y) : ‖F y‖ ≤ max 0 B * max 0 B' := by
    simp only [F, norm_mul]
    exact mul_le_mul ((hB _).trans (le_max_right _ _)) ((hb y).trans (le_max_right _ _))
      (norm_nonneg _) (le_max_left _ _)
  have hImages : ∀ y (k : ∀ i, Fin (tt i).f ⊕ Fin 0 → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, referenceUV_liftSign (k i)) * F y := by
    intro y k
    let y' (i) (l) := y i l + referenceUV_imageDisplacement T (k i l)
    let a (i : Fin K.pairs) := referenceDensityTorusImageSign (k (b i).1 (.inl (b i).2))
    let a' (i : Fin K.pairs) := referenceDensityTorusImageSign (k (e i).1 (.inl (e i).2))
    let k' (l : Fin K.degree ⊕ Fin 0) := Sum.elim (fun l => k (out l).1 (.inl (out l).2))
      Fin.elim0 l
    have hout : x y' = fun l => x y l + referenceUV_imageDisplacement T (k' l) := by
      funext l
      cases l with
      | inl l => rfl
      | inr l => exact l.elim0
    have hC (i l) : cov y' i l = a i * cov y i l * a' l := by
      change torusCovarianceAtRatio w.D z j w.L χ ψ (endpoints y').1 (endpoints y').2 d δ i l =
        a i * torusCovarianceAtRatio w.D z j w.L χ ψ (endpoints y).1 (endpoints y).2 d δ i l * a' l
      simp only [torusCovarianceAtRatio, Matrix.of_apply, endpoints, y', T, stagedTorus, a, a']
      have hT' : 0 < packet7InitialRadius w.D / 2 * w.L := hT
      simp only [nativeOrdinaryOccurrenceJet_add_image _ _ _ hT',
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hProd : (∏ i, a i) * ((∏ i, a' i) * referenceUV_liftSign k') =
        ∏ i, referenceUV_liftSign (k i) := by
      let v (p : Σ i, Fin (tt i).f) := referenceDensityTorusImageSign (k p.1 (.inl p.2))
      have h := (pick.prod_comp v).trans (Fintype.prod_sigma' fun i l => v ⟨i,l⟩)
      simpa only [a, a', b, e, v, k', out, referenceUV_liftSign, Fintype.prod_sum_type,
        Sum.elim_inl] using h
    change F y' = _
    unfold F
    have hTest := hImage (x y) k'
    change τ (fun l => x y l + referenceUV_imageDisplacement T (k' l)) = _ at hTest
    rw [hout, hTest, ← hProd,
      retainedHistoryDensity_mul_endpointFactors A H.1.val H.2.val _ _ a a' hC]
    ring
  have hEval (y : Y) (a : Fin p → ReferenceUVSquareTorus T) :
      F (fun i l => y i l + referenceUV_squareCellLift T (stagedOrdinaryShift o a i)) =
        τ (stagedMixedRetainedHistoryPositions tt o K (y,a)) *
          stagedMixedRetainedHistoryDensity_atPrescribedRatio w ζ j tt o K H 1 (y,a) := by
    simp only [F, x, cov, endpoints, stagedMixedRetainedHistoryPositions, stagedMixedRetainedHistoryDensity_atPrescribedRatio,
      stagedMixedHistoryPlacement, one_mul, A, pick, b, e, χ, ψ, d, δ, dirs, z, Function.comp_def]
    rfl
  have hZero (i : Fin (r+1)) : stagedOrdinaryShift o zero i = 0 := by
    unfold stagedOrdinaryShift
    split <;> rfl
  simp_rw [show ∀ y : Y, τ (stagedMixedRetainedHistoryPositions tt o K (y,zero)) *
      stagedMixedRetainedHistoryDensity_atPrescribedRatio w ζ j tt o K H 1 (y,zero) = F y from fun y => by
      simpa only [hZero, referenceUV_squareCellLift_zero, add_zero] using (hEval y zero).symm]
  rw [stagedVertexMeasure_pair_eq_ordinaryShifts_of_imageSigns w tt o F hF _ hBound hImages,
    (stagedMixedRetainedHistoryRow_spec_atPrescribedRatio w ζ j tt o K H 1).2.2.2 τ hτ B hB]
  apply VectorMeasure.integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with a
  exact hEval y a

/-- The image-signed retained history read at the selected ratio. -/
theorem stagedSelectedHistory_pair_eq_retainedRow_of_imageSigns
    (w : Window) (g : ℝ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r+1) → StagedTerm w) (o : Fin p ↪ Fin (r+1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
    (τ : Pos K.degree 0 → ℂ) (hτ : Measurable τ) (B : ℝ) (hB : ∀ x, ‖τ x‖ ≤ B)
    (hImage : ∀ (y : Pos K.degree 0) (k : Fin K.degree ⊕ Fin 0 → ℤ × ℤ),
      τ (fun l => y l + referenceUV_imageDisplacement (stagedTorus w) (k l)) =
        referenceUV_liftSign k * τ y) :
    let T := stagedTorus w
    let Y := ∀ i, Pos (tt i).f 0
    let zero : Fin p → ReferenceUVSquareTorus T := 0
    let ord (i : Fin (r+1)) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    (∫ᵛ y : Y, τ (stagedMixedRetainedHistoryPositions tt o K (y,zero)) *
      stagedMixedRetainedHistoryDensity w g j tt o K H 1 (y,zero)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (stagedVertexMeasure tt ord)]) =
      ∫ᵛ x, τ x ∂[ContinuousLinearMap.mul ℝ ℂ; stagedMixedRetainedHistoryRow w g j tt o K H 1] :=
  stagedSelectedHistory_pair_eq_retainedRow_atPrescribedRatio_of_imageSigns w (zAt w g j) j tt o K H τ hτ B hB hImage

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

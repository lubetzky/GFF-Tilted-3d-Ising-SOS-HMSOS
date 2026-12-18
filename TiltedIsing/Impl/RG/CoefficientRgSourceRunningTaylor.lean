-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumForest
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
public import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport
import TiltedIsing.Impl.RG.CoefficientRgSourceMajorizedTaylor
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import Mathlib.Tactic

/-! # Absolute Taylor summation of the running vacuum rows -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal NNReal

/-- The arity, field-free Wick datum, marked input slots and internal
configuration in a signed row of the running scalar. -/
abbrev SourceRGRunningVacuumIndex :=
  Σ r : ℕ, Σ d : SourceRGVacuumColorDatum (r + 1),
    Σ _ : ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty),
      let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
      Fin (q + q) → JetLeg × (ℤ × ℤ)

/-- One signed term of the running scalar, including the field and
branching factorials. A marked slot contains the actual source-dependent
part of the running field. -/
@[expose] noncomputable def sourceRGRunningVacuumTerm (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) (j : ℕ)
    (A : CoefficientRgFiniteSource F) (u : SourceRGRunningVacuumIndex) : ℂ :=
  let ⟨r, d, M, z⟩ := u
  ((r + 1).factorial : ℂ)⁻¹ * (jetKernelOneStepDatumNormalization d.family *
    sourceRGVacuumForestRow (sourceRGPairing D shells j) d (fun i =>
      if i ∈ M.val then sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
      else (sourceRGSourceFreeInput D shells H V₀ j).value) z)

/-- Absolute convergence of the signed rows ties the joint sum to the
actual scalar of the prescribed sampled ordinary flow
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningVacuum_hasSum_of_summable (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) (j : ℕ)
    (A : CoefficientRgFiniteSource F)
    (h : Summable fun u => ‖sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A u‖) :
    HasSum (sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A)
      (sourceRGSourceOnlyScaleTerm D shells H V₀ δ₀ j A) := by
  classical
  let f := sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A
  suffices he : (∑' u, f u) = sourceRGSourceOnlyScaleTerm D shells H V₀ δ₀ j A by
    exact he ▸ h.of_norm.hasSum
  rw [sourceRGSourceOnlyScaleTerm_eq_forest]
  change (∑' u : Σ r : ℕ, _, f u) = _
  rw [h.of_norm.tsum_sigma]
  apply tsum_congr
  intro r
  have hr := ((summable_sigma_of_nonneg (fun u => norm_nonneg (f u))).mp h).1 r
  rw [hr.of_norm.tsum_sigma]
  apply tsum_congr
  intro d
  have hd := ((summable_sigma_of_nonneg (fun u => norm_nonneg (f ⟨r, u⟩))).mp hr).1 d
  rw [hd.of_norm.tsum_sigma, tsum_fintype, Finset.mul_sum]
  let S := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty
  let b (M : Finset (Fin (r + 1))) :=
    ((r + 1).factorial : ℂ)⁻¹ * (jetKernelOneStepDatumNormalization d.family *
      ∑' z, sourceRGVacuumForestRow (sourceRGPairing D shells j) d (fun i =>
        if i ∈ M then sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
        else (sourceRGSourceFreeInput D shells H V₀ j).value) z)
  calc
    _ = ∑ M : S, b M.val := by
      apply Finset.sum_congr rfl
      intro M _
      dsimp only [b]
      rw [← tsum_mul_left, ← tsum_mul_left]
      rfl
    _ = _ := Finset.sum_coe_sort S b

/-- Each signed row at the first infrared step is analytic at zero in
the original logarithmic sources. Its marked slots are coefficients of
the actual first-step kernel, and its other factors are source
independent (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningVacuumTerm_zero_analyticAt_of_markedNorm
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤) {F : Finset CoefficientRgEdge}
    (u : SourceRGRunningVacuumIndex) :
    AnalyticAt ℂ (fun A : CoefficientRgFiniteSource F =>
      sourceRGRunningVacuumTerm D shells H V₀ (coefficientRgFirstStepSourceField w D.shell.p)
        0 A u) 0 := by
  classical
  rcases u with ⟨r, d, M, z⟩
  simp only [sourceRGRunningVacuumTerm, sourceRGVacuumForestRow, sourceRGSourceFieldDifference,
    jetKernelOneStepInputProduct]
  refine analyticAt_const.fun_mul (analyticAt_const.fun_mul (AnalyticAt.fun_mul ?_ analyticAt_const))
  apply Finset.analyticAt_fun_prod
  intro i _
  simp only [sourceRGRawMaskedInput]
  split_ifs
  · exact coefficientRgFirstStepSourceField_analyticAt_of_markedNorm w a c ρ hρ h
      D.shell.p F _ _ _
  · exact analyticAt_const
  · exact analyticAt_const

/-- A joint Taylor majorant for the actual signed rows gives the Taylor
series of the running scalar at the same radius. The shell sum and the
Taylor-order sum are exchanged under the single joint absolute
summability hypothesis (the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem sourceRGSourceOnlyScaleTerm_hasPowerSeries_of_rowMajorant
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) (j : ℕ)
    {R : ℝ} (hR : 0 < R)
    (p : SourceRGRunningVacuumIndex → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ)
    (hp : ∀ u, HasFPowerSeriesOnBall
      (fun A => sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A u) (p u) 0 (ENNReal.ofReal R))
    (h : Summable fun a : ℕ × SourceRGRunningVacuumIndex => ‖p a.2 a.1‖ * R ^ a.1) :
    HasFPowerSeriesOnBall (sourceRGSourceOnlyScaleTerm D shells H V₀ δ₀ j)
      (fun n => ∑' u, p u n) 0 (ENNReal.ofReal R) := by
  let e := Equiv.sigmaEquivProd ℕ SourceRGRunningVacuumIndex
  have hTaylor := coefficientRgSource_hasFPowerSeriesOnBall_of_normMajorant
    (τ := fun _ => SourceRGRunningVacuumIndex) (fun n u => p u n) hR (e.summable_iff.mpr h)
  refine hTaylor.congr (fun A hA => ?_)
  have hAn : ‖A‖ < R := by
    simpa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] using hA
  let f (a : ℕ × SourceRGRunningVacuumIndex) := p a.2 a.1 (fun _ => A)
  have hn : Summable fun a => ‖f a‖ := by
    apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro a
    refine ((p a.2 a.1).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAn.le _) (norm_nonneg _)
  have hfibre (u : SourceRGRunningVacuumIndex) :
      HasSum (fun n => f (n, u)) (sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A u) := by
    simpa only [zero_add] using (hp u).hasSum hA
  have hm := ((summable_sigma_of_nonneg
    (fun a : Σ _ : SourceRGRunningVacuumIndex, ℕ => norm_nonneg (f (a.2, a.1)))).mp
      (((Equiv.sigmaEquivProd SourceRGRunningVacuumIndex ℕ).trans
        (Equiv.prodComm _ _)).summable_iff.mpr hn)).2
  have hs : Summable fun u => ‖sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A u‖ :=
    hm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => by
      rw [← (hfibre u).tsum_eq]
      exact norm_tsum_le_tsum_norm (hn.comp_injective (fun _ _ hh => congrArg Prod.fst hh)))
  have hsum := sourceRGRunningVacuum_hasSum_of_summable D shells H V₀ δ₀ j A hs
  calc
    ∑' a : Σ _ : ℕ, SourceRGRunningVacuumIndex, p a.2 a.1 (fun _ => A) = ∑' a, f a :=
      e.tsum_eq f
    _ = ∑' a : SourceRGRunningVacuumIndex × ℕ, f (a.2, a.1) :=
      ((Equiv.prodComm SourceRGRunningVacuumIndex ℕ).tsum_eq f).symm
    _ = ∑' u, ∑' n, f (n, u) := hn.of_norm.prod_symm.tsum_prod
    _ = _ := (tsum_congr fun u => (hfibre u).tsum_eq).trans hsum.tsum_eq

end TiltedIsing.Impl.RG

end

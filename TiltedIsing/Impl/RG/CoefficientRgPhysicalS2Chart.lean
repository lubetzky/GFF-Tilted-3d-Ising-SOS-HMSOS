-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingOuterCutoff
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.RG.CriticalDataMovingNormalization
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic

/-! # The reference cancellation on the physical matching chart -/

public section

namespace TiltedIsing.Impl.RG

/-- The outer-scale chart constructed before the Brouwer step has all six
identifications. The scale remains the one of the moving first
integration (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgMovingOuterCutoffs_s2PhysicalChart_of_scale
    (F : DressedDispersionSourceExactZeroFamily)
    (hs : F.s₀.val ≤ coefficientRgMovingOuterScaleLimit F.source) :
    ∃ D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData,
      ∀ y, S2PhysicalChart F.toFast y (D y) := by
  obtain ⟨D, hD⟩ := coefficientRgMovingOuterCutoffs_of_scale F hs
  refine ⟨D, fun y => ?_⟩
  obtain ⟨hs', hp, hD, hL, hA, hχ⟩ := hD y
  exact ⟨hs', hp.symm, hD, hL, hA, hχ⟩

/-- The same adapted chart pinned by the matched-member tie is eligible, including its exact cutoff and the Fermi points of the same
moving first integration. -/
theorem CoefficientRgMatchedBulkFlowOutput.TiedToMatchedMemberAt.s2At_of_S2
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {a c r : {x : ℝ // 0 < x}}
    {C : FirstStepFamilyConstants} {K : FirstStepFamilyData (DressedSourceParameter s.val b) C}
    (h : O.TiedToMatchedMemberAt F β hβ ξ hξ w s b a c r C K) (hS2 : S2) :
    S2At D := by
  obtain ⟨hb, W, hs, hbsmall, _, _, y, _, _, _, _, _, _, hscale, hp, hD, hL, hA, hχ, _⟩ := h
  let P := kasteleynMovingFastFamilyOf w W s b hb hs hbsmall
  have hsource : P.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w :=
    kasteleynDressedDispersionSourceWith_toData w W
  exact TiltedIsing.Impl.RG.s2At_of_S2 hS2 w P hsource y D
    ⟨Subtype.ext hscale, hp.symm, hD, hL, hA, hχ⟩

/-- A common inverse norm bound on the physical chart maps gives a common
positive lower bound on the determinant used in reference scaling
(the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgAdaptedChart_det_lower_of_inverseNorm
    (D : AdaptedInfraredCutoffData) {I : ℝ} (hI : 0 < I)
    (hinv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I) :
    (2 * I ^ 2)⁻¹ ≤ |LinearMap.det D.A.toLinearEquiv.toLinearMap| := by
  let B := Module.Basis.finTwoProd ℝ
  let M := LinearMap.toMatrix B B D.A.symm.toContinuousLinearMap.toLinearMap
  have hentry (i j : Fin 2) : |M i j| ≤ I := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply]
    have hv : ‖B j‖ = 1 := by
      fin_cases j <;> simp [B, Module.Basis.finTwoProd, LinearEquiv.finTwoArrow, Prod.norm_def]
    have hcoord (x : ℝ × ℝ) : |B.repr x i| ≤ ‖x‖ := by
      fin_cases i
      · exact norm_fst_le x
      · exact norm_snd_le x
    exact (hcoord _).trans (((D.A.symm.toContinuousLinearMap.le_opNorm (B j)).trans_eq
      (by rw [hv, mul_one])).trans hinv)
  have hbound : |LinearMap.det D.A.symm.toLinearEquiv.toLinearMap| ≤ 2 * I ^ 2 := by
    change |LinearMap.det D.A.symm.toContinuousLinearMap.toLinearMap| ≤ _
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    change |M 0 0 * M 1 1 - M 0 1 * M 1 0| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ I * I + I * I :=
        add_le_add (mul_le_mul (hentry 0 0) (hentry 1 1) (abs_nonneg _) hI.le)
          (mul_le_mul (hentry 0 1) (hentry 1 0) (abs_nonneg _) hI.le)
      _ = _ := by ring
  have hdet := LinearEquiv.det_mul_det_symm D.A.toLinearEquiv
  have habs : |LinearMap.det D.A.toLinearEquiv.toLinearMap| *
      |LinearMap.det D.A.symm.toLinearEquiv.toLinearMap| = 1 := by
    rw [← abs_mul]
    change |LinearMap.det (D.A.toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) *
      LinearMap.det (D.A.toLinearEquiv.symm : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)| = _
    rw [hdet, abs_one]
  apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < 2 * I ^ 2)).mpr
  have hmul := mul_le_mul_of_nonneg_right hbound
    (abs_nonneg (LinearMap.det D.A.toLinearEquiv.toLinearMap))
  rw [mul_comm |LinearMap.det D.A.symm.toLinearEquiv.toLinearMap|, habs] at hmul
  simpa only [mul_comm (2 * I ^ 2)] using hmul

/-- On a nonempty collection of eligible physical charts, weights may
vary while the reference bound is uniform. The common determinant
scaling identity transports one application of S2 at a chart in the
collection. The inverse bound chooses the same reserve for every chart
(the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgPhysicalReferenceBeta_uniform_of_S2_and_scaling
    (hS2 : S2) {X : Type*} [Nonempty X]
    (w : X → LiquidHoneycombWeights) (F : X → DressedDispersionSourceFastFamily)
    (y : ∀ i, DressedSourceParameter (F i).s₀.val (F i).bStar)
    (D : X → AdaptedInfraredCutoffData)
    (hsource : ∀ i, (F i).source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData (w i))
    (hchart : ∀ i, S2PhysicalChart (F i) (y i) (D i))
    {I : ℝ} (hI : 0 < I) (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (B₀ : ℝ → ℕ → ℝ)
    (hscale : ∀ i t j, let Δ := |LinearMap.det (D i).A.toLinearEquiv.toLinearMap|
      normalizedPureReferenceBeta (D i) (fun _ => t) j = Δ * B₀ (t / Δ) j) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ i t, |t| ≤ ε → ∀ j, |normalizedPureReferenceBeta (D i) (fun _ => t) j| ≤
        C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  let Δ i := |LinearMap.det (D i).A.toLinearEquiv.toLinearMap|
  let m := (2 * I ^ 2)⁻¹
  have hm : 0 < m := by dsimp [m]; positivity
  have hΔ i : m ≤ Δ i := coefficientRgAdaptedChart_det_lower_of_inverseNorm (D i) hI (hinv i)
  obtain ⟨i₀⟩ := ‹Nonempty X›
  obtain ⟨ε, C, hε, hC, hbase, _⟩ :=
    criticalMovingReferenceBeta_uniform_of_S2 hS2 (w i₀) (F i₀) (hsource i₀)
      (fun _ => D i₀) ⟨y i₀, hchart i₀⟩ B₀ m hm
      (fun _ _ => hΔ i₀) (fun _ _ => hscale i₀)
  refine ⟨ε * m, C / m, mul_pos hε hm, div_pos hC hm, fun i => ?_⟩
  exact criticalMovingReferenceBeta_uniform_of_determinant_scaling Set.univ Δ m ε C hm hC.le
    (fun i _ => hΔ i) (fun i t j => normalizedPureReferenceBeta (D i) (fun _ => t) j) B₀
    (fun j => (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) (fun _ => by positivity)
    (fun i _ => hscale i) hbase i (Set.mem_univ i)

end TiltedIsing.Impl.RG

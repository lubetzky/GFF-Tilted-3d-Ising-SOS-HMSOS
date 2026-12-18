-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Symmetry
public import TiltedIsing.Impl.RG.CoefficientRgCompactPhysicalFirstReadouts
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells
import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic

/-! # S2 on the same physical charts used by the compact first-step readouts -/

public section

namespace TiltedIsing.Impl.RG

private theorem coefficientRgAdaptedChart_det_upper_of_norm
    (D : AdaptedInfraredCutoffData) {M : ℝ} (hM : 0 ≤ M)
    (hmap : ‖D.A.toContinuousLinearMap‖ ≤ M) :
    |LinearMap.det D.A.toLinearEquiv.toLinearMap| ≤ 2 * M ^ 2 := by
  let B := Module.Basis.finTwoProd ℝ
  let A := LinearMap.toMatrix B B D.A.toContinuousLinearMap.toLinearMap
  have he (i j : Fin 2) : |A i j| ≤ M := by
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    have hv : ‖B j‖ = 1 := by
      fin_cases j <;> simp [B, Module.Basis.finTwoProd, LinearEquiv.finTwoArrow, Prod.norm_def]
    have hc (x : ℝ × ℝ) : |B.repr x i| ≤ ‖x‖ := by
      fin_cases i
      · exact norm_fst_le x
      · exact norm_snd_le x
    exact (hc _).trans (((D.A.toContinuousLinearMap.le_opNorm (B j)).trans_eq
      (by rw [hv, mul_one])).trans hmap)
  change |LinearMap.det D.A.toContinuousLinearMap.toLinearMap| ≤ _
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  change |A 0 0 * A 1 1 - A 0 1 * A 1 0| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ M * M + M * M :=
      add_le_add (mul_le_mul (he 0 0) (he 1 1) (abs_nonneg _) hM)
        (mul_le_mul (he 0 1) (he 1 0) (abs_nonneg _) hM)
    _ = _ := by ring

/-- A common first-step support scale controls the forward and
inverse adapted charts of the same Kasteleyn witnesses
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem physicalS2Chart_norms_of_supportScale
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData)
    (hD : S2PhysicalChart F y D) (N : ℝ)
    (hN : firstStepFamilyMovingSupportConstant F.source ≤ N) :
    ‖D.A.toContinuousLinearMap‖ ≤ 2 * N ∧
      ‖D.A.symm.toContinuousLinearMap‖ ≤ 8 * N := by
  let L := dressedSourceAdaptedCoordinateEquiv F.toSmall y
  have hcoord : D.A = L := by
    apply ContinuousLinearEquiv.ext
    funext q
    rw [hD.2.2.2.2.1 q]
    change physicalDispersionCoordinateMap
        (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily (F.toSmall.sourceParameter y)) q =
      dressedSourceAdaptedCoordinateMap F.toSmall y q
    rw [show F.toSmall.sourceParameter y = y from Subtype.ext rfl]
    simp [physicalDispersionCoordinateMap, dressedSourceAdaptedCoordinateMap,
      physicalDispersionLinearPlusCLM_apply]
  have hm : (dressedSourceChartControl F.source).matrixBound ≤ N :=
    (le_add_of_nonneg_right (dressedSourcePointEstimate F.source).pointBound_pos.le).trans hN
  rw [hcoord]
  constructor
  · exact (F.toSmall.adaptedCoordinateEquiv_norm_le y).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num))
  · refine (dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall y).trans ?_
    rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
    change 2 * (4 * (dressedSourceChartControl F.source).matrixBound) ≤ 8 * N
    linarith

/-- The reference cancellation is uniform on the physical family
in the compact first-integration construction. The chart witnesses,
outer cutoff scale and first-step support constants are shared
with the interaction readouts. The only cancellation hypothesis is
S2 (eq. (5.17) [`eq:reference-constant-history`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgPhysicalReferenceBeta_uniform_of_S2_and_firstStepCharts
    (hS2 : S2) (W : CoefficientRgCompactLiquidWeightSet)
    (hW : W.weights.Nonempty)
    (s : {x : ℝ // 0 < x}) (b : ℝ) (hb : 0 < b) (C : FirstStepFamilyConstants)
    (D : W.weights → DressedSourceParameter s.val b → AdaptedInfraredCutoffData)
    (hchart : ∀ i : W.weights,
      ∃ (Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData i.val))
        (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt))
        (hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt)),
      let F := kasteleynMovingFastFamilyOf i.val Wt s b hb hs hbs
      C.scale = firstStepFamilyMovingSupportConstant F.source * s.val ∧
        ∀ y, S2PhysicalChart F y (D i y)) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ i y t, |t| ≤ ε → ∀ j,
      |normalizedPureReferenceBeta (D i y) (fun _ => t) j| ≤
        B * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  choose Wt hs hbs hC hD using hchart
  let F (i : W.weights) := kasteleynMovingFastFamilyOf i.val (Wt i) s b hb (hs i) (hbs i)
  let X := W.weights × DressedSourceParameter s.val b
  let D' (i : X) := D i.1 i.2
  obtain ⟨w, hw⟩ := hW
  have hzero : physicalChartParameterNorm 0 ≤ b * s.val := by
    simpa [physicalChartParameterNorm] using mul_nonneg hb.le s.property.le
  let i₀ : X := (⟨w, hw⟩, ⟨0, hzero⟩)
  let N := C.scale / s.val
  let M := 2 * N
  let I := 8 * N
  have hN : 0 < N := div_pos C.scale_pos s.property
  have hM : 0 < M := by dsimp [M]; positivity
  have hI : 0 < I := by dsimp [I]; positivity
  have hsource (i : W.weights) :
      (F i).source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData i.val :=
    kasteleynDressedDispersionSourceWith_toData _ _
  have hs' (i : X) : (D' i).shell.dStar = s := (hD i.1 i.2).1
  have hχ (i : X) : (D' i).shell.chi = honeycombShellCutoff := by
    have h : (sourceFastSetup (F i.1) i.2).chi = honeycombShellCutoff := by
      change (F i.1).source.toDressedDispersionSourceData.chart.chi = _
      rw [hsource]
      rfl
    exact (funext (hD i.1 i.2).2.2.2.2.2).trans h
  have hn (i : X) : ‖(D' i).A.toContinuousLinearMap‖ ≤ M ∧
      ‖(D' i).A.symm.toContinuousLinearMap‖ ≤ I := by
    have he : firstStepFamilyMovingSupportConstant (F i.1).source = N := by
      apply (eq_div_iff s.property.ne').mpr
      exact (hC i.1).symm
    exact physicalS2Chart_norms_of_supportScale (F i.1) i.2 (D' i) (hD i.1 i.2) N he.le
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hS⟩ :=
    coefficientRgComplexReferenceShellBounds_uniform_of_chart D' honeycombShellCutoff
      honeycombShellCutoff_gevreyTwo hχ M I s.val hM hI s.property
      (fun i => (hn i).1) (fun i => (hn i).2) (fun i => by rw [hs' i])
  obtain ⟨ε, B, hε, hB, h⟩ := coefficientRgPhysicalReferenceBeta_uniform_of_S2_and_shellBounds
    hS2 D' i₀ i₀.1.val (F i₀.1) i₀.2 (hsource i₀.1) (hD i₀.1 i₀.2)
    (fun i => (hs' i).trans (hs' i₀).symm) (fun i => (hχ i).trans (hχ i₀).symm)
    (m := (2 * I ^ 2)⁻¹) (M := 2 * M ^ 2) (by positivity)
    hκ hc₁ hcΓ
    (fun i => coefficientRgAdaptedChart_det_lower_of_inverseNorm (D' i) hI (hn i).2)
    (fun i => coefficientRgAdaptedChart_det_upper_of_norm (D' i) hM.le (hn i).1) hS
  exact ⟨ε, B, hε, hB, fun i y => h (i, y)⟩

end TiltedIsing.Impl.RG

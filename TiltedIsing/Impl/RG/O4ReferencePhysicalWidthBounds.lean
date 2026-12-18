-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLocalInputs
public import TiltedIsing.Impl.RG.ReferencePlanarLocalUVCompactWidths
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedFixedSpatial
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic

/-! # The physical Gaussian widths at fixed matching parameters

§5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]; §5.7.1 [`sec:sharp-source-flow`]. The numerical first-step
scale cap bounds the moving chart controls at fixed outer scale, even
when the witnesses in the matched-member tie vary with the member.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference

/-- Width of the physical Gaussian in the unit matching-scale coordinates. -/
@[expose] noncomputable def o4PhysicalGaussianWidth (D : AdaptedInfraredCutoffData) : ℝ :=
  infraredScale D.shell 0 / Real.sqrt (o4Det D)

private theorem o4Det_upper_of_norm
    (D : AdaptedInfraredCutoffData) {M : ℝ} (hM : 0 ≤ M)
    (hmap : ‖D.A.toContinuousLinearMap‖ ≤ M) :
    o4Det D ≤ 2 * M ^ 2 := by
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

private theorem o4PhysicalChart_norms_of_supportScale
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

/-- The Gaussian widths of all members at fixed producer parameters lie
in one compact positive interval. The endpoints precede the temperature,
slope, weights, chart, and witnesses of the matched-flow member. -/
theorem o4PhysicalGaussianWidth_mem_Icc [LinearOrder FieldOccurrence]
    (MP : CoefficientRgMatchedFlowParameters) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hβ : β ∈ F.betaRange)
        (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
        (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        O.IsMatchedFlowMember MP F β hβ ξ hξ w →
          o4PhysicalGaussianWidth D ∈ Set.Icc lo hi := by
  let B := (1 / 2 : ℝ) / MP.s₀.val
  let M := 2 * B
  let I := 8 * B
  let d := (2 * I ^ 2)⁻¹
  let Dmax := 2 * M ^ 2
  have hB : 0 < B := by dsimp [B]; positivity [MP.s₀.property]
  have hI : 0 < I := by dsimp [I]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hDmax : 0 < Dmax := by dsimp [Dmax]; positivity
  let l := MP.s₀.val / Real.sqrt Dmax
  let u := MP.s₀.val / Real.sqrt d
  have hl : 0 < l := div_pos MP.s₀.property (Real.sqrt_pos.mpr hDmax)
  refine ⟨l, max l u, hl, le_max_left _ _, ?_⟩
  intro F β hβ ξ hξ w D O h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, C, K, htie⟩ := h
  obtain ⟨hb, W, hs, hbs, _, _, y, _, hC, _, _, _, _, hscale, hp, hD, hlin, hA, hchi, _⟩ := htie
  let G := kasteleynMovingFastFamilyOf w W MP.s₀ MP.bStar hb hs hbs
  have hG : S2PhysicalChart G y D :=
    ⟨Subtype.ext hscale, hp.symm, hD, hlin, hA, hchi⟩
  have hSupport : firstStepFamilyMovingSupportConstant G.source ≤ B := by
    apply (le_div_iff₀ MP.s₀.property).mpr
    calc
      firstStepFamilyMovingSupportConstant G.source * MP.s₀.val = C.scale := hC.symm
      _ ≤ 1 / 2 := C.scale_le_half
  obtain ⟨hforward, hinverse⟩ := o4PhysicalChart_norms_of_supportScale G y D hG B hSupport
  have hmin : d ≤ o4Det D := coefficientRgAdaptedChart_det_lower_of_inverseNorm D hI hinverse
  have hmax : o4Det D ≤ Dmax := o4Det_upper_of_norm D hM.le hforward
  have hscale' : infraredScale D.shell 0 = MP.s₀.val := by
    simpa [infraredScale] using hscale
  have hpos : 0 < o4Det D := hd.trans_le hmin
  unfold o4PhysicalGaussianWidth
  rw [hscale']
  refine ⟨div_le_div_of_nonneg_left MP.s₀.property.le (Real.sqrt_pos.mpr hpos)
      (Real.sqrt_le_sqrt hmax), ?_⟩
  exact (div_le_div_of_nonneg_left MP.s₀.property.le (Real.sqrt_pos.mpr hd)
    (Real.sqrt_le_sqrt hmin)).trans (le_max_right l u)

/-- The radius and readout constant precede every physical member of the
matching family, including its chart and all of the witnesses in the tie. -/
theorem o4PhysicalMatchingLocalUVBounds [LinearOrder FieldOccurrence]
    (MP : CoefficientRgMatchedFlowParameters) {f : ℕ} (hf : 2 ≤ f ∧ Even f)
    (α : Fin f → Bool × Bool) (test : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ)
    (htest : Measurable test) (hsize : ∀ x, ‖test x‖ ≤ 1 + Metric.diam (Set.range x)) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
      ∀ (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hβ : β ∈ F.betaRange)
        (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
        (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        O.IsMatchedFlowMember MP F β hβ ξ hξ w →
        ∃ hw : 0 < o4PhysicalGaussianWidth D,
          ReferencePlanarMatchingLocalUVBoundsAtWidth (o4PhysicalGaussianWidth D) hw hf α test γ C := by
  obtain ⟨lo, hi, hlo, hhi, hwidth⟩ := o4PhysicalGaussianWidth_mem_Icc MP
  obtain ⟨γ, C, hγ, hC, hUV⟩ :=
    referencePlanar_p115_matchingLocalUVLimit_Icc lo hi hlo hhi hf α test htest hsize
  refine ⟨γ, C, hγ, hC, ?_⟩
  intro F β hβ ξ hξ w D O hO
  obtain ⟨hl, hu⟩ := hwidth F β hβ ξ hξ w D O hO
  exact ⟨hlo.trans_le hl, hUV _ (hlo.trans_le hl) hl hu⟩

end TiltedIsing.Impl.RG

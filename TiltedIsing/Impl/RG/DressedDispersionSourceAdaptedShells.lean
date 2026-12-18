-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialDCT
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffEstimates

import Mathlib.Tactic

/-!
# Adapted infrared shells for the moving dressed family

The shell cutoff at parameter `y` is radial in the linearized coordinates
`A_y q = (Re L_{y,+}(q), Im L_{y,+}(q))`, as required by §5.4.1 [`sec:infrared-scales`]; Lemma 5.26 [`lem:dressed-dispersion-family`].
The common shell scale is decreased after the uniform inverse-chart bound, following.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

theorem momentumNorm_equivRealProd_adapted (z : ℂ) :
    momentumNorm (Complex.equivRealProd z) = ‖z‖ := by
  simp [momentumNorm, Complex.equivRealProd, Complex.norm_def, Complex.normSq, pow_two]

/-- The real coordinate map of the dressed plus differential, before packaging it as an
equivalence. -/
@[expose] noncomputable def dressedSourceAdaptedCoordinateMap
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
    (physicalDispersionLinearPlusCLM
      (dressedDispersionSourceFamilySetup F.toSourceFamily y))

/-- Fixed positive lower constant for the moving linear chart. -/
noncomputable def dressedSourceAdaptedLinearLowerConstant
    (F : DressedDispersionSourceFamilySmall) : ℝ :=
  (4 * (dressedSourceChartControl F.source).matrixBound)⁻¹

theorem dressedSourceAdaptedLinearLowerConstant_pos
    (F : DressedDispersionSourceFamilySmall) :
    0 < dressedSourceAdaptedLinearLowerConstant F := by
  dsimp [dressedSourceAdaptedLinearLowerConstant]
  exact inv_pos.mpr (mul_pos (by norm_num)
    (dressedSourceChartControl F.source).matrixBound_pos)

/-- The inverse chart-entry estimate gives the explicit uniform lower bound
`(4 M)⁻¹` for the adapted coordinates, where `M` is the chart's matrix bound
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.linearChart_uniformLowerBound_explicit
    (F : DressedDispersionSourceFamilySmall) :
    dressedSourceAdaptedLinearLowerConstant F > 0 ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        dressedSourceAdaptedLinearLowerConstant F * momentumNorm q ≤
          momentumNorm (dressedChartMatrixApply
            (dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1) q) := by
  let C := dressedSourceChartControl F.source
  let N := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedChartInverseMatrix
      (dressedDispersionFamilyChartCoefficient F.source.chart F.s₀ y.1)
  let A := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1
  let hsmall := dressedDispersionSourceSmallScale_spec F.source
  let hε := dressedSourceContinuityEpsilon_spec F.source
  have hs₀Chart : F.s₀.1 ≤ C.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hM : 0 < C.matrixBound := C.matrixBound_pos
  have hc : 0 < (4 * C.matrixBound)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · simpa [dressedSourceAdaptedLinearLowerConstant, C] using hc
  · intro y q
    have hentries : ∀ i j, |N y i j| ≤ C.matrixBound := by
      intro i j
      exact C.inverseEntriesBound F.s₀.1 F.s₀.property hs₀Chart
        F.bStar F.bStar_pos hbChart y.1 y.2 i j
    have hNop := dressedChartMatrixApplyCLM_opNorm_le
      (N y) C.matrixBound (le_of_lt hM) hentries
    have hleft : N y * A y = 1 :=
      C.inverseLeftIdentity F.s₀.1 F.s₀.property hs₀Chart
        F.bStar F.bStar_pos hbChart y.1 y.2
    have hcompose : dressedChartMatrixApply (N y)
        (dressedChartMatrixApply (A y) q) = q := by
      calc
        _ = dressedChartMatrixApply (N y * A y) q :=
          dressedChartMatrixApply_mul (N y) (A y) q
        _ = dressedChartMatrixApply 1 q := by rw [hleft]
        _ = q := by
          simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead,
            Matrix.vecTail, Matrix.one_apply]
    have hoperator := (dressedChartMatrixApplyCLM (N y)).le_opNorm
      (dressedChartMatrixApply (A y) q)
    rw [dressedChartMatrixApplyCLM_apply, hcompose] at hoperator
    have hproduct : ‖q‖ ≤ 2 * C.matrixBound *
        ‖dressedChartMatrixApply (A y) q‖ := by
      calc
        ‖q‖ ≤ ‖dressedChartMatrixApplyCLM (N y)‖ *
            ‖dressedChartMatrixApply (A y) q‖ := hoperator
        _ ≤ (2 * C.matrixBound) *
            ‖dressedChartMatrixApply (A y) q‖ :=
          mul_le_mul_of_nonneg_right hNop (norm_nonneg _)
    have hmomentum : momentumNorm q ≤ 4 * C.matrixBound *
        momentumNorm (dressedChartMatrixApply (A y) q) := by
      calc
        momentumNorm q ≤ 2 * ‖q‖ := by
          have hsqrt : Real.sqrt 2 ≤ 2 := by
            nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
          exact (momentumNorm_le_sqrt_two_mul_productNorm q).trans
            (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg q))
        _ ≤ 4 * C.matrixBound *
            ‖dressedChartMatrixApply (A y) q‖ := by nlinarith [hproduct]
        _ ≤ 4 * C.matrixBound *
            momentumNorm (dressedChartMatrixApply (A y) q) := by
          gcongr
          exact momentumProductNorm_le (dressedChartMatrixApply (A y) q)
    dsimp [dressedSourceAdaptedLinearLowerConstant, C]
    calc
      (4 * (dressedSourceChartControl F.source).matrixBound)⁻¹ *
          momentumNorm q ≤
        (4 * C.matrixBound)⁻¹ *
          (4 * C.matrixBound *
            momentumNorm (dressedChartMatrixApply (A y) q)) :=
          mul_le_mul_of_nonneg_left hmomentum (inv_nonneg.mpr (le_of_lt (by positivity)))
      _ = momentumNorm (dressedChartMatrixApply (A y) q) := by
        field_simp

theorem dressedSourceAdaptedLinearLowerBound
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
    dressedSourceAdaptedLinearLowerConstant F * momentumNorm q ≤
      ‖physicalDispersionLinearPlus
        (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ := by
  have h := F.linearChart_uniformLowerBound_explicit
  have hchart := h.2 y q
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
  have hcoeff : physicalDispersionLinearCoefficient P =
      dressedDispersionFamilyChartCoefficient F.source.chart F.s₀ y.1 := by rfl
  have hcoord : dressedChartMatrixApply
      (dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1) q =
      physicalDispersionCoordinateMap P q := by
    simp [physicalDispersionCoordinateMap, physicalDispersionLinearPlus,
      dressedDispersionFamilyCoordinateMatrix, dressedChartCoordinateMatrix,
      dressedChartMatrixApply, hcoeff, Matrix.mulVec, Matrix.vecHead,
      Matrix.vecTail, Complex.mul_re, Complex.mul_im]
  have hnorm : momentumNorm (physicalDispersionCoordinateMap
      P q) =
      ‖physicalDispersionLinearPlus
        P q‖ := by
    change momentumNorm (Complex.equivRealProd
      (physicalDispersionLinearPlus
        (dressedDispersionSourceFamilySetup F.toSourceFamily y) q)) = _
    exact momentumNorm_equivRealProd_adapted _
  rw [hcoord, hnorm] at hchart
  exact hchart

/-- The moving adapted coordinate matrix is invertible on the source parameter ball. -/
theorem dressedSourceAdaptedCoordinateMap_bijective
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    Function.Bijective (dressedSourceAdaptedCoordinateMap F y) := by
  have hplus := F.toSourceFamily.plusLinear_bijective y
  have hplus' : Function.Bijective
      (physicalDispersionLinearPlusCLM
        (dressedDispersionSourceFamilySetup F.toSourceFamily y)) := by
    convert hplus using 1
    funext q
    exact physicalDispersionLinearPlusCLM_apply _ q
  exact Complex.equivRealProdCLM.bijective.comp hplus'

/-- The invertible real chart matrix `A_y` from §5.4.1 [`sec:infrared-scales`]. -/
@[expose] noncomputable def dressedSourceAdaptedCoordinateEquiv
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let A := dressedSourceAdaptedCoordinateMap F y
  let hA := dressedSourceAdaptedCoordinateMap_bijective F y
  exact ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA.1)
    (LinearMap.range_eq_top.mpr hA.2)

/-- The adapted coordinate map has a uniform inverse operator bound supplied by the two-zero
chart bounds (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedSourceAdaptedCoordinateEquiv_inverse_norm_le
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    ‖(dressedSourceAdaptedCoordinateEquiv F y).symm.toContinuousLinearMap‖ ≤
      2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹ := by
  let c := dressedSourceAdaptedLinearLowerConstant F
  have hc : 0 < c := dressedSourceAdaptedLinearLowerConstant_pos F
  have hchartLower := dressedSourceAdaptedLinearLowerBound F y
  let K := c⁻¹
  have hbound : 0 ≤ 2 * K := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hbound
  intro z
  let q := (dressedSourceAdaptedCoordinateEquiv F y).symm z
  have hmap : dressedSourceAdaptedCoordinateMap F y q = z := by
    exact (dressedSourceAdaptedCoordinateEquiv F y).apply_symm_apply z
  have hcoord : dressedSourceAdaptedCoordinateMap F y q =
      Complex.equivRealProd
        (physicalDispersionLinearPlus
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) q) := by
    simp [dressedSourceAdaptedCoordinateMap, physicalDispersionLinearPlusCLM_apply]
  have hlinear := hchartLower q
  have hnormLinear :
      ‖physicalDispersionLinearPlus
        (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ =
        momentumNorm z := by
    calc
      _ = momentumNorm (Complex.equivRealProd
          (physicalDispersionLinearPlus
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) q)) :=
            (momentumNorm_equivRealProd_adapted _).symm
      _ = momentumNorm z := by rw [← hcoord, hmap]
  have hq : momentumNorm q ≤ c⁻¹ * momentumNorm z := by
    rw [hnormLinear] at hlinear
    calc
      momentumNorm q ≤ momentumNorm z / c :=
        (le_div_iff₀ hc).2 (by simpa [mul_comm] using hlinear)
      _ = c⁻¹ * momentumNorm z := by rw [div_eq_mul_inv]; ring
  have hproduct : ‖q‖ ≤ momentumNorm q := momentumProductNorm_le q
  have hz : momentumNorm z ≤ 2 * ‖z‖ := by
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
    calc
      momentumNorm z ≤ Real.sqrt 2 * ‖z‖ := momentumNorm_le_sqrt_two_mul_productNorm z
      _ ≤ 2 * ‖z‖ := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
  calc
    ‖(dressedSourceAdaptedCoordinateEquiv F y).symm.toContinuousLinearMap z‖ = ‖q‖ := rfl
    _ ≤ momentumNorm q := hproduct
    _ ≤ c⁻¹ * momentumNorm z := hq
    _ ≤ c⁻¹ * (2 * ‖z‖) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hc.le)
    _ = (2 * K) * ‖z‖ := by simp [K]; ring

/-- One scale works for every dressed parameter and is small enough after the adapted linear
change of coordinates (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def DressedDispersionSourceFamilySmall.adaptedShellScale
    (F : DressedDispersionSourceFamilySmall) : {x : ℝ // 0 < x} :=
  let s := uniformInfraredShellScale F.sourceShellFamilyData
  let c := dressedSourceAdaptedLinearLowerConstant F
  let K := c⁻¹
  ⟨s.1 / (64 * (K + 1)), by
    have hs := s.property
    have hc : 0 < c := dressedSourceAdaptedLinearLowerConstant_pos F
    have hK : 0 < K := inv_pos.mpr hc
    positivity⟩

theorem dressedSourceAdaptedShellScale_le_source
    (F : DressedDispersionSourceFamilySmall) :
    F.adaptedShellScale.1 ≤
      (uniformInfraredShellScale F.sourceShellFamilyData).1 := by
  let c := dressedSourceAdaptedLinearLowerConstant F
  let K := c⁻¹
  have hc : 0 < c := dressedSourceAdaptedLinearLowerConstant_pos F
  have hs := (uniformInfraredShellScale F.sourceShellFamilyData).property
  dsimp [DressedDispersionSourceFamilySmall.adaptedShellScale]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 64 *
      (K + 1))]
  nlinarith [inv_nonneg.mpr hc.le]

/-- The common scale satisfies the adapted chart margin uniformly in the parameter. -/
theorem DressedDispersionSourceFamilySmall.adaptedShellScale_chart_margin
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    2 * (F.adaptedShellScale.1 *
        ‖(dressedSourceAdaptedCoordinateEquiv F y).symm.toContinuousLinearMap‖) ≤
      (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 := by
  let K := (dressedSourceAdaptedLinearLowerConstant F)⁻¹
  let s := (uniformInfraredShellScale F.sourceShellFamilyData).1
  have hK : 0 < K := inv_pos.mpr (dressedSourceAdaptedLinearLowerConstant_pos F)
  have hs : 0 < s := (uniformInfraredShellScale F.sourceShellFamilyData).property
  have hscale : F.adaptedShellScale.1 = s / (64 * (K + 1)) := by
    simp [DressedDispersionSourceFamilySmall.adaptedShellScale, s, K]
  have hbound := dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F y
  have hratio : K / (K + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < K + 1)]
    nlinarith
  calc
    2 * (F.adaptedShellScale.1 *
        ‖(dressedSourceAdaptedCoordinateEquiv F y).symm.toContinuousLinearMap‖) ≤
        2 * (F.adaptedShellScale.1 * (2 * K)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbound F.adaptedShellScale.property.le)
            (by norm_num)
    _ = (s / 16) * (K / (K + 1)) := by rw [hscale]; field_simp; ring
    _ ≤ s / 16 := by
          exact mul_le_of_le_one_right (by positivity) hratio
    _ ≤ s / 4 := by nlinarith

/-- The physical dispersion at `y` with the source cutoff and the common adapted scale. -/
@[expose] noncomputable def DressedDispersionSourceFamilySmall.adaptedShellBase
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) : InfraredShellData := by
  let old := F.sourceShellData y
  let d := F.adaptedShellScale
  have hds := dressedSourceAdaptedShellScale_le_source F
  have hstar : old.dStar = uniformInfraredShellScale F.sourceShellFamilyData := by
    dsimp [old]
    exact F.sourceShellData_dStar y
  have hdsOld : d.1 ≤ old.dStar.1 := by rw [hstar]; exact hds
  refine
    { toShellDispersionData := old.toShellDispersionData
      dStar := d
      chi := old.chi
      chart_radius := ?_
      dStar_small := ?_
      zero_separation := ?_
      chi_gevreyTwo := old.chi_gevreyTwo
      chi_even := old.chi_even
      chi_radial := old.chi_radial
      chi_antitone := old.chi_antitone
      chi_one := old.chi_one
      chi_zero := old.chi_zero }
  · have hold := old.chart_radius
    change 4 * d.1 < Real.pi
    have hscaled : 4 * d.1 ≤ 4 * old.dStar.1 := by nlinarith
    exact hscaled.trans_lt hold
  · intro flavor
    have hold := old.dStar_small flavor
    change 4 * d.1 < shellLocalRadius old.toShellDispersionData flavor
    have hscaled : 4 * d.1 ≤ 4 * old.dStar.1 := by nlinarith
    exact hscaled.trans_lt hold
  · have hold := old.zero_separation
    change 8 * d.1 < momentumTorusDistance (old.p 0) (old.p 1)
    have hscaled : 8 * d.1 ≤ 8 * old.dStar.1 := by nlinarith
    exact hscaled.trans_lt hold

/-- The dressed shell's inherited dispersion equals the source physical shell symbol. -/
theorem DressedDispersionSourceFamilySmall.adaptedShellBase_dispersion_eq
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    (F.adaptedShellBase y).toShellDispersionData =
      F.sourceShellFamilyData.dispersion y := by
  rfl

theorem DressedDispersionSourceFamilySmall.sourceShellData_linearPlus
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
    linearDispersion (F.sourceShellData y) 0 q =
      physicalDispersionLinearPlus
        (dressedDispersionSourceFamilySetup F.toSourceFamily y) q := by
  change (F.sourceShellFamilyData.dispersion y).differential 0 q = _
  rw [F.sourceShellFamilyData_dispersion y]
  simp [DressedDispersionSourceFamilySmall.physicalShellDispersion,
    physicalDispersionLinearPlusCLM_apply, dressedDispersionSourceFamilySetup,
    dressedSourceSetupAt, DressedDispersionSourceFamilySmall.toSourceFamily]

theorem DressedDispersionSourceFamilySmall.sourceShellData_linearMinus
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
    linearDispersion (F.sourceShellData y) 1 q =
      physicalDispersionLinearMinus
        (dressedDispersionSourceFamilySetup F.toSourceFamily y) q := by
  change (F.sourceShellFamilyData.dispersion y).differential 1 q = _
  rw [F.sourceShellFamilyData_dispersion y]
  simp [DressedDispersionSourceFamilySmall.physicalShellDispersion,
    physicalDispersionLinearMinusCLM_apply, dressedDispersionSourceFamilySetup,
    dressedSourceSetupAt, DressedDispersionSourceFamilySmall.toSourceFamily]

/-- The actual adapted shell record for the dressed dispersion at `y`. Its cutoff is
`χ(A_y q/s_j)`, with the linear map `A_y q=(Re L_{y,+}(q), Im L_{y,+}(q))`. -/
@[expose] noncomputable def DressedDispersionSourceFamilySmall.adaptedShellData
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) : AdaptedInfraredCutoffData := by
  let S := F.adaptedShellBase y
  let A := dressedSourceAdaptedCoordinateEquiv F y
  refine
    { shell := S
      dispersion_reflection := ?_
      opposite_zeros := ?_
      linear_minus_reflection := ?_
      A := A
      adapted_chart_margin := ?_
      adapted_separation_margin := ?_
      linear_plus_coordinates := ?_
      linear_plus_norm := ?_ }
  · intro k
    have h := dressedDispersionSourceFamily_dressedConjugation F.toSourceFamily y
    change (F.sourceShellData y).D (-k) = star ((F.sourceShellData y).D k)
    rw [F.sourceShellData_D_eq y]
    exact h k
  · change (F.sourceShellData y).p 1 = -(F.sourceShellData y).p 0
    rw [F.sourceShellData_p_eq y 1, F.sourceShellData_p_eq y 0]
    simp [physicalDispersionPoint, physicalDispersionPlusPoint,
      dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      Complex.equivRealProd]
  · intro q
    change linearDispersion (F.sourceShellData y) 1 q =
      -star (linearDispersion (F.sourceShellData y) 0 q)
    rw [F.sourceShellData_linearMinus y q, F.sourceShellData_linearPlus y q]
    simp [physicalDispersionLinearMinus, physicalDispersionLinearPlus, star_neg]
  · have hmargin := F.adaptedShellScale_chart_margin y
    have hscale := dressedSourceAdaptedShellScale_le_source F
    have hs := (uniformInfraredShellScale F.sourceShellFamilyData).property
    have hlocal := F.sourceShellFamilyData.localRadius_pos
    have hlocalShell := uniformInfraredShellFamily_radius_lower_bound
      F.sourceShellFamilyData y 0
    have hsourceScale :
        (uniformInfraredShellScale F.sourceShellFamilyData).1 ≤
          min 1 F.sourceShellFamilyData.localRadius / 16 := min_le_left _ _
    have hrad := F.sourceShellFamilyData.localRadius_pos
    have hmin : 0 < min 1 F.sourceShellFamilyData.localRadius :=
      lt_min (by norm_num) hrad
    have hchart :
        (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 <
          min 1 F.sourceShellFamilyData.localRadius / 2 := by
      nlinarith [hsourceScale]
    have hSstar : S.dStar.1 = F.adaptedShellScale.1 := rfl
    have hmarginA :
        2 * (F.adaptedShellScale.1 * ‖A.symm.toContinuousLinearMap‖) ≤
          (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 := by
      simpa [A] using hmargin
    have hD : S.toShellDispersionData = F.sourceShellFamilyData.dispersion y := by
      simpa [S] using F.adaptedShellBase_dispersion_eq y
    calc
      2 * S.dStar.1 * ‖A.symm.toContinuousLinearMap‖ ≤
          (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 := by
            rw [hSstar]
            nlinarith [hmarginA]
      _ < min 1 F.sourceShellFamilyData.localRadius / 2 := hchart
      _ ≤ min (shellLocalRadius S.toShellDispersionData 0)
          (shellLocalRadius S.toShellDispersionData 1) := by
            rw [hD]
            exact le_min
              (uniformInfraredShellFamily_radius_lower_bound
                F.sourceShellFamilyData y 0)
              (uniformInfraredShellFamily_radius_lower_bound
                F.sourceShellFamilyData y 1)
  · have hmargin := F.adaptedShellScale_chart_margin y
    have hscale := dressedSourceAdaptedShellScale_le_source F
    have hs := (uniformInfraredShellScale F.sourceShellFamilyData).property
    have hsep := F.sourceShellFamilyData.zeroSeparation_pos
    have hsourceScale :
        (uniformInfraredShellScale F.sourceShellFamilyData).1 ≤
          F.sourceShellFamilyData.zeroSeparation / 16 := min_le_right _ _
    have hchart : (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 <
        F.sourceShellFamilyData.zeroSeparation / 8 := by
      nlinarith [hsourceScale]
    have hSstar : S.dStar.1 = F.adaptedShellScale.1 := rfl
    have hmarginA :
        2 * (F.adaptedShellScale.1 * ‖A.symm.toContinuousLinearMap‖) ≤
          (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 := by
      simpa [A] using hmargin
    have hD : S.toShellDispersionData = F.sourceShellFamilyData.dispersion y := by
      simpa [S] using F.adaptedShellBase_dispersion_eq y
    have hp0 : S.p 0 = (F.sourceShellFamilyData.dispersion y).p 0 := by
      have h := congrArg (fun d : ShellDispersionData => d.p 0)
        (F.adaptedShellBase_dispersion_eq y)
      simpa [S] using h
    have hp1 : S.p 1 = (F.sourceShellFamilyData.dispersion y).p 1 := by
      have h := congrArg (fun d : ShellDispersionData => d.p 1)
        (F.adaptedShellBase_dispersion_eq y)
      simpa [S] using h
    calc
      2 * S.dStar.1 * ‖A.symm.toContinuousLinearMap‖ ≤
          (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 := by
            rw [hSstar]
            nlinarith [hmarginA]
      _ < F.sourceShellFamilyData.zeroSeparation / 8 := hchart
      _ ≤ momentumTorusDistance (S.p 0) (S.p 1) / 8 := by
        rw [hp0, hp1]
        exact div_le_div_of_nonneg_right
          (F.sourceShellFamilyData.zeroSeparation_le y) (by norm_num)
  · intro q
    change linearDispersion (F.sourceShellData y) 0 q = _
    have hA : A q = Complex.equivRealProd
        (physicalDispersionLinearPlus
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) q) := by
      change dressedSourceAdaptedCoordinateEquiv F y q = _
      rw [dressedSourceAdaptedCoordinateEquiv]
      simp [dressedSourceAdaptedCoordinateMap,
        physicalDispersionLinearPlusCLM_apply]
    rw [hA]
    rw [F.sourceShellData_linearPlus y q]
    simpa [Complex.equivRealProd, mul_comm] using
      (Complex.re_add_im
        (physicalDispersionLinearPlus
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) q)).symm
  · intro q
    change ‖linearDispersion (F.sourceShellData y) 0 q‖ = momentumNorm (A q)
    rw [F.sourceShellData_linearPlus y q]
    have hA : A q = Complex.equivRealProd
        (physicalDispersionLinearPlus
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) q) := by
      change dressedSourceAdaptedCoordinateEquiv F y q = _
      rw [dressedSourceAdaptedCoordinateEquiv]
      simp [dressedSourceAdaptedCoordinateMap,
        physicalDispersionLinearPlusCLM_apply]
    rw [hA]
    exact (momentumNorm_equivRealProd_adapted _).symm

end TiltedIsing.Impl.RG


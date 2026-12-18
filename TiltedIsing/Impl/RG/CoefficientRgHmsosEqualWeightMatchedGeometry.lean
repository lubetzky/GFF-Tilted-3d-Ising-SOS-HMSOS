-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchedChart
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.RG.DressedDispersionChartQuantitative
import Mathlib.Tactic

/-! # Dispersion data of the symmetric HMSOS matched member -/

public section

namespace TiltedIsing.Impl.RG

open Dimers
open scoped BigOperators

/-- Expansion of a real-linear map in the two quasi-momentum directions. -/
theorem coefficientRgMomentumBasis_sum (L : (ℝ × ℝ) →L[ℝ] ℂ) (q : ℝ × ℝ) :
    L (jetMomentumBasis 0) * (q.1 : ℂ) + L (jetMomentumBasis 1) * (q.2 : ℂ) = L q := by
  have hq : q.1 • jetMomentumBasis 0 + q.2 • jetMomentumBasis 1 = q := by
    ext <;> simp [jetMomentumBasis]
  conv_rhs => rw [← hq, map_add, map_smul, map_smul]
  simp only [Complex.real_smul, mul_comm]

/-- Express a plus-shell differential in the source's realified
Euclidean coordinates (§5.7.2 [`sec:height-covariance`]). -/
@[expose] noncomputable def coefficientRgShellMatchedDispersion
    (D : AdaptedInfraredCutoffData) : CoefficientRgMatchedLinearDispersion := by
  let E : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)
  let L := D.shell.differential 0
  let ell : Fin 2 → ℂ := fun i => L (jetMomentumBasis i)
  refine ⟨ell, (E.trans D.A.toLinearEquiv).trans E.symm, ?_⟩
  intro p i
  have hL := (D.linear_plus_coordinates (p 0, p 1)).symm
  change (((D.A (p 0, p 1)).1 : ℂ) + Complex.I * (D.A (p 0, p 1)).2) =
    L (p 0, p 1) at hL
  rw [Fin.sum_univ_two]
  change _ = if i = 0 then (_ * _ + _ * _ : ℂ).re else (_ * _ + _ * _ : ℂ).im
  rw [coefficientRgMomentumBasis_sum L (p 0, p 1)]
  fin_cases i
  · change (D.A (p 0, p 1)).1 = (L (p 0, p 1)).re
    simpa using congrArg Complex.re hL
  · change (D.A (p 0, p 1)).2 = (L (p 0, p 1)).im
    simpa using congrArg Complex.im hL

/-- The shell dispersion retains its original differential in the
coordinates of the matched output. -/
theorem coefficientRgShellMatchedDispersion_linear
    (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    ∑ i : Fin 2, (coefficientRgShellMatchedDispersion D).ell i *
        ((if i = 0 then q.1 else q.2 : ℝ) : ℂ) =
      linearDispersion D.shell 0 q := by
  simp only [Fin.sum_univ_two, coefficientRgShellMatchedDispersion, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false]
  exact coefficientRgMomentumBasis_sum (D.shell.differential 0) q

/-- The free plus differential in the two coordinate directions is
the gradient of the bare symbol at the free plus root (§5.4.3 [`sec:physical-matching`]). -/
theorem coefficientRgFreeGradientAt_plus (w : LiquidHoneycombWeights) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℂ,
      HasFDerivAt (fun k => (kasteleynDressedDispersionSource w).chart.D.μ
        (physicalPlaneToComplex k)) L (liquidRootPlus w) ∧
      ∀ q : ℝ × ℝ, L q =
        (bareGradientCoordinates (kasteleynBareDispersion w)
          (physicalPlaneToComplex (liquidRootPlus w))).1 * (q.1 : ℂ) +
        (bareGradientCoordinates (kasteleynBareDispersion w)
          (physicalPlaneToComplex (liquidRootPlus w))).2 * (q.2 : ℂ) := by
  let P : (ℝ × ℝ) →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I
  have hP (q : ℝ × ℝ) : P q = physicalPlaneToComplex q := by
    simp [P, physicalPlaneToComplex, Complex.real_smul]
  let p := physicalPlaneToComplex (liquidRootPlus w)
  have h := kasteleynBareDispersion_hasFDerivAt w p
  refine ⟨(kasteleynBareDifferential w p).comp P, ?_, ?_⟩
  · have hAt : HasFDerivAt (kasteleynBareDispersion w).μ (kasteleynBareDifferential w p)
        (P (liquidRootPlus w)) := (hP _).symm ▸ h
    have h' := hAt.comp (liquidRootPlus w) (P.hasFDerivAt (x := liquidRootPlus w))
    have hD : (kasteleynDressedDispersionSource w).chart.D = kasteleynBareDispersion w := rfl
    rw [hD]
    simpa only [Function.comp_def, hP] using h'
  · intro q
    change kasteleynBareDifferential w p (P q) = _
    rw [hP, ← h.fderiv, fderiv_apply_eq_bareGradientCoordinates]
    simp [p, physicalPlaneToComplex, mul_comm]

/-- On the fixed physical HMSOS chart, one uniform neighborhood of the
Brouwer ball gives the two matched-dispersion bounds. The constants are
chosen before temperature and the chart point (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem hmsosEqualWeight_matchedGeometry
    {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c)
    (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData)
    (hpoints : ∀ y, movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p)
    (hlinear : ∀ y q, linearDispersion (D y).shell 0 q =
      physicalDispersionLinearPlus (sourceFastSetup A.fastFamily y) q) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ y, physicalChartParameterNorm y.val ≤ b →
      let ell₀ := bareGradientCoordinates (kasteleynBareDispersion honeycombUnitWeights)
        (physicalPlaneToComplex (liquidRootPlus honeycombUnitWeights))
      ‖(D y).shell.p 0 - liquidRootPlus honeycombUnitWeights‖ +
        ‖(coefficientRgShellMatchedDispersion (D y)).ell - ![ell₀.1, ell₀.2]‖ ≤
          C * physicalChartParameterNorm y.val := by
  let F := A.fastFamily
  let B := (kasteleynDressedDispersionSourceData honeycombUnitWeights).chart
  obtain ⟨C, η, hC, hη, hchart⟩ := dressedDispersionFamily_chartEstimate_twoZero B
  let b := min A.b (η / 2)
  have hb : 0 < b := lt_min A.b_pos (by positivity)
  have hη' : b * A.s.val ^ 2 < η := by
    have hs' : A.s.val ^ 2 ≤ 1 := pow_le_one₀ A.s.property.le A.s_le_one
    have h₁ := mul_le_of_le_one_right hb.le hs'
    have h₂ : b ≤ η / 2 := min_le_right _ _
    linarith
  refine ⟨2 * C, b * A.s.val, by positivity, mul_pos hb A.s.property, ?_⟩
  intro y hy
  let P := sourceFastSetup A.fastFamily y
  let ell₀ := bareGradientCoordinates (kasteleynBareDispersion honeycombUnitWeights)
    (physicalPlaneToComplex (liquidRootPlus honeycombUnitWeights))
  obtain ⟨_, hpoint, hell⟩ :=
    hchart A.s.val A.s.property b A.s_le_one hb hη' y.val hy
  have hcenter : (D y).shell.p 0 = Complex.equivRealProd
      (dressedDispersionFamilyChartPoint B A.s y.val) := by
    rw [← hpoints y]
    change Complex.equivRealProd (physicalDispersionPoint (sourceFastSetup F y) 0) = _
    simp [sourceFastSetup, physicalDispersionPoint,
      physicalDispersionPlusPoint, dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      dressedDispersionFamilyChartPoint, DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter, F, HmsosEqualWeightMovingSourceClass.fastFamily,
      kasteleynMovingFastFamilyOf, kasteleynDressedDispersionSourceWith, B]
  have hbare : Complex.equivRealProd (B.p 0) = liquidRootPlus honeycombUnitWeights := by
    ext <;> simp [B, kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
      Complex.equivRealProd]
  have hpoint' : ‖(D y).shell.p 0 - liquidRootPlus honeycombUnitWeights‖ ≤
      C * A.s.val * physicalChartParameterNorm y.val := by
    rw [hcenter, ← hbare]
    change ‖Complex.equivRealProdCLM (dressedDispersionFamilyChartPoint B A.s y.val) -
      Complex.equivRealProdCLM (B.p 0)‖ ≤ _
    rw [← map_sub]
    exact (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans hpoint
  change ‖(physicalDispersionLinearCoefficient P) - ell₀‖ ≤ _ at hell
  have hEll : (coefficientRgShellMatchedDispersion (D y)).ell =
      ![(physicalDispersionLinearCoefficient P).1, (physicalDispersionLinearCoefficient P).2] := by
    funext i
    change linearDispersion (D y).shell 0 (jetMomentumBasis i) = _
    rw [hlinear]
    fin_cases i <;> simp [P, jetMomentumBasis, physicalDispersionLinearPlus, Matrix.cons_val_fin_one]
  intro freeGradient
  change ‖(D y).shell.p 0 - liquidRootPlus honeycombUnitWeights‖ +
    ‖(coefficientRgShellMatchedDispersion (D y)).ell - ![ell₀.1, ell₀.2]‖ ≤ _
  have hell' : ‖(coefficientRgShellMatchedDispersion (D y)).ell - ![ell₀.1, ell₀.2]‖ ≤
      C * physicalChartParameterNorm y.val := by
    rw [hEll]
    have hnonneg : 0 ≤ C * physicalChartParameterNorm y.val :=
      mul_nonneg hC.le (Real.sqrt_nonneg _)
    apply (pi_norm_le_iff_of_nonneg hnonneg).2
    intro i
    fin_cases i
    · exact (norm_fst_le (physicalDispersionLinearCoefficient P - ell₀)).trans hell
    · exact (norm_snd_le (physicalDispersionLinearCoefficient P - ell₀)).trans hell
  calc
    _ ≤ C * A.s.val * physicalChartParameterNorm y.val +
        C * physicalChartParameterNorm y.val := add_le_add hpoint' hell'
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left A.s_le_one hC.le
      have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ physicalChartParameterNorm y.val by
        unfold physicalChartParameterNorm
        positivity)
      linarith

/-- At equal weights each coordinate of the free plus differential has
unit modulus, since it differentiates one unit edge weight times its
Fourier phase (§5.4.3 [`sec:physical-matching`]). -/
theorem hmsosEqualWeight_freeGradient_norm (i : Fin 2) :
    let ell₀ := bareGradientCoordinates (kasteleynBareDispersion honeycombUnitWeights)
      (physicalPlaneToComplex (liquidRootPlus honeycombUnitWeights))
    ‖(![ell₀.1, ell₀.2] : Fin 2 → ℂ) i‖ = 1 := by
  let p := physicalPlaneToComplex (liquidRootPlus honeycombUnitWeights)
  have hd := (kasteleynBareDispersion_hasFDerivAt honeycombUnitWeights p).fderiv
  intro ell₀
  change ‖(![(bareGradientCoordinates (kasteleynBareDispersion honeycombUnitWeights) p).1,
    (bareGradientCoordinates (kasteleynBareDispersion honeycombUnitWeights) p).2] :
      Fin 2 → ℂ) i‖ = 1
  simp only [bareGradientCoordinates, hd]
  fin_cases i <;>
    simp [kasteleynBareDifferential, honeycombUnitWeights,
      Matrix.cons_val_fin_one, Complex.norm_exp_I_mul_ofReal]

/-- One neighborhood of the matching point bounds the kinetic readout
denominator uniformly away from zero on the physical HMSOS chart.
The half chart uses the same linear dispersion. This controls the
division in the scalar extraction (§5.4.3 [`sec:physical-matching`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem hmsosEqualWeight_scalarDenominator_of_chart
    {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c)
    (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData)
    (hpoints : ∀ y, movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p)
    (hlinear : ∀ y q, linearDispersion (D y).shell 0 q =
      physicalDispersionLinearPlus (sourceFastSetup A.fastFamily y) q) :
    ∃ b > 0, ∀ y, physicalChartParameterNorm y.val ≤ b →
      ∀ i : Fin 2,
        1 / 2 ≤ ‖linearDispersion (criticalHalfCutoff (D y)).shell 0 (jetMomentumBasis i)‖ := by
  obtain ⟨C, b, hC, hb, hgeom⟩ := hmsosEqualWeight_matchedGeometry A D hpoints hlinear
  refine ⟨min b (1 / (2 * C)), lt_min hb (by positivity), ?_⟩
  intro y hy i
  let ell₀ := bareGradientCoordinates (kasteleynBareDispersion honeycombUnitWeights)
    (physicalPlaneToComplex (liquidRootPlus honeycombUnitWeights))
  let e : Fin 2 → ℂ := ![ell₀.1, ell₀.2]
  let f := (coefficientRgShellMatchedDispersion (D y)).ell
  have hz : ‖f - e‖ ≤ C * physicalChartParameterNorm y.val :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hgeom y (hy.trans (min_le_left _ _)))
  have hi : ‖f i - e i‖ ≤ 1 / 2 := by
    have hmul := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp (hy.trans (min_le_right _ _))
    exact ((norm_le_pi_norm (f - e) i).trans hz).trans (by linarith)
  have ht := norm_sub_le (f i) (f i - e i)
  rw [sub_sub_cancel] at ht
  have he : ‖e i‖ = 1 := hmsosEqualWeight_freeGradient_norm i
  rw [he] at ht
  change 1 / 2 ≤ ‖f i‖
  linarith

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CorrectGramNode
public import TiltedIsing.Impl.RG.DiracParityFourierJets
public import TiltedIsing.Impl.RG.DiracParitySuccessiveSource
public import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
public import TiltedIsing.Impl.RG.DressedDispersionFamilyChartBounds
public import TiltedIsing.Impl.RG.ExactSlowQuadraticIdentity

/-! Non-vacuity witnesses: a honeycomb `BareDispersion`, a `DressedDispersionFamilyChartData` and a `PhysicalDispersionSetup` built from the symbol 1 + e^{ik₁} + e^{ik₂}, with a chart point. Constructed by (appendix A2d) after the integer-period fix (836576b). -/

@[expose] public section
open TiltedIsing.Impl.RG
open scoped ContDiff

noncomputable def hcMu : BareDispersion where
  μ := fun z => honeycombShellSymbol (z.re, z.im)
  smooth := by
    have h := honeycombShellSymbol_gevreyTwo.1
    have e : ContDiff ℝ ∞ (fun z : ℂ => (z.re, z.im)) := Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
    exact h.comp e

noncomputable def hcPt (w : Fin 2) : ℂ := Complex.equivRealProd.symm (honeycombShellPoint w)

noncomputable def hcEquiv (w : Fin 2) : ℂ ≃L[ℝ] ℂ := by
  let L : ℂ →L[ℝ] ℂ := (honeycombShellDifferentialAt (honeycombShellPoint w)).comp
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)
  have hb : Function.Bijective L := by
    exact (honeycombShellDifferential_bijective w).comp Complex.equivRealProdCLM.bijective
  exact ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)

theorem hcSimple (w : Fin 2) : IsSimpleDispersionZero hcMu (hcPt w) where
  value_eq_zero := by
    have := honeycombShellSymbol_zero w
    simpa [hcMu, hcPt] using this
  differential := by
    refine ⟨hcEquiv w, ?_⟩
    have h1 := honeycombShellSymbol_hasFDerivAt (honeycombShellPoint w)
    have h2 := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt (x := hcPt w)
    have h3 := HasFDerivAt.comp (hcPt w) (by simpa [hcPt] using h1) h2
    convert h3 using 1
    · funext z; rfl
    · ext z <;> simp [hcEquiv, Complex.equivRealProdCLM]

noncomputable def hcFamily : DressedDispersionFamilyChartData where
  D := hcMu
  p := hcPt
  simpleZero := hcSimple
  minus_eq_neg_plus := by
    apply Complex.ext <;> simp [hcPt, honeycombShellPoint]
  separation := by
    refine ⟨2 * Real.pi / 3, by positivity, fun m n => ?_⟩
    have h := honeycombShellPoint_torus_separation
    refine h.trans (csInf_le ⟨0, ?_⟩ ⟨m, n, ?_⟩)
    · rintro r ⟨m, n, rfl⟩; exact momentumNorm_nonneg _
    · simp [hcPt, Complex.equivRealProd]
  chi := honeycombShellCutoff
  chi_radial := honeycombShellCutoff_radial
  chi_one := honeycombShellCutoff_one
  chi_zero := honeycombShellCutoff_zero

#check @dressedDispersionFamily_chartBounds hcFamily

noncomputable def hcSetup : PhysicalDispersionSetup where
  D := hcMu
  p0 := hcPt 0
  hp0 := hcSimple 0
  s0 := ⟨1, one_pos⟩
  y := (0, (0, 0))
  yInChart := by
    show ((1:ℝ):ℂ) * 0 ∈ (physicalParameterLocalInverseData hcMu (hcPt 0) (hcSimple 0)).V
    simpa using (physicalParameterLocalInverseData hcMu (hcPt 0) (hcSimple 0)).zero_mem
  chi := honeycombShellCutoff
  chiGevreyTwo := honeycombShellCutoff_gevreyTwo
  chiEven := honeycombShellCutoff_even
  chiRadial := honeycombShellCutoff_radial
  chi_one := honeycombShellCutoff_one
  chi_zero := honeycombShellCutoff_zero
  mu := honeycombShellSymbol
  mu_eq := fun k => by simp [hcMu, physicalPlaneToComplex]
  mu_periodic := honeycombShellSymbol_periodic

#check @exactSlowQuadraticIdentity_sourceFormula hcSetup

theorem hc_plus : physicalDispersionPlusPoint hcSetup = hcPt 0 := by
  unfold physicalDispersionPlusPoint physicalChartPosition
  have := (physicalParameterLocalInverseData hcMu (hcPt 0) (hcSimple 0)).π_zero
  simpa [hcSetup] using this

theorem hc_pt0 : physicalDispersionPointCoordinates hcSetup 0 = honeycombShellPoint 0 := by
  unfold physicalDispersionPointCoordinates physicalDispersionPoint
  simp [hc_plus, hcPt, Complex.equivRealProd]

theorem hc_pt1 : physicalDispersionPointCoordinates hcSetup 1 = honeycombShellPoint 1 := by
  unfold physicalDispersionPointCoordinates physicalDispersionPoint
  simp [hc_plus, hcPt, Complex.equivRealProd, honeycombShellPoint]

theorem hc_fderiv (w : Fin 2) : fderiv ℝ hcMu.μ (hcPt w) =
    (honeycombShellDifferentialAt (honeycombShellPoint w)).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have h1 := honeycombShellSymbol_hasFDerivAt (honeycombShellPoint w)
  have h2 := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt (x := hcPt w)
  have h3 := HasFDerivAt.comp (hcPt w) (by simpa [hcPt] using h1) h2
  have h4 : HasFDerivAt hcMu.μ ((honeycombShellDifferentialAt (honeycombShellPoint w)).comp
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) (hcPt w) := by
    convert h3 using 1
    funext z; rfl
  exact h4.fderiv

theorem hc_lin (q : ℝ × ℝ) : physicalDispersionLinearPlus hcSetup q =
    honeycombShellDifferentialAt (honeycombShellPoint 0) q := by
  have hp : physicalChartPosition (physicalParameterLocalInverseData hcMu (hcPt 0) (hcSimple 0)).π
      hcSetup.s0 hcSetup.y = hcPt 0 := hc_plus
  unfold physicalDispersionLinearPlus physicalDispersionLinearCoefficient physicalChartLinearCoefficient
  change (bareGradientCoordinates hcMu (physicalChartPosition (physicalParameterLocalInverseData hcMu (hcPt 0) (hcSimple 0)).π hcSetup.s0 hcSetup.y) - hcSetup.y.2).1 * (q.1 : ℂ) + (bareGradientCoordinates hcMu (physicalChartPosition (physicalParameterLocalInverseData hcMu (hcPt 0) (hcSimple 0)).π hcSetup.s0 hcSetup.y) - hcSetup.y.2).2 * (q.2 : ℂ) = _
  rw [hp]
  simp only [bareGradientCoordinates, hc_fderiv]
  have e1 : ((Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ) 1) = (1, 0) := by
    show Complex.equivRealProd 1 = _
    simp [Complex.equivRealProd]
  have e2 : ((Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ) Complex.I) = (0, 1) := by
    show Complex.equivRealProd Complex.I = _
    simp [Complex.equivRealProd]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearEquiv.coe_coe, e1, e2]
  simp [hcSetup, honeycombShellDifferentialAt]
  ring

theorem hc_oppo : physicalDispersionOppositeIndex 0 = 1 := by decide

theorem hc_floor1 : ⌊(2 * Real.pi / 3 - -(2 * Real.pi / 3) + Real.pi) / (2 * Real.pi)⌋ = (1 : ℤ) := by
  rw [Int.floor_eq_iff]
  have hp := Real.pi_pos
  constructor
  · rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith

theorem hc_floor2 : ⌊(-(2 * Real.pi / 3) - 2 * Real.pi / 3 + Real.pi) / (2 * Real.pi)⌋ = (-1 : ℤ) := by
  rw [Int.floor_eq_iff]
  have hp := Real.pi_pos
  constructor
  · rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith

theorem hc_chart0 : (0 : ℝ × ℝ) ∈ physicalDispersionLocalChart hcSetup 0 := by
  have hp := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [hc_pt0]
    unfold physicalTorusChartDifference
    have : ⌊((honeycombShellPoint 0 + 0).1 - (honeycombShellPoint 0).1 + Real.pi) / (2 * Real.pi)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]; constructor
      · simp; positivity
      · simp; rw [div_lt_one (by positivity)]; linarith
    have h2 : ⌊((honeycombShellPoint 0 + 0).2 - (honeycombShellPoint 0).2 + Real.pi) / (2 * Real.pi)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]; constructor
      · simp; positivity
      · simp; rw [div_lt_one (by positivity)]; linarith
    rw [this, h2]; ext <;> simp
  · rw [hc_oppo, hc_pt0, hc_pt1]
    unfold physicalDispersionAdaptedCutoff physicalDispersionCoordinateMap
    rw [hc_lin]
    have hdiff : physicalTorusChartDifference (honeycombShellPoint 0 + 0) (honeycombShellPoint 1) =
        (-(2 * Real.pi / 3), 2 * Real.pi / 3) := by
      have h0 : honeycombShellPoint 0 = (2 * Real.pi / 3, -(2 * Real.pi / 3)) := by simp [honeycombShellPoint]
      have h1 : honeycombShellPoint 1 = (-(2 * Real.pi / 3), 2 * Real.pi / 3) := by
        simp [honeycombShellPoint]
      rw [h0, h1]
      unfold physicalTorusChartDifference
      simp only [add_zero]
      rw [hc_floor1, hc_floor2]
      ext <;> simp <;> ring
    rw [hdiff]
    obtain ⟨hre, him⟩ := honeycombShellDifferential_components 0 (-(2 * Real.pi / 3), 2 * Real.pi / 3)
    show honeycombShellCutoff (_, _) = 0
    simp only [hcSetup]
    apply honeycombShellCutoff_zero
    have hs3 : (1.7 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hpi : (3.14 : ℝ) ≤ Real.pi := Real.pi_gt_d2.le
    have hx : 2 ≤ |((honeycombShellDifferentialAt (honeycombShellPoint 0)) (-(2 * Real.pi / 3), 2 * Real.pi / 3)).re / 1| := by
      rw [hre]
      simp only [if_true, div_one]
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    refine hx.trans ?_
    unfold momentumNorm
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by nlinarith [sq_abs (((honeycombShellDifferentialAt (honeycombShellPoint 0)) (-(2 * Real.pi / 3), 2 * Real.pi / 3)).re / 1), sq_nonneg (((honeycombShellDifferentialAt (honeycombShellPoint 0)) (-(2 * Real.pi / 3), 2 * Real.pi / 3)).im / 1)])

theorem hc_cut0 : 0 < physicalDispersionAdaptedCutoff hcSetup 0 := by
  unfold physicalDispersionAdaptedCutoff physicalDispersionCoordinateMap
  rw [hc_lin]
  simp only [map_zero, Complex.zero_re, Complex.zero_im, zero_div]
  have : honeycombShellCutoff (0, 0) = 1 := honeycombShellCutoff_one _ (by simp [momentumNorm])
  show 0 < honeycombShellCutoff (0, 0)
  rw [this]; norm_num

example : ∃ (q : ℝ × ℝ), q ∈ physicalDispersionLocalChart hcSetup 0 ∧ 0 < physicalDispersionAdaptedCutoff hcSetup q :=
  ⟨0, hc_chart0, hc_cut0⟩

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchedGeometry
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import TiltedIsing.Impl.RG.DressedDispersionSourceFastCovariance
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import Mathlib.Tactic

/-! # Geometry along the selected fixed-zero tuning chart -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG

/-- Joint continuity of the centers, kinetic row, adapted coordinates,
profile and scale on the selected fixed-zero chart. The plus center is the
one pinned by the canonical inverse in the fixed-zero construction
(the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.geometry_continuous_of_prescribedPlus
    {Q : Set OpenDensitySimplex}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S) :
    let X := Q × DressedSourceParameter S.s.val S.b.val
    let P (t : X) := sourceFastSetup (S.exactZero (A.weight t)).toFast (A.parameter t)
    (∀ t : X, physicalDispersionPlusPoint (P t) =
      physicalPlaneToComplex (coefficientRgOrientedFermiMomentum t.1.val)) →
    (∀ w, Continuous fun t : X => (A.cutoff t).shell.p w) ∧
    (Continuous fun z : X × (ℝ × ℝ) => linearDispersion (A.cutoff z.1).shell 0 z.2) ∧
    (Continuous fun z : X × (ℝ × ℝ) => (A.cutoff z.1).A z.2) ∧
    (Continuous fun z : X × (ℝ × ℝ) => (A.cutoff z.1).shell.chi z.2) ∧
    (Continuous fun t : X => (A.cutoff t).shell.dStar.val) := by
  intro X P hPlus
  let w (t : X) := (A.weight t).val.toLiquidHoneycombWeights
  let p (t : X) := coefficientRgOrientedFermiMomentum t.1.val
  let y (t : X) := t.2.val
  have hval : Continuous (fun ρ : OpenDensitySimplex => ρ.val) := continuous_subtype_val
  have hsub : Continuous (fun ρ : Q => (ρ : OpenDensitySimplex)) := continuous_subtype_val
  have hρ (i : Fin 3) : Continuous fun t : X => t.1.val.val i :=
    (continuous_apply i).comp (hval.comp (hsub.comp continuous_fst))
  have hp : Continuous p :=
    (continuous_const.mul (continuous_const.sub (hρ 0))).prodMk
      (continuous_const.mul (continuous_const.sub (hρ 1)))
  have hpc : Continuous (fun t : X => physicalPlaneToComplex (p t)) := by
    unfold physicalPlaneToComplex
    exact (Complex.continuous_ofReal.comp hp.fst).add
      ((Complex.continuous_ofReal.comp hp.snd).mul_const Complex.I)
  have hy : Continuous y := continuous_subtype_val.comp continuous_snd
  have hcoord (i : Fin 3) : Continuous fun t : X => coefficientRgLiquidWeightCoordinates (w t) i :=
    (continuous_apply i).comp A.weight_continuous
  have hb : Continuous (fun t : X => (w t).b) := by
    simpa [coefficientRgLiquidWeightCoordinates] using hcoord 1
  have hc : Continuous (fun t : X => (w t).c) := by
    simpa [coefficientRgLiquidWeightCoordinates] using hcoord 2
  have hD (t : X) : (P t).D = kasteleynBareDispersion (w t) := by
    change (S.exactZero (A.weight t)).source.chart.D = _
    rw [S.chart_eq (A.weight t)]
    rfl
  have hJ (t : X) : (P t).y = y t := A.parameter_eq t
  have hLinear (t : X) : physicalDispersionLinearCoefficient (P t) =
      bareGradientCoordinates (kasteleynBareDispersion (w t)) (physicalPlaneToComplex (p t)) -
        (y t).2 := by
    change bareGradientCoordinates (P t).D (physicalDispersionPlusPoint (P t)) - (P t).y.2 = _
    rw [hD t, hPlus t, hJ t]
  have hℓ : Continuous (fun t : X => physicalDispersionLinearCoefficient (P t)) := by
    simp only [kasteleynBareGradientCoordinates] at hLinear
    simp only [funext hLinear]
    fun_prop
  have hL : Continuous (fun z : X × (ℝ × ℝ) => physicalDispersionLinearPlus (P z.1) z.2) := by
    let h := hℓ.comp (continuous_fst : Continuous (Prod.fst : X × (ℝ × ℝ) → X))
    exact (h.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst)).add
      (h.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hCenter (t : X) : (A.cutoff t).shell.p 0 = p t := by
    rw [congrFun (A.physical_chart t).2.1 0]
    change physicalDispersionPointCoordinates (P t) 0 = p t
    simp [physicalDispersionPointCoordinates, physicalDispersionPoint, hPlus t, physicalPlaneToComplex, p]
  have hProfile (t : X) : (A.cutoff t).shell.chi = honeycombShellCutoff := by
    funext q
    rw [(A.physical_chart t).2.2.2.2.2 q]
    change (S.exactZero (A.weight t)).source.chart.chi q = _
    rw [S.chart_eq (A.weight t)]
    rfl
  have hScale (t : X) : (A.cutoff t).shell.dStar = S.s :=
    (A.physical_chart t).1.trans (S.s_eq (A.weight t))
  refine ⟨?_, hL.congr (fun z => ((A.physical_chart z.1).2.2.2.1 z.2).symm),
    ((Complex.continuous_re.comp hL).prodMk (Complex.continuous_im.comp hL)).congr
      (fun z => ((A.physical_chart z.1).2.2.2.2.1 z.2).symm), ?_, ?_⟩
  · intro ν
    fin_cases ν
    · exact hp.congr (fun t => (hCenter t).symm)
    · exact hp.neg.congr (fun t => ((A.cutoff t).opposite_zeros.trans
        (congrArg Neg.neg (hCenter t))).symm)
  · exact (honeycombShellCutoff_contDiff.continuous.comp continuous_snd).congr
      (fun z => congrFun (hProfile z.1).symm z.2)
  · exact continuous_const.congr (fun t => congrArg Subtype.val (hScale t).symm)

/-- At the selected chart point the Fermi center and kinetic row differ
from the bare center and bare differential of that chart's own weight
by order `‖y‖`. The constant only uses the common support bound and is
independent of density and quadratic parameter (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem HmsosI103SampledPhysicalChartAt.matchedGeometry_le_of_support
    {I : Type}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledPhysicalChartAt I S)
    (t : I × DressedSourceParameter S.s.val S.b.val) :
    let D := A.cutoff t
    let w := (A.weight t).val.toLiquidHoneycombWeights
    let ℓ₀ := bareGradientCoordinates (kasteleynBareDispersion w)
      (physicalPlaneToComplex (liquidRootPlus w))
    ‖D.shell.p 0 - liquidRootPlus w‖ + ‖(coefficientRgShellMatchedDispersion D).ell - ![ℓ₀.1, ℓ₀.2]‖ ≤
      (3 * (S.constants.scale / S.s.val) + 1) * physicalChartParameterNorm t.2.val := by
  intro D w ℓ₀
  let v := A.weight t
  let F := (S.exactZero v).toFast
  let y := A.parameter t
  let P := sourceFastSetup F y
  let p := physicalDispersionPlusPoint P
  let p₀ := physicalPlaneToComplex (liquidRootPlus w)
  let J := dressedSourcePointEstimate F.source
  let B := S.constants.scale / S.s.val
  let m := physicalChartParameterNorm t.2.val
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hB : 0 ≤ B := div_nonneg S.constants.scale_pos.le S.s.property.le
  have hJ : J.pointBound ≤ B := by
    apply (le_div_iff₀ S.s.property).mpr
    have h := S.support_le v
    rw [S.s_eq v] at h
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (dressedSourceChartControl F.source).matrixBound_pos.le) S.s.property.le).trans h
  have hs : F.s₀.val ≤ 1 := (congrArg Subtype.val (S.s_eq v)).le.trans S.s_le_one
  have hb : F.bStar * F.s₀.val ^ 2 < J.scaleBound := by
    have hb₀ : F.bStar ≤ J.scaleBound / 2 := F.bStar_small.trans
      ((dressedSourceFastScale_spec F.source).2.1.trans
        (dressedDispersionSourceSmallScale_spec F.source).2.2.2.1)
    exact (mul_le_of_le_one_right F.bStar_pos.le (pow_le_one₀ F.s₀.property.le hs)).trans_lt
      (hb₀.trans_lt (half_lt_self J.scaleBound_pos))
  have hBare : F.source.chart.p 0 = p₀ := by
    change (S.exactZero v).source.chart.p 0 = _
    rw [S.chart_eq v]
    rfl
  have hp : ‖p - p₀‖ ≤ B * m := by
    have h := J.point_spec F.s₀.val F.s₀.property hs F.bStar F.bStar_pos hb y.val y.property
    change ‖p - F.source.chart.p 0‖ ≤ J.pointBound * F.s₀.val * physicalChartParameterNorm y.val at h
    rw [hBare, A.parameter_eq t] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right J.pointBound_pos.le hs).trans hJ) hm)
  have hCenter : D.shell.p 0 = Complex.equivRealProd p := by
    rw [congrFun (A.physical_chart t).2.1 0]
    simp [movingFirstStepFermiPoints, physicalDispersionPoint, p, P, F, y, v]
  have hp' : ‖D.shell.p 0 - liquidRootPlus w‖ ≤ B * m := by
    rw [hCenter, ← show Complex.equivRealProd p₀ = liquidRootPlus w by
      simp [p₀, physicalPlaneToComplex, Complex.equivRealProd]]
    change ‖Complex.equivRealProdCLM p - Complex.equivRealProdCLM p₀‖ ≤ _
    rw [← map_sub]
    exact (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans hp
  have hGrad : ‖bareGradientCoordinates (kasteleynBareDispersion w) p - ℓ₀‖ ≤ 2 * (B * m) := by
    simp only [ℓ₀, bareGradientCoordinates, kasteleynBareDispersion_fderiv]
    let T := kasteleynBareDifferential w p - kasteleynBareDifferential w p₀
    change max ‖T 1‖ ‖T Complex.I‖ ≤ _
    have hT : ‖T‖ ≤ 2 * (B * m) := (kasteleynBareDifferential_sub_norm_le w p p₀).trans
      (mul_le_mul_of_nonneg_left hp (by norm_num))
    exact max_le ((T.le_opNorm 1).trans (by simpa using hT))
      ((T.le_opNorm Complex.I).trans (by simpa using hT))
  have hBareD : P.D = kasteleynBareDispersion w := by
    change (S.exactZero v).source.chart.D = _
    rw [S.chart_eq v]
    rfl
  have hEll : physicalDispersionLinearCoefficient P =
      bareGradientCoordinates (kasteleynBareDispersion w) p - t.2.val.2 := by
    change bareGradientCoordinates P.D p - y.val.2 = _
    rw [hBareD, A.parameter_eq t]
  have hChartEll : ‖physicalDispersionLinearCoefficient P - ℓ₀‖ ≤ 2 * (B * m) + m := by
    rw [hEll, sub_right_comm]
    exact (norm_sub_le _ _).trans (add_le_add hGrad
      ((norm_snd_le t.2.val).trans (physicalChartParameter_norm_le_chartNorm _)))
  have hRows : (coefficientRgShellMatchedDispersion D).ell =
      ![(physicalDispersionLinearCoefficient P).1, (physicalDispersionLinearCoefficient P).2] := by
    funext i
    change linearDispersion D.shell 0 (jetMomentumBasis i) = _
    rw [(A.physical_chart t).2.2.2.1]
    fin_cases i <;> simp [jetMomentumBasis, physicalDispersionLinearPlus, Matrix.cons_val_fin_one, P, F, y, v]
  have hkinetic : ‖(coefficientRgShellMatchedDispersion D).ell - ![ℓ₀.1, ℓ₀.2]‖ ≤ 2 * (B * m) + m := by
    rw [hRows]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact (norm_fst_le (physicalDispersionLinearCoefficient P - ℓ₀)).trans hChartEll
    · exact (norm_snd_le (physicalDispersionLinearCoefficient P - ℓ₀)).trans hChartEll
  exact (add_le_add hp' hkinetic).trans_eq (by change _ = (3 * B + 1) * m; ring)

/-- A single compact margin keeps the bare plus roots on the positive
side of the first coordinate and inside the momentum square. -/
theorem hmsosI103BarePlusMargin_of_compactWeights (Liq : CoefficientRgCompactLiquidWeightSet) :
    ∃ m > 0, ∀ w ∈ Liq.weights,
      m ≤ (liquidRootPlus w).1 ∧ |(liquidRootPlus w).1| ≤ Real.pi - m ∧
        |(liquidRootPlus w).2| ≤ Real.pi - m := by
  let g := fun v => min (kasteleynCoordinateAngle₁ v)
    (min (Real.pi - kasteleynCoordinateAngle₁ v) (Real.pi - kasteleynCoordinateAngle₂ v))
  have hg : ContinuousOn g (coefficientRgLiquidWeightCoordinates '' Liq.weights) :=
    (kasteleynCoordinateAngle₁_continuousOn Liq).inf
      ((continuousOn_const.sub (kasteleynCoordinateAngle₁_continuousOn Liq)).inf
        (continuousOn_const.sub (kasteleynCoordinateAngle₂_continuousOn Liq)))
  have hPos v (hv : v ∈ coefficientRgLiquidWeightCoordinates '' Liq.weights) : 0 < g v := by
    obtain ⟨w, _, rfl⟩ := hv
    have h := liquidRootAngles_mem_Ioo w
    simpa [g, kasteleynCoordinateAngle₁_coordinates, kasteleynCoordinateAngle₂_coordinates] using
      (lt_min h.1.1 (lt_min (sub_pos.mpr h.1.2) (sub_pos.mpr h.2.2)))
  obtain ⟨m, hm, hLower⟩ := exists_pos_lower_bound_of_isCompact Liq.coordinates_compact hg hPos
  refine ⟨m, hm, ?_⟩
  intro w hw
  have h := hLower _ ⟨w, hw, rfl⟩
  simp only [g, kasteleynCoordinateAngle₁_coordinates, kasteleynCoordinateAngle₂_coordinates,
    le_min_iff] at h
  have hw₀ := liquidRootAngles_mem_Ioo w
  simp only [liquidRootPlus, abs_neg, abs_of_pos hw₀.1.1, abs_of_pos hw₀.2.1]
  exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩

/-- When the common chart radius stays inside the compact bare margin,
its plus center is the prescribed positive root. This recovers the
orientation from the physical zero set and the selected chart's own
point bound (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.prescribedPlus_of_bareMargin
    {Q : Set OpenDensitySimplex}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S) {m : ℝ}
    (hMargin : ∀ v : W, let p := liquidRootPlus v.val.toLiquidHoneycombWeights
      m ≤ p.1 ∧ |p.1| ≤ Real.pi - m ∧ |p.2| ≤ Real.pi - m)
    (hSmall : (3 * (S.constants.scale / S.s.val) + 1) * (S.b.val * S.s.val) < m)
    (t : Q × DressedSourceParameter S.s.val S.b.val) :
    let P := sourceFastSetup (S.exactZero (A.weight t)).toFast (A.parameter t)
    physicalDispersionPlusPoint P = physicalPlaneToComplex (coefficientRgOrientedFermiMomentum t.1.val) := by
  intro P
  let D := A.cutoff t
  let p := D.shell.p 0
  let p₀ := liquidRootPlus (A.weight t).val.toLiquidHoneycombWeights
  have hClose : ‖p - p₀‖ < m :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (A.physical.matchedGeometry_le_of_support t)).trans_lt
      ((mul_le_mul_of_nonneg_left t.2.property (by positivity [S.constants.scale_pos, S.s.property])).trans_lt
        hSmall)
  have h₁ : |p.1 - p₀.1| < m := (norm_fst_le (p - p₀)).trans_lt hClose
  have h₂ : |p.2 - p₀.2| < m := (norm_snd_le (p - p₀)).trans_lt hClose
  obtain ⟨hRight, hEdge₁, hEdge₂⟩ := hMargin (A.weight t)
  have hpos : 0 < p.1 := by linarith [(abs_lt.mp h₁).1]
  have habs₁ : |p.1| ≤ Real.pi := by
    have h := abs_add_le (p.1 - p₀.1) p₀.1
    rw [sub_add_cancel] at h
    linarith
  have habs₂ : |p.2| ≤ Real.pi := by
    have h := abs_add_le (p.2 - p₀.2) p₀.2
    rw [sub_add_cancel] at h
    linarith
  have hSquare : p ∈ momentumSquare := by
    simpa only [momentumSquare, Set.mem_prod, Set.mem_Icc, abs_le] using And.intro habs₁ habs₂
  have hz : physicalDressedDispersion P p = 0 := ((A.physical_chart t).2.2.1 p).symm.trans (D.shell.zero 0)
  have he := (A.zeros t p hSquare).mp hz
  have hp : p = coefficientRgOrientedFermiMomentum t.1.val := by
    rcases he with h | h
    · exact h
    · have ht : 0 < (coefficientRgOrientedFermiMomentum t.1.val).1 :=
        mul_pos Real.pi_pos (sub_pos.mpr (openDensitySimplex_lt_one _ _))
      have hc := congrArg Prod.fst h
      change p.1 = -(coefficientRgOrientedFermiMomentum t.1.val).1 at hc
      linarith
  have hP : p = Complex.equivRealProd (physicalDispersionPlusPoint P) := by
    change (A.cutoff t).shell.p 0 = _
    rw [congrFun (A.physical_chart t).2.1 0]
    simp [movingFirstStepFermiPoints, physicalDispersionPoint, P]
  apply Complex.equivRealProd.injective
  rw [← hP, hp]
  simp [physicalPlaneToComplex, Complex.equivRealProd]

/-- The moving bulk multiplier uses a jointly continuous dressed symbol
on the very same cutoff record. The compact support margin makes each
periodized compensating jet continuous across the torus chart boundary
(§5.4.3 [`sec:physical-matching`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.dispersion_continuous_of_bareMargin
    {Q : Set OpenDensitySimplex}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S) {m : ℝ}
    (hMargin : ∀ v : W, let p := liquidRootPlus v.val.toLiquidHoneycombWeights
      m ≤ p.1 ∧ |p.1| ≤ Real.pi - m ∧ |p.2| ≤ Real.pi - m)
    (hSmall : (3 * (S.constants.scale / S.s.val) + 1) * (S.b.val * S.s.val) < m)
    (hScale : S.constants.scale < Real.pi) :
    let X := Q × DressedSourceParameter S.s.val S.b.val
    (∀ w, Continuous fun z : X × (ℝ × ℝ) => localDispersion (A.cutoff z.1).shell w z.2) ∧
    ∀ w, Continuous fun z : X × (ℝ × ℝ) => linearDispersion (A.cutoff z.1).shell w z.2 := by
  intro X
  obtain ⟨hCenters, hLinear, hA, hProfile, _⟩ := A.geometry_continuous_of_prescribedPlus
    (A.prescribedPlus_of_bareMargin hMargin hSmall)
  let w (t : X) := (A.weight t).val.toLiquidHoneycombWeights
  let F (t : X) := (S.exactZero (A.weight t)).toFast
  let P (t : X) := sourceFastSetup (F t) (A.parameter t)
  let Y := X × (ℝ × ℝ)
  have hcoord (i : Fin 3) : Continuous fun t : X => coefficientRgLiquidWeightCoordinates (w t) i :=
    (continuous_apply i).comp A.weight_continuous
  have ha : Continuous fun t : X => (w t).a := by
    simpa [coefficientRgLiquidWeightCoordinates] using hcoord 0
  have hb : Continuous fun t : X => (w t).b := by
    simpa [coefficientRgLiquidWeightCoordinates] using hcoord 1
  have hc : Continuous fun t : X => (w t).c := by
    simpa [coefficientRgLiquidWeightCoordinates] using hcoord 2
  have hBare : Continuous fun z : Y => (P z.1).mu z.2 := by
    have hs : Continuous fun z : Y => kasteleynSymbol (w z.1) z.2 := by
      have ha' : Continuous fun z : Y => ((w z.1).a : ℂ) :=
        Complex.continuous_ofReal.comp (ha.comp continuous_fst)
      have hb' : Continuous fun z : Y => ((w z.1).b : ℂ) :=
        Complex.continuous_ofReal.comp (hb.comp continuous_fst)
      have hc' : Continuous fun z : Y => ((w z.1).c : ℂ) :=
        Complex.continuous_ofReal.comp (hc.comp continuous_fst)
      exact (ha'.add (hb'.mul ((Complex.continuous_ofReal.comp continuous_snd.fst).const_mul
        Complex.I).cexp)).add (hc'.mul ((Complex.continuous_ofReal.comp continuous_snd.snd).const_mul
          Complex.I).cexp)
    apply hs.congr
    intro z
    change kasteleynSymbol (w z.1) z.2 = (F z.1).source.chart.D.μ (physicalPlaneToComplex z.2)
    change _ = (S.exactZero (A.weight z.1)).source.chart.D.μ _
    rw [S.chart_eq (A.weight z.1)]
    exact (kasteleynBareDispersion_plane _ _).symm
  let χ (z : Y) := (physicalDispersionAdaptedCutoff (P z.1) z.2 : ℂ)
  have hχ : Continuous χ := by
    have harg : Continuous fun z : Y =>
        (((A.cutoff z.1).A z.2).1 / S.s.val, ((A.cutoff z.1).A z.2).2 / S.s.val) :=
      (hA.fst.div_const _).prodMk (hA.snd.div_const _)
    refine (Complex.continuous_ofReal.comp (hProfile.comp (continuous_fst.prodMk harg))).congr ?_
    intro z
    dsimp only [Function.comp_apply, χ, physicalDispersionAdaptedCutoff]
    rw [(A.physical_chart z.1).2.2.2.2.1 z.2, (A.physical_chart z.1).2.2.2.2.2,
      show (P z.1).s0 = S.s from S.s_eq _]
  have hZero (t : X) (q : ℝ × ℝ) (hq : S.constants.scale < momentumNorm q) : χ (t, q) = 0 := by
    let G := (F t).toSmall
    let B := dressedSourceChartControl (F t).source
    have hsmall : dressedSourceFastScale (F t).source ≤ B.scaleBound :=
      (dressedSourceFastScale_spec (F t).source).2.1.trans
        ((dressedDispersionSourceSmallScale_spec (F t).source).2.1.trans
          (dressedSourceContinuityEpsilon_spec (F t).source).2.1)
    by_contra hn
    have hcut : dressedDispersionFamilyAdaptedCutoff (F t).source.chart (F t).s₀
        (A.parameter t).val q ≠ 0 := by
      have heq := dressedDispersionSourceFamilySetup_cutoff_eq G.toSourceFamily
        (G.sourceParameter (A.parameter t)) q
      exact heq ▸ (Complex.ofReal_ne_zero.mp hn)
    have hsupport := B.plusSupport (F t).s₀.val (F t).s₀.property ((F t).s₀_small.trans hsmall)
      (F t).bStar (F t).bStar_pos ((F t).bStar_small.trans hsmall)
      (A.parameter t).val (A.parameter t).property q hcut
    have hM : B.matrixBound ≤ firstStepFamilyMovingSupportConstant (F t).source :=
      le_add_of_nonneg_right (dressedSourcePointEstimate (F t).source).pointBound_pos.le
    exact hq.not_ge (hsupport.trans ((mul_le_mul_of_nonneg_right hM (F t).s₀.property.le).trans
      (S.support_le (A.weight t))))
  let J (z : Y) := physicalDispersionJetPlus (P z.1) z.2
  have hJ : Continuous J := by
    have hy : Continuous (fun z : Y => z.1.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have he : J = fun z => (S.s.val : ℂ) * z.1.2.val.1 + z.1.2.val.2.1 * (z.2.1 : ℂ) +
        z.1.2.val.2.2 * (z.2.2 : ℂ) := by
      funext z
      unfold J physicalDispersionJetPlus
      rw [show (P z.1).s0 = S.s from S.s_eq _, show (P z.1).y = z.1.2.val from A.parameter_eq z.1]
    rw [he]
    exact ((hy.fst.const_mul (S.s.val : ℂ)).add
      (hy.snd.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst))).add
      (hy.snd.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hMinus : Continuous fun z : Y => physicalDispersionJetMinus (P z.1) z.2 :=
    Complex.continuous_conj.comp (hJ.comp (continuous_fst.prodMk continuous_snd.neg))
  have hPeriod (ν : Fin 2) (f : Y → ℂ) (hf : Continuous f) :
      Continuous fun z : Y =>
        let q := physicalTorusChartDifference z.2 ((A.cutoff z.1).shell.p ν)
        χ (z.1, q) * f (z.1, q) :=
    continuous_periodizedLocalCorrection_of_support (fun t => (A.cutoff t).shell.p ν)
      (hCenters ν) (fun z => χ z * f z) (hχ.mul hf) S.constants.scale
      S.constants.scale_pos.le hScale (fun t q hq => by rw [hZero t q hq, zero_mul])
  have hD : Continuous fun z : Y => (A.cutoff z.1).shell.D z.2 := by
    refine ((hBare.sub (hPeriod 0 J hJ)).sub (hPeriod 1 _ hMinus)).congr ?_
    intro z
    rw [(A.physical_chart z.1).2.2.1 z.2]
    have hp (ν : Fin 2) : (A.cutoff z.1).shell.p ν = physicalDispersionPointCoordinates (P z.1) ν :=
      congrFun (A.physical_chart z.1).2.1 ν
    simp only [Pi.sub_apply, χ, J, hp, physicalDispersionPointCoordinates]
    rfl
  refine ⟨fun w => hD.comp (continuous_fst.prodMk (((hCenters w).comp continuous_fst).add
    continuous_snd)), ?_⟩
  intro w
  fin_cases w
  · exact hLinear
  · exact (Complex.continuous_conj.comp hLinear).neg.congr
      (fun z => ((A.cutoff z.1).linear_minus_reflection z.2).symm)

end TiltedIsing.Impl.Transfer

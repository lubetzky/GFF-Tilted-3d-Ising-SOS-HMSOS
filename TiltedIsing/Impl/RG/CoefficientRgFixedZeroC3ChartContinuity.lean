-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3FirstStepMember
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroExactChart
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointFast
import all TiltedIsing.Impl.RG.CriticalFlowMovingChart
import Mathlib.Tactic

/-! # Joint chart continuity for tuning -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell
open scoped ComplexConjugate

private theorem fixedZeroJointAdaptedCutoff_of_profile
    {X : Type*} [TopologicalSpace X] (P : X → PhysicalDispersionSetup)
    (s : {u : ℝ // 0 < u}) (hs : ∀ t, (P t).s0 = s)
    (χ : ℝ × ℝ → ℝ) (hProfile : Continuous χ) (hχ : ∀ t, (P t).chi = χ)
    (hL : Continuous fun t => physicalDispersionLinearCoefficient (P t)) :
    Continuous fun z : X × (ℝ × ℝ) => physicalDispersionAdaptedCutoff (P z.1) z.2 := by
  have hLin : Continuous fun z : X × (ℝ × ℝ) => physicalDispersionLinearPlus (P z.1) z.2 := by
    unfold physicalDispersionLinearPlus
    have hℓ := hL.comp (continuous_fst : Continuous (Prod.fst : X × (ℝ × ℝ) → X))
    exact (hℓ.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst)).add
      (hℓ.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hMap : Continuous fun z : X × (ℝ × ℝ) => physicalDispersionCoordinateMap (P z.1) z.2 :=
    (Complex.continuous_re.comp hLin).prodMk (Complex.continuous_im.comp hLin)
  have hscaled : Continuous fun z : X × (ℝ × ℝ) =>
      ((physicalDispersionCoordinateMap (P z.1) z.2).1 / s.val,
        (physicalDispersionCoordinateMap (P z.1) z.2).2 / s.val) :=
    (hMap.fst.div_const _).prodMk (hMap.snd.div_const _)
  exact (hProfile.comp hscaled).congr fun z => by
    simp only [Function.comp_apply, physicalDispersionAdaptedCutoff, hs, hχ]

/-- Joint continuity of the moving outer chart when the trial weight
varies continuously and the Fermi point and physical differential are
read from the prescribed-zero chart (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_c3OuterChart_continuous_on_weightCurve
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : C3FirstStepMember W support s b)
    {X : Type} [TopologicalSpace X]
    (i : X → W.weights) (y : X → DressedSourceParameter s.val b) (p : X → ℂ)
    (hw : Continuous fun x => coefficientRgLiquidWeightCoordinates (i x).val)
    (hy : Continuous fun x => (y x).val) (hpc : Continuous p)
    (hCenter : ∀ x, physicalDispersionPlusPoint (sourceFastSetup (P.fast (i x)) (y x)) = p x)
    (hLinear : ∀ x, physicalDispersionLinearCoefficient (sourceFastSetup (P.fast (i x)) (y x)) =
      bareGradientCoordinates (kasteleynBareDispersion (i x).val) (p x) - (y x).val.2) :
    let O (x : X) := P.O (i x) (y x)
    (∀ ν, Continuous fun x => (O x).shell.p ν) ∧
    (Continuous fun z : X × (ℝ × ℝ) => (O z.1).A z.2) ∧
    (Continuous fun z : X × (ℝ × ℝ) => (O z.1).shell.chi z.2) ∧
    (∀ ν, Continuous fun z : X × (ℝ × ℝ) => linearDispersion (O z.1).shell ν z.2) ∧
    (∀ ν, Continuous fun z : X × (ℝ × ℝ) => localDispersion (O z.1).shell ν z.2) ∧
    Continuous (fun z : X × (ℝ × ℝ) => physicalDispersionCutoff (sourceFastSetup (P.fast (i z.1)) (y z.1)) z.2) := by
  intro O
  let fast (x : X) := sourceFastSetup (P.fast (i x)) (y x)
  have hp0 : Continuous fun x : X => (O x).shell.p 0 := by
    apply (Complex.lipschitz_equivRealProd.continuous.comp hpc).congr
    intro x
    rw [show (O x).shell.p = movingFirstStepFermiPoints (P.fast (i x)) (y x) from (P.chart (i x) (y x)).2.1]
    simp only [movingFirstStepFermiPoints, physicalDispersionPoint, Fin.isValue, ite_true, hCenter, Function.comp_apply]
  have hp (ν : Fin 2) : Continuous fun x : X => (O x).shell.p ν := by
    fin_cases ν
    · exact hp0
    · exact hp0.neg.congr (fun x => ((O x).opposite_zeros).symm)
  have hℓ := fixedZeroJointLinearCoefficient (fun x => (i x).val) fast
    (fun x => (y x).val) p hw hy hpc hLinear
  have hL : Continuous fun z : X × (ℝ × ℝ) => physicalDispersionLinearPlus (fast z.1) z.2 := by
    let h := hℓ.comp (continuous_fst : Continuous (Prod.fst : X × (ℝ × ℝ) → X))
    exact (h.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst)).add
      (h.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hLplus : Continuous fun z : X × (ℝ × ℝ) => linearDispersion (O z.1).shell 0 z.2 :=
    hL.congr fun z => ((P.chart (i z.1) (y z.1)).2.2.2.1 z.2).symm
  have hχ (x : X) : (fast x).chi = unitProfile := by
    change (P.source (i x)).toDressedDispersionSourceData.chart.chi = unitProfile
    rw [P.source_eq]
    rfl
  have hs (x : X) : (fast x).s0 = s := rfl
  have hProfile (x : X) : (O x).shell.chi = unitProfile :=
    (funext (P.chart (i x) (y x)).2.2.2.2.2).trans (hχ x)
  let χ (z : X × (ℝ × ℝ)) := (physicalDispersionAdaptedCutoff (fast z.1) z.2 : ℂ)
  have hχloc := fixedZeroJointAdaptedCutoff_of_profile fast s hs unitProfile
    TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey.1.continuous hχ hℓ
  have hχcontinuous : Continuous χ := Complex.continuous_ofReal.comp hχloc
  have hScale : P.C.scale < Real.pi := P.C.scale_le_half.trans_lt (by linarith [Real.pi_gt_three])
  have hχzero (x : X) (q : ℝ × ℝ) (hq : P.C.scale < momentumNorm q) : χ (x, q) = 0 := by
    let F := P.fast (i x)
    let C := dressedSourceChartControl F.source
    have hsmall : dressedSourceFastScale F.source ≤ C.scaleBound :=
      (dressedSourceFastScale_spec F.source).2.1.trans
        ((dressedDispersionSourceSmallScale_spec F.source).2.1.trans
          (dressedSourceContinuityEpsilon_spec F.source).2.1)
    by_contra hn
    have hcut : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ (y x).val q ≠ 0 :=
      (dressedDispersionSourceFamilySetup_cutoff_eq F.toSmall.toSourceFamily
        (F.toSmall.sourceParameter (y x)) q) ▸ (Complex.ofReal_ne_zero.mp hn)
    have hsupport := C.plusSupport F.s₀.val F.s₀.property (F.s₀_small.trans hsmall)
      F.bStar F.bStar_pos (F.bStar_small.trans hsmall) (y x).val (y x).property q hcut
    have hM : C.matrixBound ≤ firstStepFamilyMovingSupportConstant F.source :=
      le_add_of_nonneg_right (dressedSourcePointEstimate F.source).pointBound_pos.le
    have hSupport : firstStepFamilyMovingSupportConstant F.source * F.s₀.val = P.C.scale := by
      change firstStepFamilyMovingSupportConstant (P.fast (i x)).source * s.val = P.C.scale
      have h : firstStepFamilyMovingSupportConstant (P.fast (i x)).source = support := P.support_eq (i x)
      rw [h, P.scale_eq, P.d_eq]
    exact hq.not_ge (hsupport.trans ((mul_le_mul_of_nonneg_right hM F.s₀.property.le).trans
      hSupport.le))
  let J (z : X × (ℝ × ℝ)) := physicalDispersionJetPlus (fast z.1) z.2
  have hyX : Continuous (fun z : X × (ℝ × ℝ) => (y z.1).val) :=
    hy.comp continuous_fst
  have hJ : Continuous J := by
    change Continuous fun z : X × (ℝ × ℝ) =>
      (s.val : ℂ) * (y z.1).val.1 + (y z.1).val.2.1 * (z.2.1 : ℂ) +
        (y z.1).val.2.2 * (z.2.2 : ℂ)
    exact ((hyX.fst.const_mul (s.val : ℂ)).add
      (hyX.snd.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst))).add
      (hyX.snd.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hMinus : Continuous fun z : X × (ℝ × ℝ) => physicalDispersionJetMinus (fast z.1) z.2 :=
    Complex.continuous_conj.comp (hJ.comp (continuous_fst.prodMk continuous_snd.neg))
  have hPeriod (ν : Fin 2) (f : X × (ℝ × ℝ) → ℂ) (hf : Continuous f) :
      Continuous fun z : X × (ℝ × ℝ) =>
        let q := physicalTorusChartDifference z.2 ((O z.1).shell.p ν)
        χ (z.1, q) * f (z.1, q) :=
    continuous_periodizedLocalCorrection_of_support (fun y => (O y).shell.p ν) (hp ν)
      (fun z => χ z * f z) (hχcontinuous.mul hf) P.C.scale P.C.scale_pos.le hScale
      (fun y q hq => by rw [hχzero y q hq, zero_mul])
  have hBare : Continuous fun z : X × (ℝ × ℝ) => (fast z.1).mu z.2 :=
    (fixedZeroJointBareSymbol (fun x => (i x).val) hw).congr
      (fun z => by
        change kasteleynSymbol (i z.1).val z.2 =
          (P.source (i z.1)).toDressedDispersionSourceData.chart.D.μ (physicalPlaneToComplex z.2)
        rw [P.source_eq]
        exact (kasteleynBareDispersion_plane (i z.1).val z.2).symm)
  have hD : Continuous fun z : X × (ℝ × ℝ) => (O z.1).shell.D z.2 := by
    refine ((hBare.sub (hPeriod 0 J hJ)).sub (hPeriod 1 _ hMinus)).congr ?_
    intro z
    have hD' : (O z.1).shell.D z.2 = physicalDressedDispersion (fast z.1) z.2 :=
      (P.chart (i z.1) (y z.1)).2.2.1 z.2
    have hp' : (O z.1).shell.p = movingFirstStepFermiPoints (P.fast (i z.1)) (y z.1) := (P.chart (i z.1) (y z.1)).2.1
    rw [hD']
    simp only [Pi.sub_apply, χ, J, hp']
    rfl

  refine ⟨hp, ((Complex.continuous_re.comp hL).prodMk (Complex.continuous_im.comp hL)).congr
    (fun z => ((P.chart (i z.1) (y z.1)).2.2.2.2.1 z.2).symm),
    (TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey.1.continuous.comp continuous_snd).congr
      (fun z => congrFun (hProfile z.1).symm z.2), ?_, ?_, ?_⟩
  · intro ν
    fin_cases ν
    · exact hLplus
    · exact (Complex.continuous_conj.comp hLplus).neg.congr
        (fun z => ((O z.1).linear_minus_reflection z.2).symm)
  · exact fun ν => hD.comp (continuous_fst.prodMk (((hp ν).comp continuous_fst).add continuous_snd))
  ·
    have hplus : Continuous fun x => physicalDispersionPlusCenter (fast x) := by
      apply hp0.congr
      intro x
      rw [show (O x).shell.p = movingFirstStepFermiPoints (P.fast (i x)) (y x) from (P.chart (i x) (y x)).2.1]
      rfl
    apply fixedZeroJointPhysicalCutoff fast hplus hχloc P.C.scale_pos.le hScale
    exact fun x q hq => Complex.ofReal_eq_zero.mp (hχzero x q hq)

end TiltedIsing.Impl.RG.Packet3

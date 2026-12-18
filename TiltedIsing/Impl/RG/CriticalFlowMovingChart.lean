-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingPressure
import TiltedIsing.Impl.RG.DressedDispersionSourceFastCovariance
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledSignedSeedContinuity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
import Mathlib.Tactic

/-! # Moving data of the supplied member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Dimers Lozenge Filter

/-- At fixed weight the physical chart depends continuously on its moving
parameter. The perturbed dispersion uses the same periodized, compactly
supported corrections as the first integration (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem physicalPacketFour_outerChart_continuous
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights) :
    let Y := DressedSourceParameter s.val b
    let O := P.O i
    (∀ ν, Continuous fun y : Y => (O y).shell.p ν) ∧
    (Continuous fun z : Y × (ℝ × ℝ) => (O z.1).A z.2) ∧
    (Continuous fun z : Y × (ℝ × ℝ) => (O z.1).shell.chi z.2) ∧
    (∀ ν, Continuous fun z : Y × (ℝ × ℝ) => linearDispersion (O z.1).shell ν z.2) ∧
    ∀ ν, Continuous fun z : Y × (ℝ × ℝ) => localDispersion (O z.1).shell ν z.2 := by
  intro Y O
  let F := P.fast i
  let fast (y : Y) := sourceFastSetup F y
  have hp (ν : Fin 2) : Continuous fun y => (O y).shell.p ν :=
    (movingFirstStepFermiPoints_continuous F ν).congr fun y => congrFun (P.chart i y).2.1.symm ν
  have hParameter : Continuous F.toSmall.sourceParameter :=
    continuous_induced_rng.mpr continuous_subtype_val
  have hℓ : Continuous fun y : Y => physicalDispersionLinearCoefficient (fast y) :=
    (dressedDispersionSourceFamily_linearCoefficient_continuous F.toSmall.toSourceFamily).comp hParameter
  have hL : Continuous fun z : Y × (ℝ × ℝ) => physicalDispersionLinearPlus (fast z.1) z.2 := by
    let h := hℓ.comp (continuous_fst : Continuous (Prod.fst : Y × (ℝ × ℝ) → Y))
    exact (h.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst)).add
      (h.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hLplus : Continuous fun z : Y × (ℝ × ℝ) => linearDispersion (O z.1).shell 0 z.2 :=
    hL.congr fun z => ((P.chart i z.1).2.2.2.1 z.2).symm
  have hProfile (y : Y) : (O y).shell.chi = F.source.chart.chi :=
    funext (P.chart i y).2.2.2.2.2
  refine ⟨hp, ((Complex.continuous_re.comp hL).prodMk (Complex.continuous_im.comp hL)).congr
    (fun z => ((P.chart i z.1).2.2.2.2.1 z.2).symm),
    (F.source.cutoffGevreyTwo.1.continuous.comp continuous_snd).congr
      (fun z => congrFun (hProfile z.1).symm z.2), ?_, ?_⟩
  · intro ν
    fin_cases ν
    · exact hLplus
    · exact (Complex.continuous_conj.comp hLplus).neg.congr
        (fun z => ((O z.1).linear_minus_reflection z.2).symm)
  let χ (z : Y × (ℝ × ℝ)) := (physicalDispersionAdaptedCutoff (fast z.1) z.2 : ℂ)
  have hχ : Continuous χ :=
    Complex.continuous_ofReal.comp F.toSmall.adaptedCutoff_jointContinuous
  have hScale : P.C.scale < Real.pi := P.C.scale_le_half.trans_lt (by linarith [Real.pi_gt_three])
  have hSupport : firstStepFamilyMovingSupportConstant F.source * F.s₀.val = P.C.scale := by
    change firstStepFamilyMovingSupportConstant (P.fast i).source * s.val = P.C.scale
    have h : firstStepFamilyMovingSupportConstant (P.fast i).source = support := P.support_eq i
    rw [h, P.scale_eq, P.d_eq]
  have hχzero (y : Y) (q : ℝ × ℝ) (hq : P.C.scale < momentumNorm q) : χ (y, q) = 0 := by
    let C := dressedSourceChartControl F.source
    have hsmall : dressedSourceFastScale F.source ≤ C.scaleBound :=
      (dressedSourceFastScale_spec F.source).2.1.trans
        ((dressedDispersionSourceSmallScale_spec F.source).2.1.trans
          (dressedSourceContinuityEpsilon_spec F.source).2.1)
    by_contra hn
    have hcut : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.val q ≠ 0 :=
      (dressedDispersionSourceFamilySetup_cutoff_eq F.toSmall.toSourceFamily
        (F.toSmall.sourceParameter y) q) ▸ (Complex.ofReal_ne_zero.mp hn)
    have hsupport := C.plusSupport F.s₀.val F.s₀.property (F.s₀_small.trans hsmall)
      F.bStar F.bStar_pos (F.bStar_small.trans hsmall) y.val y.property q hcut
    have hM : C.matrixBound ≤ firstStepFamilyMovingSupportConstant F.source :=
      le_add_of_nonneg_right (dressedSourcePointEstimate F.source).pointBound_pos.le
    exact hq.not_ge (hsupport.trans ((mul_le_mul_of_nonneg_right hM F.s₀.property.le).trans
      hSupport.le))
  let J (z : Y × (ℝ × ℝ)) := physicalDispersionJetPlus (fast z.1) z.2
  have hy : Continuous (fun z : Y × (ℝ × ℝ) => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hJ : Continuous J := by
    change Continuous fun z : Y × (ℝ × ℝ) =>
      (F.s₀.val : ℂ) * z.1.val.1 + z.1.val.2.1 * (z.2.1 : ℂ) +
        z.1.val.2.2 * (z.2.2 : ℂ)
    exact ((hy.fst.const_mul (F.s₀.val : ℂ)).add
      (hy.snd.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst))).add
      (hy.snd.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hMinus : Continuous fun z : Y × (ℝ × ℝ) => physicalDispersionJetMinus (fast z.1) z.2 :=
    Complex.continuous_conj.comp (hJ.comp (continuous_fst.prodMk continuous_snd.neg))
  have hPeriod (ν : Fin 2) (f : Y × (ℝ × ℝ) → ℂ) (hf : Continuous f) :
      Continuous fun z : Y × (ℝ × ℝ) =>
        let q := physicalTorusChartDifference z.2 ((O z.1).shell.p ν)
        χ (z.1, q) * f (z.1, q) :=
    continuous_periodizedLocalCorrection_of_support (fun y => (O y).shell.p ν) (hp ν)
      (fun z => χ z * f z) (hχ.mul hf) P.C.scale P.C.scale_pos.le hScale
      (fun y q hq => by rw [hχzero y q hq, zero_mul])
  have hBare : Continuous fun z : Y × (ℝ × ℝ) => (fast z.1).mu z.2 := by
    change Continuous fun z : Y × (ℝ × ℝ) => F.source.chart.D.μ (physicalPlaneToComplex z.2)
    exact F.source.chart.D.smooth.continuous.comp (by unfold physicalPlaneToComplex; fun_prop)
  have hD : Continuous fun z : Y × (ℝ × ℝ) => (O z.1).shell.D z.2 := by
    refine ((hBare.sub (hPeriod 0 J hJ)).sub (hPeriod 1 _ hMinus)).congr ?_
    intro z
    have hD' : (O z.1).shell.D z.2 = physicalDressedDispersion (fast z.1) z.2 :=
      (P.chart i z.1).2.2.1 z.2
    have hp' : (O z.1).shell.p = movingFirstStepFermiPoints F z.1 := (P.chart i z.1).2.1
    rw [hD']
    simp only [Pi.sub_apply, χ, J, hp']
    rfl
  exact fun ν => hD.comp (continuous_fst.prodMk (((hp ν).comp continuous_fst).add continuous_snd))

/-- The pressure certificate of the supplied member gives continuity
of its signed first-step coefficients before the native cutoff correction.
The choice of temperature is uniform in weight and parameter
(the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem physicalPacketFour_signedFirstStep_continuous_of_pressure
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {ε : ConditionalRGDegreeParameter}
    (P : VacuumPacketOneMember W support s b) (pressure : VacuumPacketOneOuterPressure P ε)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
        ∀ (split : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (i : W.weights) (sites : ℕ ≃ HexCoord) (I : Finset FieldOccurrence),
          Continuous fun y => movingFirstStepSignedKernel split (P.K i) P.packingSize
            (P.packing i) 1 sites y I := by
  by_cases hw : Nonempty W.weights
  · let c := 16 / ε.val
    have hc : 1 ≤ c := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
    let C := P.C
    let E := firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c)
    let a := min C.rowExponent C.externalExponent
    have hSpatial : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
        (fun i => freeDimerPressure (P.K i).weights)
        c pressure.floor C.scale C.ordinaryMass E a C.externalMass C.rowMass :=
      ⟨⟨by positivity [zero_le_one.trans hc], pressure.positive, C.scale_pos, pressure.margin hw,
        pressure.pressure, fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩,
        zero_le_one.trans hc, lt_min C.rowExponent_pos C.externalExponent_pos,
        fun _ => min_le_left _ _, fun _ => min_le_right _ _, fun _ => le_rfl, fun _ => le_rfl⟩
    let y₀ (i : W.weights) : DressedSourceParameter s.val b := ⟨0, by
      simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
    have hfast (i : W.weights) (x : HexCoord) :
        Continuous fun y => (P.K i).covariance.kernel y x :=
      ((P.fast i).fastFixedSpatialContinuity x).congr fun y => (P.covariance_eq i y x).symm
    have hext (i : W.weights) (y : DressedSourceParameter s.val b) :
        (P.K i).externalMultiplier y = (P.K i).externalMultiplier (y₀ i) := by
      ext k
      rw [P.external_eq i y k, P.external_eq i (y₀ i) k]
    filter_upwards [coefficientRgMovingFirstStep_continuous_uniform_of_spatialInputs
      hexistence hparity P.K F hc hSpatial y₀ hfast hext] with β hβ
    exact fun hb ξ hξ split i sites I => hβ hb ξ hξ split i P.packingSize (P.packing i) sites I
  · exact Filter.Eventually.of_forall fun _ _ _ _ _ i => (hw ⟨i⟩).elim

end TiltedIsing.Impl.RG.Packet3

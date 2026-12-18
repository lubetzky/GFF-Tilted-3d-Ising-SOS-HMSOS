-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFixedWeightReadouts
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
import TiltedIsing.Impl.RG.DressedDispersionSourceFastCovariance
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import Mathlib.Tactic

/-! # Physical chart and signed seed continuity at an ordinary weight -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter

/-- In one weight fibre the physical zeros move with the parameter.
The compact support of the compensating jet makes its periodization
continuous across changes of torus chart (§5.4.3 [`sec:physical-matching`]). -/
theorem HmsosSampledNormalizationFirstStep.fixedWeightChart_continuous_of_physicalChart
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) (w : W)
    (hScale : S.constants.scale < Real.pi)
    (D : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
      AdaptedInfraredCutoffData)
    (hChart : ∀ y, S2PhysicalChart (S.exactZero w).toFast y (D y)) :
    let Y := DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar
    (∀ ν, Continuous fun y : Y => (D y).shell.p ν) ∧
    (Continuous fun z : Y × (ℝ × ℝ) => (D z.1).A z.2) ∧
    (Continuous fun z : Y × (ℝ × ℝ) => (D z.1).shell.chi z.2) ∧
    (∀ ν, Continuous fun z : Y × (ℝ × ℝ) => linearDispersion (D z.1).shell ν z.2) ∧
    ∀ ν, Continuous fun z : Y × (ℝ × ℝ) => localDispersion (D z.1).shell ν z.2 := by
  intro Y
  let F := (S.exactZero w).toFast
  let P (y : Y) := sourceFastSetup F y
  have hp (ν : Fin 2) : Continuous fun y => (D y).shell.p ν :=
    (movingFirstStepFermiPoints_continuous F ν).congr fun y => congrFun (hChart y).2.1.symm ν
  have hParameter : Continuous F.toSmall.sourceParameter :=
    continuous_induced_rng.mpr continuous_subtype_val
  have hℓ : Continuous fun y : Y => physicalDispersionLinearCoefficient (P y) :=
    (dressedDispersionSourceFamily_linearCoefficient_continuous F.toSmall.toSourceFamily).comp hParameter
  have hL : Continuous fun z : Y × (ℝ × ℝ) => physicalDispersionLinearPlus (P z.1) z.2 := by
    let h := hℓ.comp (continuous_fst : Continuous (Prod.fst : Y × (ℝ × ℝ) → Y))
    exact (h.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst)).add
      (h.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hLplus : Continuous fun z : Y × (ℝ × ℝ) => linearDispersion (D z.1).shell 0 z.2 :=
    hL.congr fun z => ((hChart z.1).2.2.2.1 z.2).symm
  have hProfile (y : Y) : (D y).shell.chi = F.source.chart.chi :=
    funext (hChart y).2.2.2.2.2
  refine ⟨hp, ((Complex.continuous_re.comp hL).prodMk (Complex.continuous_im.comp hL)).congr
    (fun z => ((hChart z.1).2.2.2.2.1 z.2).symm),
    (F.source.cutoffGevreyTwo.1.continuous.comp continuous_snd).congr
      (fun z => congrFun (hProfile z.1).symm z.2), ?_, ?_⟩
  · intro ν
    fin_cases ν
    · exact hLplus
    · exact (Complex.continuous_conj.comp hLplus).neg.congr
        (fun z => ((D z.1).linear_minus_reflection z.2).symm)
  let χ (z : Y × (ℝ × ℝ)) := (physicalDispersionAdaptedCutoff (P z.1) z.2 : ℂ)
  have hχ : Continuous χ :=
    Complex.continuous_ofReal.comp F.toSmall.adaptedCutoff_jointContinuous
  have hχzero (y : Y) (q : ℝ × ℝ) (hq : S.constants.scale < momentumNorm q) : χ (y, q) = 0 := by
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
      (S.support_le w)))
  let J (z : Y × (ℝ × ℝ)) := physicalDispersionJetPlus (P z.1) z.2
  have hy : Continuous (fun z : Y × (ℝ × ℝ) => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hJ : Continuous J := by
    change Continuous fun z : Y × (ℝ × ℝ) =>
      (F.s₀.val : ℂ) * z.1.val.1 + z.1.val.2.1 * (z.2.1 : ℂ) +
        z.1.val.2.2 * (z.2.2 : ℂ)
    exact ((hy.fst.const_mul (F.s₀.val : ℂ)).add
      (hy.snd.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst))).add
      (hy.snd.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hMinus : Continuous fun z : Y × (ℝ × ℝ) => physicalDispersionJetMinus (P z.1) z.2 :=
    Complex.continuous_conj.comp (hJ.comp (continuous_fst.prodMk continuous_snd.neg))
  have hPeriod (ν : Fin 2) (f : Y × (ℝ × ℝ) → ℂ) (hf : Continuous f) :
      Continuous fun z : Y × (ℝ × ℝ) =>
        let q := physicalTorusChartDifference z.2 ((D z.1).shell.p ν)
        χ (z.1, q) * f (z.1, q) :=
    continuous_periodizedLocalCorrection_of_support (fun y => (D y).shell.p ν) (hp ν)
      (fun z => χ z * f z) (hχ.mul hf) S.constants.scale S.constants.scale_pos.le hScale
      (fun y q hq => by rw [hχzero y q hq, zero_mul])
  have hBare : Continuous fun z : Y × (ℝ × ℝ) => (P z.1).mu z.2 := by
    change Continuous fun z : Y × (ℝ × ℝ) => F.source.chart.D.μ (physicalPlaneToComplex z.2)
    exact F.source.chart.D.smooth.continuous.comp (by unfold physicalPlaneToComplex; fun_prop)
  have hD : Continuous fun z : Y × (ℝ × ℝ) => (D z.1).shell.D z.2 := by
    refine ((hBare.sub (hPeriod 0 J hJ)).sub (hPeriod 1 _ hMinus)).congr ?_
    intro z
    rw [(hChart z.1).2.2.1 z.2]
    simp only [Pi.sub_apply, χ, J, (hChart z.1).2.1]
    rfl
  exact fun ν => hD.comp (continuous_fst.prodMk (((hp ν).comp continuous_fst).add continuous_snd))

/-- The compact first-step spatial estimates on the selected record give
one temperature threshold for signed coefficient continuity on every
fixed-weight fibre (the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem HmsosSampledNormalizationFirstStep.signedKernel_continuous_of_pressureBound
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {c P₀ : ℝ} (hc : 1 ≤ c) (hP₀ : 0 < P₀)
    (hPressure : ∀ w : W, P₀ ≤ freeDimerPressure w.val.toLiquidHoneycombWeights)
    (hCost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * c) *
      Real.sqrt S.constants.scale ≤ P₀ / 32) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
        ∀ (split : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (w : W) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (P : Finset FieldOccurrence),
          Continuous fun y => movingFirstStepSignedKernel split (S.family w) L packing 1 S.sites y P := by
  let C := S.constants
  let E := firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c)
  let e := min C.rowExponent C.externalExponent
  have hSpatial : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W => C)
      (fun w => freeDimerPressure (S.family w).weights)
      c P₀ C.scale C.ordinaryMass E e C.externalMass C.rowMass :=
    ⟨⟨by positivity [zero_le_one.trans hc], hP₀, C.scale_pos, hCost,
      fun w => (S.weights_eq w).symm ▸ hPressure w, fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩,
      zero_le_one.trans hc, lt_min C.rowExponent_pos C.externalExponent_pos, fun _ => min_le_left _ _,
      fun _ => min_le_right _ _, fun _ => le_rfl, fun _ => le_rfl⟩
  let y₀ (w : W) : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar :=
    ⟨0, by simpa [physicalChartParameterNorm] using
      mul_nonneg (S.exactZero w).bStar_pos.le (S.exactZero w).s₀.property.le⟩
  have hfast (w : W) (x : HexCoord) :
      Continuous fun y => (S.family w).covariance.kernel y x :=
    ((S.exactZero w).toFast.fastFixedSpatialContinuity x).congr fun y => (S.covariance_eq w y x).symm
  have hext (w : W) (y : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar) :
      (S.family w).externalMultiplier y = (S.family w).externalMultiplier (y₀ w) := by
    ext k
    rw [S.exterior_eq w y k, S.exterior_eq w (y₀ w) k]
  filter_upwards [coefficientRgMovingFirstStep_continuous_uniform_of_spatialInputs
    hexistence hparity S.family F hc hSpatial y₀ hfast hext] with β hβ
  exact fun hb ξ hξ split w L packing P => hβ hb ξ hξ split w L packing S.sites P

/-- Each coefficient of the actual signed seed is continuous at fixed
weight after the momentum-dependent Fermi phase is inserted (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem HmsosSampledNormalizationFirstStep.signedSeed_continuous_of_signedCoefficients
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) (w : W)
    (split : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (a c r : {x : ℝ // 0 < x})
    (D : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
      AdaptedInfraredCutoffData)
    (hChart : ∀ y, S2PhysicalChart (S.exactZero w).toFast y (D y))
    (hSep : ∀ y ν ν', ν ≠ ν' → 2 * r.val < momentumTorusDistance ((D y).shell.p ν) ((D y).shell.p ν'))
    (hAnchor : ∀ y, anchoredKernelNorm
      (movingFirstStepSignedKernel split (S.family w) L packing 1 S.sites y) a c ≠ ⊤)
    (hSigned : ∀ P, Continuous fun y => movingFirstStepSignedKernel split (S.family w) L packing 1 S.sites y P)
    (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    Continuous fun y => (movingFirstStepPhysicalInteraction split L packing (S.family w) y S.sites
      a c r (D y).shell.p (hSep y) (hAnchor y)).toJetKernel.value n l z := by
  classical
  let α : Fin n → Fin 4 := fun i => (l i).1
  let v := initialEndpoint_originalTuple α (fun i => -z i)
  have hp (ν : Fin 2) : Continuous fun y => (D y).shell.p ν :=
    (movingFirstStepFermiPoints_continuous (S.exactZero w).toFast ν).congr fun y =>
      congrFun (hChart y).2.1.symm ν
  have hphase : Continuous fun y => infraredFermiPhase (D y).shell.p α z := by
    unfold infraredFermiPhase
    apply Complex.continuous_exp.comp
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro i _
    apply Complex.continuous_ofReal.comp
    have h : Continuous fun y =>
        infraredSignedMomentum (α i) ((D y).shell.p (infraredLabelFlavor (α i))) := by
      unfold infraredSignedMomentum
      split_ifs
      · exact hp _
      · exact (hp _).neg
    exact (h.fst.mul_const _).add (h.snd.mul_const _)
  let k y := movingFirstStepSignedKernel split (S.family w) L packing 1 S.sites y
  have hKernel : Continuous fun y =>
      initialEndpoint_orderedSupport (k y) v * infraredFermiPhase (D y).shell.p α z :=
    ((hSigned _).const_mul _).mul hphase
  by_cases h : 2 ≤ n ∧ ∀ i, (l i).2 = JetMultiIndex.zero
  · refine hKernel.congr fun y => ?_
    change _ = if 2 ≤ n ∧ ∀ i, (l i).2 = JetMultiIndex.zero then _ else 0
    rw [ite_eq_left h]
    rfl
  · simpa only [RenormalizedQuasiparticleInteraction.toJetKernel, h, ite_false] using
      (continuous_const : Continuous fun _ :
        DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar => (0 : ℂ))

end TiltedIsing.Impl.Transfer

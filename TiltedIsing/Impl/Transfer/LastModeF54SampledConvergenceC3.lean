-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledBulkScalar
public import TiltedIsing.Impl.Transfer.DeletedDeterminantUniformComparison
import all TiltedIsing.Impl.Transfer.LastModeF54SampledBulkScalar
import all TiltedIsing.Impl.Transfer.LastModeMovingResidualDensity
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothDensity
public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalFrameC3
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3FirstStepMember
import TiltedIsing.Impl.RG.WitnessMovingDiagPlanarVacuum
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds
import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog
import Mathlib.Tactic

/-! # Integrability and absolute convergence for the stopped scalar -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory RG.Packet3 RG.Weak51 Dimers Grassmann Lozenge Filter
open scoped ENNReal

/-- The log pressure is integrable on its specified momentum square. -/
theorem rgDressedFourierDispersion_log_integrableOn_momentumSquare
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar) :
    IntegrableOn (fun k : ℝ × ℝ => Real.log ‖rgDressedFourierDispersion (F.physicalSetup y)
      (rgFourierProjection k)‖)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let I := Set.Icc (-Real.pi) Real.pi
  have hμ : (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) =
      volume.restrict I := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hq := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  rw [hμ] at hq
  have hprod := hq.prod hq
  have hvol : ((volume : Measure ℝ).restrict I).prod (volume.restrict I) =
      (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hvol, ← Measure.volume_eq_prod] at hprod
  obtain ⟨_, _, hLog⟩ := rgDressedQuarticLog_integral_sub_logNorm_uniform F
  exact hprod.integrable_comp_of_integrable (hLog y 1 one_pos).1

private theorem lastMode_centeredMomentum_measurable :
    Measurable lastModeCenteredMomentum := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h : Measurable fun k : AddCircle (2 * Real.pi) =>
      (AddCircle.equivIco (2 * Real.pi) (-Real.pi) k).val :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) (-Real.pi)).measurable
  exact (h.comp measurable_fst).prodMk (h.comp measurable_snd)

/-- Convergence of the same smooth and residual densities used in the bulk scalar. -/
@[expose] def LastModeSampledQuadraticConverges
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) : Prop :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let smooth (j : ℕ) (ν : Fin 2) (k : FourierTorus) :=
    lastModeGridSmoothLog D (R.z (j + 1)) (j + 1)
      (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
  let residual (j : ℕ) (ν : Fin 2) (k : FourierTorus) :=
    lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k
  (∀ j ν, Integrable (smooth j ν) ∧ Integrable (residual j ν)) ∧
  Summable (fun j => ‖∑ ν, ∫ k, smooth j ν k‖) ∧
  Summable (fun j => ‖∑ ν, ∫ k, residual j ν k‖)

/-- The pointwise bounds on the sampled quadratic logarithm give integrable
shell functions and absolutely summable smooth and residual densities. -/
theorem lastMode_sampledQuadraticDensity_summable_of_pointwiseResidual
    (I sMax b : ℝ) (hI : 0 ≤ I) (hsMax : 0 ≤ sMax) (hb : 0 ≤ b)
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) (η : ℝ)
    (hη : 0 ≤ η) (hηmax : η ≤ 1 / 4)
    (hInv : 2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ I) (hScale : D.shell.dStar.1 ≤ sMax) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j, |R.z (j + 1)| ≤ η) →
    (∀ j ν k, ‖lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k‖ ≤
      b * |R.z (j + 1)| * (R.Z j)⁻¹ * dist k (rgFourierProjection (D.shell.p ν))) →
    let smooth (j : ℕ) (ν : Fin 2) (k : FourierTorus) :=
      lastModeGridSmoothLog D (R.z (j + 1)) (j + 1)
        (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
    let residual (j : ℕ) (ν : Fin 2) (k : FourierTorus) :=
      lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k
    (∀ j ν, Integrable (smooth j ν) ∧ Integrable (residual j ν)) ∧
    Summable (fun j => ‖∑ ν, ∫ k, smooth j ν k‖) ∧
    Summable (fun j => ‖∑ ν, ∫ k, residual j ν k‖) := by
  intro _ R hratio hResidual fs fr
  let s := infraredScale D.shell
  have hs (j : ℕ) : 0 ≤ s j := div_nonneg D.shell.dStar.property.le (by positivity)
  have hZ (j : ℕ) : (3 / 4 : ℝ)^j ≤ R.Z j := by
    induction j with
    | zero => rw [pow_zero, R.Z_zero]
    | succ j ih =>
      rw [pow_succ, (R.step j).2]
      have h := (abs_le.mp ((hratio j).trans hηmax)).1
      exact mul_le_mul ih (by linarith) (by norm_num) ((pow_nonneg (by norm_num) j).trans ih)
  have hZpos (j : ℕ) : 0 < R.Z j := (pow_pos (by norm_num) j).trans_le (hZ j)
  have hsInv (j : ℕ) : (R.Z j)⁻¹ * s (j + 1) ≤ sMax := by
    refine (mul_le_mul (inv_anti₀ (pow_pos (by norm_num) j) (hZ j))
      (jetKernelOneStep_scale_antitone D.shell (Nat.le_succ j)) (hs (j + 1)) (by positivity)).trans ?_
    change ((3 / 4 : ℝ)^j)⁻¹ * (D.shell.dStar.1 / (2 : ℝ)^j) ≤ sMax
    rw [div_eq_mul_inv D.shell.dStar.1, ← inv_pow (3 / 4 : ℝ) j, ← inv_pow (2 : ℝ) j,
      mul_left_comm, ← mul_pow]
    norm_num
    exact (mul_le_of_le_one_right D.shell.dStar.property.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans hScale
  have hsSq (j : ℕ) : (s (j + 1))^2 ≤ sMax^2 * (1 / 4 : ℝ)^j := by
    calc
      _ ≤ (s j)^2 :=
        pow_le_pow_left₀ (hs (j + 1)) (jetKernelOneStep_scale_antitone D.shell (Nat.le_succ j)) 2
      _ ≤ (sMax / (2 : ℝ)^j)^2 := pow_le_pow_left₀ (hs j)
        (div_le_div_of_nonneg_right hScale (by positivity)) 2
      _ = _ := by
        rw [div_pow, div_eq_mul_inv, ← pow_mul, mul_comm j 2, pow_mul, ← inv_pow]
        norm_num
  let smooth j := ∑ ν : Fin 2, ∫ k : FourierTorus,
    lastModeGridSmoothLog D (R.z (j + 1)) (j + 1)
      (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
  let residual j := ∑ ν : Fin 2, ∫ k,
    lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k
  have hSmooth (j : ℕ) : ‖smooth j‖ ≤ (16 * I^2 * sMax^2 * η) * (1 / 4 : ℝ)^j := by
    have hSingle (ν : Fin 2) : ‖∫ k : FourierTorus,
        lastModeGridSmoothLog D (R.z (j + 1)) (j + 1)
          (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))‖ ≤
        8 * η * (I * s (j + 1))^2 := by
      apply (lastMode_smoothGridLog_integral_le D (j + 1) _ ((hratio j).trans
        (hηmax.trans (by norm_num))) _).trans
      have hrad : 0 ≤ (2 * ‖D.A.symm.toContinuousLinearMap‖) * s (j + 1) :=
        mul_nonneg (by positivity) (hs (j + 1))
      have hrad' := pow_le_pow_left₀ hrad (mul_le_mul_of_nonneg_right hInv (hs (j + 1))) 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hratio j) (by norm_num)) hrad'
        (sq_nonneg _) (by positivity)
    calc
      _ ≤ ∑ _ν : Fin 2, 8 * η * (I * s (j + 1))^2 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hSingle ν)
      _ = (16 * I^2 * η) * (s (j + 1))^2 := by rw [Fin.sum_univ_two]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hsSq j) (by positivity)).trans_eq (by ring)
  have hRes (j : ℕ) : ‖residual j‖ ≤ (8 * b * I^3 * sMax^3 * η) * (1 / 4 : ℝ)^j := by
    have hSingle (ν : Fin 2) : ‖∫ k, lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1))
        (j + 1) ν k‖ ≤ 4 * b * I^3 * sMax * η * (s (j + 1))^2 := by
      refine (lastMode_residual_integral_le D _ _ _ ν hb (hZpos j) (hResidual j ν)).trans ?_
      calc
        _ ≤ 4 * b * |R.z (j + 1)| * (R.Z j)⁻¹ * (I * s (j + 1))^3 := by
          have hs₀ := hs (j + 1)
          have hz₀ := hZpos j
          gcongr
        _ = (4 * b * I^3 * (s (j + 1))^2) * (|R.z (j + 1)| * ((R.Z j)⁻¹ * s (j + 1))) := by ring
        _ ≤ (4 * b * I^3 * (s (j + 1))^2) * (η * sMax) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hratio j) (hsInv j)
            (mul_nonneg (inv_nonneg.mpr (hZpos j).le) (hs (j + 1))) hη) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∑ _ν : Fin 2, 4 * b * I^3 * sMax * η * (s (j + 1))^2 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hSingle ν)
      _ = (8 * b * I^3 * sMax * η) * (s (j + 1))^2 := by rw [Fin.sum_univ_two]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hsSq j) (by positivity)).trans_eq (by ring)
  refine ⟨?_, (sampledDensity_tsum_le_of_geometric smooth _ hSmooth).1,
    (sampledDensity_tsum_le_of_geometric residual _ hRes).1⟩
  intro j ν
  let l := j + 1
  let z := R.z l
  let p := rgFourierProjection (D.shell.p ν)
  let q (k : FourierTorus) := lastModeCenteredMomentum (k - p)
  have hq : Measurable q := lastMode_centeredMomentum_measurable.comp (measurable_id.sub_const p)
  have hχ : Measurable (adaptedInfraredCutoff D l) := by
    unfold adaptedInfraredCutoff
    exact (D.shell.chi_gevreyTwo.1.continuous.comp
      (D.A.continuous.comp ((continuous_const :
        Continuous fun _ : ℝ × ℝ => (infraredScale D.shell l)⁻¹).smul continuous_id))).measurable
  have hSmoothMeas : Measurable (lastModeGridSmoothLog D z l) := by
    unfold lastModeGridSmoothLog
    exact Complex.measurable_log.comp (measurable_const.add (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp hχ)))
  have hLinear : Measurable (linearDispersion D.shell ν) :=
    (D.shell.differential ν).continuous.measurable
  have hLocal : Measurable (localDispersion D.shell ν) :=
    (D.shell.D_gevreyTwo.1.continuous.comp (continuous_const.add continuous_id)).measurable
  have hQuadraticMeas : Measurable (lastModeGridQuadraticLog D (R.Z j) z l ν) := by
    unfold lastModeGridQuadraticLog
    apply Measurable.ite (measurableSet_singleton 0) hSmoothMeas
    exact Complex.measurable_log.comp (measurable_const.add
      (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hχ)).mul hLinear).div
        (hLinear.add ((hLocal.sub hLinear).div_const _))))
  constructor
  · apply (integrable_const (2 * |z|)).mono' (hSmoothMeas.comp hq).aestronglyMeasurable
    filter_upwards with k
    let χ := adaptedInfraredCutoff D l (q k)
    have hχBounds := lastMode_adaptedCutoff_bounds D l (q k)
    have hu : ‖(z : ℂ) * (χ : ℂ)‖ ≤ |z| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hχBounds.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hχBounds.2.1
    have hh := witnessLog_one_add_sub_le (u := (z : ℂ) * (χ : ℂ)) (v := 0)
      (hu.trans ((hratio j).trans (hηmax.trans (by norm_num)))) (by norm_num)
    simp only [add_zero, Complex.log_one, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  · have hMeas : Measurable (fr j ν) := (hQuadraticMeas.sub hSmoothMeas).comp hq
    have hDom : Integrable (fun k : FourierTorus =>
        (b * |z| * (R.Z j)⁻¹) * dist k p) :=
      (continuous_const.mul (continuous_id.dist continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact hDom.mono' hMeas.aestronglyMeasurable (Filter.Eventually.of_forall (hResidual j ν))

/-- Certify the UV scalar on the actual split and packing of a realized
C.3 member, uniformly over the selected first step. -/
theorem lastMode_realizedSampledMemberC3_uvConverges_uniform
    [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : C3FirstStepMember W support s b) :
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (i : W.weights) (MP : CoefficientRgMatchedFlowParameters) (sites : ℕ ≃ HexCoord),
      ∀ (M : LastModeSampledNormalizationMember
          ⟨P.source i, s, b, P.hb, P.exactZeroScale i, P.exactZeroRadius i⟩),
        LastModeRealizedSampledMemberAtC3 hβ hξ (P.K i) MP s.val sites M →
        ∃ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching),
          let term := lastMode_movingPlanarVacuumRootTerm Q L packing (P.K i) M.param 0
          M.ultravioletScalar = (∑' j, term j) ∧ Summable (fun j => ‖term j‖) := by
  obtain ⟨p, hp, hWeight⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨_, _, _, _, _, _, hVacuum⟩ :=
    lastMode_movingPlanarVacuum_uniform_of_pressureFloor_diag F hexistence hparity p hp P.C
  filter_upwards [hVacuum] with β hVacuum hβ ξ hξ i MP sites M hRealized
  obtain ⟨_, _, _, _, _, Q, L, packing, _, _, _, hScalar⟩ := hRealized
  have hPressure : p ≤ freeDimerPressure (P.K i).weights := by
    rw [P.weight_eq i]
    exact hWeight i i.property
  exact ⟨Q, L, packing, hScalar,
    (hVacuum hβ ξ hξ Q (P.K i) hPressure M.param 0 L packing).1⟩

end TiltedIsing.Impl.Transfer

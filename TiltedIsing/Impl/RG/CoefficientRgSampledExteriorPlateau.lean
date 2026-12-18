-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstParametersProfile
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
public import TiltedIsing.Impl.RG.FirstStepFamilyMoving
import TiltedIsing.Impl.RG.FirstStepFamilyContractions
import TiltedIsing.Impl.RG.FirstStepFamilyExternal
import TiltedIsing.Impl.RG.FirstIntegrationExternalNode
import TiltedIsing.Impl.RG.FirstIntegrationExternalProfileBounds
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeReconstruction
import TiltedIsing.Impl.RG.DressedDispersionShellDerivation
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! # Recover the exterior plateau from the matched fast rows -/

public section

namespace TiltedIsing.Impl.RG

open Filter MeasureTheory Set Lozenge Dimers
open scoped ContDiff ENNReal

private theorem normalizedFourierInverse_ae_zero_of_bounded
    (f : ℝ × ℝ → ℂ) (hf : AEStronglyMeasurable f fatPatternMomentumMeasure)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ k ∂fatPatternMomentumMeasure, ‖f k‖ ≤ B)
    (hzero : ∀ x, normalizedFourierInverse f x = 0) :
    f =ᵐ[fatPatternMomentumMeasure] 0 := by
  classical
  let U := Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi
  have hU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hBox : U =ᵐ[volume.prod (volume : Measure ℝ)] momentumSquare :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hUae : ∀ᵐ k ∂fatPatternMomentumMeasure, k ∈ U := by
    rw [fatPatternMomentumMeasure, ← Measure.restrict_congr_set hBox]
    exact Measure.ae_smul_measure (ae_restrict_mem hU) _
  let g : ℝ × ℝ → ℂ := fun k => if k ∈ U ∧ ‖hf.mk f k‖ ≤ B then hf.mk f k else 0
  have hfg : f =ᵐ[fatPatternMomentumMeasure] g := by
    filter_upwards [hUae, hb, hf.ae_eq_mk] with k hk hbk he
    simp only [g, hk, true_and, ← he, ite_eq_left hbk]
  have hg : Measurable g := by
    exact Measurable.ite (hU.inter (measurableSet_le hf.measurable_mk.norm measurable_const))
      hf.measurable_mk measurable_const
  have hgb (k : ℝ × ℝ) : ‖g k‖ ≤ B := by
    dsimp only [g]
    split_ifs with h
    · exact h.2
    · simpa only [norm_zero] using hB
  have hOff (k : ℝ × ℝ) (hk : k ∉ U) : g k = 0 := by
    simp [g, hk]
  have hBoundary {v : ℝ × ℝ → ℂ} (hv : ∀ k ∉ U, v k = 0)
      (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart v x = 0 := by
    apply hv
    rintro ⟨h₀, h₁⟩
    obtain ⟨i, hi⟩ := hx
    have h (t : ℝ) (ht : 2 * Real.pi * t ∈ Ioo (-Real.pi) Real.pi) : |t| < 1 / 2 := by
      refine abs_lt.mpr ⟨?_, ?_⟩ <;> nlinarith only [ht.1, ht.2, Real.pi_pos]
    fin_cases i
    · exact (not_lt_of_ge hi) (h _ h₀)
    · exact (not_lt_of_ge hi) (h _ h₁)
  have hCoeff {v : ℝ × ℝ → ℂ} (hv : ∀ k ∉ U, v k = 0) (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (infraredCentralTorusLift (infraredUnitChart v)) n =
        normalizedFourierInverse v (-(n 0), -(n 1)) := by
    rw [infraredUnitChart_fourierCoeff v (hBoundary hv)]
    simpa only [Int.cast_neg] using (firstIntegration_normalizedInverse_eq v
      (fun k hk => hv k (fun h => hk ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩))
      (-(n 0), -(n 1))).symm
  let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  let G := infraredCentralTorusLift (infraredUnitChart g)
  have hrep : Measurable infraredCentralRep :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ))).measurable
  have hG : MemLp G 2 volume := by
    apply MemLp.of_bound _ B (Eventually.of_forall fun x => hgb _)
    apply Measurable.aestronglyMeasurable
    exact hg.comp (((measurable_const.mul (hrep.comp (measurable_pi_apply 0))).prodMk
      (measurable_const.mul (hrep.comp (measurable_pi_apply 1)))))
  have hGc (n : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff G n = 0 := by
    rw [hCoeff hOff, ← hzero (-(n 0), -(n 1))]
    rw [normalizedFourierInverse_eq_momentumIntegral, normalizedFourierInverse_eq_momentumIntegral]
    apply integral_congr_ae
    exact hfg.symm.mono fun k h => congrArg (· * _) h
  have hLp : hG.toLp G = 0 := by
    let e := (UnitAddTorus.mFourierBasis (d := Fin 2)).repr
    have he : e (hG.toLp G) = e 0 := by
      apply lp.ext
      funext n
      change UnitAddTorus.mFourierBasis.repr (hG.toLp G) n = (e 0) n
      rw [UnitAddTorus.mFourierBasis_repr, map_zero]
      change UnitAddTorus.mFourierCoeff (hG.toLp G) n = 0
      rw [← hGc n]
      exact integral_congr_ae (hG.coeFn_toLp.mono fun x hx => congrArg (_ • ·) hx)
    exact e.injective he
  have hGzero : G =ᵐ[volume] 0 := by
    have h := hG.coeFn_toLp.symm
    rw [hLp] at h
    exact h.trans (Lp.coeFn_zero ℂ 2 volume)
  let v : ℝ × ℝ → ℂ := fun k => ↑‖g k‖
  have hNorm := hCoeff (v := v) (fun k hk => by simp only [v, hOff k hk, norm_zero,
    Complex.ofReal_zero]) (0 : Fin 2 → ℤ)
  have hTorusZero : UnitAddTorus.mFourierCoeff
      (infraredCentralTorusLift (infraredUnitChart v)) (0 : Fin 2 → ℤ) = 0 := by
    have h : (fun x : UnitAddTorus (Fin 2) => UnitAddTorus.mFourier (-(0 : Fin 2 → ℤ)) x •
        infraredCentralTorusLift (infraredUnitChart v) x) =ᵐ[volume] (fun _ => (0 : ℂ)) :=
      hGzero.mono fun x hx => by
        change G x = 0 at hx
        change UnitAddTorus.mFourier (-(0 : Fin 2 → ℤ)) x • (↑‖G x‖ : ℂ) = 0
        simp [hx]
    simpa only [UnitAddTorus.mFourierCoeff, integral_zero] using integral_congr_ae h
  have hgi : Integrable (fun k => ‖g k‖) fatPatternMomentumMeasure :=
    (Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hgb)).norm
  have hIntegral : (∫ k, ‖g k‖ ∂fatPatternMomentumMeasure) = 0 := by
    rw [hTorusZero] at hNorm
    simp only [Pi.zero_apply, neg_zero, normalizedFourierInverse_eq_momentumIntegral,
      Int.cast_zero, mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hNorm
    change 0 = ∫ k, Complex.ofRealCLM ‖g k‖ ∂fatPatternMomentumMeasure at hNorm
    rw [Complex.ofRealCLM.integral_comp_comm hgi] at hNorm
    exact Complex.ofReal_eq_zero.mp hNorm.symm
  have hga := (integral_eq_zero_iff_of_nonneg (fun k => norm_nonneg (g k)) hgi).mp hIntegral
  exact hfg.trans (hga.mono fun k hk => norm_eq_zero.mp hk)

/-- If the fast rows of a first-step family agree with those of the physical
moving covariance, the cutoff encoded by the family agrees almost everywhere
with the physical slow cutoff. Multiplying by the original Kasteleyn symbol
before taking Fourier uniqueness uses the bounded interior multiplier
(the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem FirstStepFamilyData.cutoff_ae_eq_of_fastRows
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (f X : ℝ × ℝ → ℂ) (hf : Integrable f fatPatternMomentumMeasure)
    (hX : AEStronglyMeasurable (fun k => 1 - X k) fatPatternMomentumMeasure)
    (hXBound : ∀ᵐ k ∂fatPatternMomentumMeasure, ‖1 - X k‖ ≤ 1)
    (hIdentity : ∀ᵐ k ∂fatPatternMomentumMeasure, kasteleynSymbol K.weights k * f k = 1 - X k)
    (hRows : ∀ x, K.covariance.kernel y x = normalizedFourierInverse f x) :
    K.covariance.cutoff y =ᵐ[fatPatternMomentumMeasure] X := by
  let F (k : ℝ × ℝ) := (1 - K.covariance.cutoff y k) - (1 - X k)
  have hMeas := (K.covariance.interior_measurable y).sub hX
  have hBound : ∀ᵐ k ∂fatPatternMomentumMeasure, ‖F k‖ ≤ 2 := by
    filter_upwards [K.covariance.interior_bound y, hXBound] with k h₀ h₁
    exact (norm_sub_le _ _).trans (by linarith)
  have hInner₀ (x : ℤ × ℤ) :
      normalizedFourierInverse (fun k => 1 - K.covariance.cutoff y k) x =
        ∑ r : Fin 3, (fatPatternSymbolWeight K.weights r : ℂ) *
          K.covariance.kernel y (fatPatternSymbolNeighbor x r) := by
    simp only [FirstStepFamilyCovariance.kernel]
    have h := firstStepFamily_neighbor_contraction K.weights _
      (K.covariance.multiplier_integrable y) x 0
    simp only [sub_zero] at h
    rw [h, normalizedFourierInverse_eq_momentumIntegral, normalizedFourierInverse_eq_momentumIntegral]
    apply integral_congr_ae
    filter_upwards [K.covariance.identity y] with k hk
    rw [← K.symbol_eq, hk]
  have hInner₁ (x : ℤ × ℤ) :
      normalizedFourierInverse (fun k => 1 - X k) x =
        ∑ r : Fin 3, (fatPatternSymbolWeight K.weights r : ℂ) *
          K.covariance.kernel y (fatPatternSymbolNeighbor x r) := by
    simp_rw [hRows]
    have h := firstStepFamily_neighbor_contraction K.weights f hf x 0
    simp only [sub_zero] at h
    rw [h, normalizedFourierInverse_eq_momentumIntegral, normalizedFourierInverse_eq_momentumIntegral]
    apply integral_congr_ae
    filter_upwards [hIdentity] with k h
    rw [h]
  have hZero (x : ℤ × ℤ) : normalizedFourierInverse F x = 0 := by
    rw [normalizedFourierInverse_eq_momentumIntegral]
    change (∫ k, F k * correctGramCharacter x k ∂fatPatternMomentumMeasure) = _
    change (∫ k, ((1 - K.covariance.cutoff y k) - (1 - X k)) * correctGramCharacter x k
      ∂fatPatternMomentumMeasure) = 0
    simp_rw [sub_mul (1 - K.covariance.cutoff y _) (1 - X _) (correctGramCharacter x _)]
    rw [integral_sub (firstStepFamily_character_integrable _
        (Integrable.of_bound (K.covariance.interior_measurable y) 1 (K.covariance.interior_bound y)) x)
      (firstStepFamily_character_integrable _ (Integrable.of_bound hX 1 hXBound) x)]
    have he := (hInner₀ x).trans (hInner₁ x).symm
    simp only [normalizedFourierInverse_eq_momentumIntegral] at he
    simpa only [correctGramCharacter] using sub_eq_zero.mpr he
  filter_upwards [normalizedFourierInverse_ae_zero_of_bounded F hMeas (by norm_num) hBound hZero]
    with k hk
  change (1 - K.covariance.cutoff y k) - (1 - X k) = 0 at hk
  linear_combination -hk

/-- The family's exterior plateau can be tested using any a.e. representative
of its slow cutoff that is continuous on the interior momentum square.
This gives a pointwise statement on the physical momenta in that square. -/
theorem FirstStepFamilyData.external_plateau_of_cutoff_ae_eq
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (X : ℝ × ℝ → ℂ) (hX : K.covariance.cutoff y =ᵐ[fatPatternMomentumMeasure] X)
    (hXC : ContinuousOn X (interior momentumSquare))
    (hExt : ContinuousOn (K.externalMultiplier y) (interior momentumSquare)) :
    ∀ k ∈ interior momentumSquare, X k ≠ 0 → K.externalMultiplier y k = 1 := by
  have hProd : (fun k => X k * (K.externalMultiplier y k - 1)) =ᵐ[fatPatternMomentumMeasure] 0 := by
    filter_upwards [hX] with k hk
    by_cases hz : X k = 0
    · simp [hz]
    · have h := K.external_plateau y k (hk.trans_ne hz)
      simp [h]
  rw [fatPatternMomentumMeasure, Measure.ae_ennreal_smul_measure_eq (by positivity)] at hProd
  have hOpen := ae_restrict_of_ae_restrict_of_subset interior_subset hProd
  have he : EqOn (fun k => X k * (K.externalMultiplier y k - 1)) 0 (interior momentumSquare) :=
    Measure.eqOn_open_of_ae_eq hOpen isOpen_interior (hXC.mul (hExt.sub continuousOn_const))
      continuousOn_const
  intro k hk hne
  exact sub_eq_zero.mp ((mul_eq_zero.mp (he hk)).resolve_left hne)

/-- The periodic first-step multiplier is continuous on the open fundamental
square at any positive scale. Centering is the identity there. -/
theorem firstStepFamilyPeriodicExternal_continuousOn_interior
    (w : LiquidHoneycombWeights) (P : FirstParametersProfile) {d : ℝ} (hd : 0 < d) :
    ContinuousOn (firstStepFamilyPeriodicExternal w P.toFun d) (interior momentumSquare) := by
  have hreg := firstIntegrationExternalSymbol_regular w P.gevrey.1
    (isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure
      (closure_minimal P.support Metric.isClosed_closedBall)) d hd 0
  have hc : Continuous (firstIntegrationExternalCutoffSymbol w P.toFun d) := by
    simpa only [Fin.val_zero, pow_zero, one_mul] using hreg.1
  refine hc.continuousOn.congr ?_
  intro k hk
  have h : k ∈ Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi := by
    simpa only [momentumSquare, interior_prod_eq, interior_Icc] using hk
  have hcenter : physicalTorusChartDifference k 0 = k := by
    have he := physicalTorusChartDifference_add_interior_shell 0 k h.1.1 h.1.2 h.2.1 h.2.2
    rwa [zero_add] at he
  simp only [firstStepFamilyPeriodicExternal, hcenter]

set_option backward.isDefEq.respectTransparency false in
/-- For the physical moving covariance, equality of the fast rows and the
prescribed exterior profile give the plateau on the interior square. In
particular, a geometric upper bound on the older record's exterior scale
is unnecessary for this pointwise conclusion (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem FirstStepFamilyData.external_plateau_of_movingFastRows
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (A : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter A.toSmall.s₀.val A.toSmall.bStar)
    (hμ : (sourceFastSetup A z).mu = kasteleynSymbol K.weights)
    (hRows : ∀ x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement A z x)
    (P : FirstParametersProfile)
    (hExt : ∀ k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal K.weights P.toFun
      (2 * C.scale) k) :
    ∀ k ∈ interior momentumSquare, physicalDispersionCutoff (sourceFastSetup A z) k ≠ 0 →
      K.externalMultiplier y k = 1 := by
  obtain ⟨_, D, hsymbol, hmult, hcut⟩ := firstStepFamilyMoving_covariance A
  let X := fun k => (physicalDispersionCutoff (sourceFastSetup A z) k : ℂ)
  have hDX : D.cutoff z = X := congrFun hcut z
  have hDμ : D.symbol = kasteleynSymbol K.weights := by
    refine hsymbol.trans (Eq.trans ?_ hμ)
    exact funext fun k => ((sourceFastSetup A z).mu_eq k).symm
  have hRow (x : ℤ × ℤ) : K.covariance.kernel y x = normalizedFourierInverse (D.multiplier z) x := by
    rw [hRows, hmult]
    exact firstStepFamilyMoving_normalizedInverse A z x
  have hIdentity : ∀ᵐ k ∂fatPatternMomentumMeasure,
      kasteleynSymbol K.weights k * D.multiplier z k = 1 - D.cutoff z k := by
    rw [← hDμ]
    exact D.identity z
  have he : K.covariance.cutoff y =ᵐ[fatPatternMomentumMeasure] D.cutoff z :=
    K.cutoff_ae_eq_of_fastRows y (D.multiplier z) (D.cutoff z)
    (D.multiplier_integrable z) (D.interior_measurable z) (D.interior_bound z)
    hIdentity hRow
  rw [hDX] at he
  have hXC : Continuous X := by
    apply Complex.continuous_ofReal.comp
    have h := A.toSmall.physicalCutoff_jointContinuous.comp
      (show Continuous (fun k : ℝ × ℝ => (z, k)) from continuous_const.prodMk continuous_id)
    simpa only [sourceFastSetup, Function.comp_def] using h
  have hExtC : ContinuousOn (K.externalMultiplier y) (interior momentumSquare) := by
    rw [funext hExt]
    exact firstStepFamilyPeriodicExternal_continuousOn_interior K.weights P
      (mul_pos (by norm_num) C.scale_pos)
  exact fun k hk hCut => K.external_plateau_of_cutoff_ae_eq y X he hXC.continuousOn
    hExtC k hk (Complex.ofReal_ne_zero.mpr hCut)

end TiltedIsing.Impl.RG

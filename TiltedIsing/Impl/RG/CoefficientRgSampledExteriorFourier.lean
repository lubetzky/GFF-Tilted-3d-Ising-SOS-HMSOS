-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialExternalImage
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialPeriodicFourier
import all TiltedIsing.Impl.RG.CoefficientRgSampledExteriorPlateau
import TiltedIsing.Impl.RG.FirstIntegrationExternalProfileBounds
import TiltedIsing.Impl.RG.DressedDispersionShellFamily
import TiltedIsing.Impl.RG.FirstIntegrationFastPeriodicity
import Mathlib.Tactic

/-! # Fourier recovery of a tied exterior multiplier at its own scale -/

public section

namespace TiltedIsing.Impl.RG

open Filter MeasureTheory Set Lozenge
open scoped ContDiff ENNReal

private theorem centered_momentum_mem_square (p : ℝ × ℝ) :
    physicalTorusChartDifference p 0 ∈ momentumSquare := by
  have h (x : ℝ) :
      x - 2 * Real.pi * (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℤ) ∈ Icc (-Real.pi) Real.pi := by
    have hπ : 0 < 2 * Real.pi := by positivity
    have hlo := (le_div_iff₀ hπ).mp (Int.floor_le ((x + Real.pi) / (2 * Real.pi)))
    have hhi := (div_lt_iff₀ hπ).mp (Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi)))
    constructor <;> linarith
  simpa only [momentumSquare, mem_prod, physicalTorusChartDifference,
    Prod.fst_zero, Prod.snd_zero, sub_zero] using And.intro (h p.1) (h p.2)

set_option backward.isDefEq.respectTransparency false in
/-- The already summable inverse transform recovers a centered continuous
plane symbol pointwise. At a chart edge the continuous Fourier series has
the one-sided values of the same plane symbol. This recovers the actual
periodic sample even for a tied cutoff with no recorded boundary margin. -/
private theorem centeredSymbol_latticeFourier_of_summable
    (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hper : ∀ (k : ℝ × ℝ) (m n : ℤ),
      g (physicalTorusChartDifference
        (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) 0) =
        g (physicalTorusChartDifference k 0))
    (hs : Summable (fun x => ‖normalizedFourierInverse
      (fun k => g (physicalTorusChartDifference k 0)) x‖)) (p : ℝ × ℝ) :
    (∑' x : ℤ × ℤ, normalizedFourierInverse (fun k => g (physicalTorusChartDifference k 0)) x *
      Complex.exp (-Complex.I * (momentumPairing p (x.1, x.2) : ℂ))) =
      g (physicalTorusChartDifference p 0) := by
  classical
  let f := fun k => g (physicalTorusChartDifference k 0)
  let u (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)]
  let q (p : ℝ × ℝ) : UnitAddTorus (Fin 2) := fun i => (u p i : UnitAddCircle)
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    (finTwoArrowEquiv ℤ).trans (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))
  let v (n : Fin 2 → ℤ) := normalizedFourierInverse f (e n)
  let F := infraredUnitChart f
  have hfper (x : Fin 2 → ℝ) (n : Fin 2 → ℤ) : F (x + fun i => (n i : ℝ)) = F x := by
    simpa only [F, infraredUnitChart, Pi.add_apply, Prod.mk_add_mk, mul_add] using
      hper (2 * Real.pi * x 0, 2 * Real.pi * x 1) (n 0) (n 1)
  let H := infraredCentralTorusLift F
  have hHcoeff (n : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff H n = v n :=
    periodicUnitChart_fourierCoeff f hfper n
  let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  have hCompact : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hCompact.exists_bound_of_continuousOn hg.continuousOn
  have hb (k : ℝ × ℝ) : ‖f k‖ ≤ B := hB _ (centered_momentum_mem_square k)
  have hfmeas : Measurable f := by
    apply hg.measurable.comp
    unfold physicalTorusChartDifference
    fun_prop
  have hrep : Measurable infraredCentralRep :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ))).measurable
  let kOf (t : UnitAddTorus (Fin 2)) :=
    (2 * Real.pi * infraredCentralRep (t 0), 2 * Real.pi * infraredCentralRep (t 1))
  have hkOf : Measurable kOf :=
    (measurable_const.mul (hrep.comp (measurable_pi_apply 0))).prodMk
      (measurable_const.mul (hrep.comp (measurable_pi_apply 1)))
  have hH : MemLp H 2 volume :=
    MemLp.of_bound (hfmeas.comp hkOf).aestronglyMeasurable B
      (Eventually.of_forall fun x : UnitAddTorus (Fin 2) => hb (kOf x))
  let M (n : Fin 2 → ℤ) := v n • UnitAddTorus.mFourier n
  let P : C(UnitAddTorus (Fin 2), ℂ) := ∑' n, M n
  have hM : Summable M := by
    apply Summable.of_norm
    simpa only [M, norm_smul, UnitAddTorus.mFourier_norm, mul_one, v, f, Function.comp_def]
      using hs.comp_injective e.injective
  have hLP : ContinuousMap.toLp 2 volume ℂ P = hH.toLp H := by
    apply HasSum.unique ((ContinuousMap.toLp 2 volume ℂ).hasSum hM.hasSum)
    have hCoeff (n : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff (hH.toLp H) n = v n :=
      (integral_congr_ae (hH.coeFn_toLp.mono fun t ht =>
        congrArg (UnitAddTorus.mFourier (-n) t • ·) ht)).trans (hHcoeff n)
    simpa only [M, map_smul, UnitAddTorus.mFourierLp, hCoeff] using
      UnitAddTorus.hasSum_mFourier_series_L2 (hH.toLp H)
  have hAe : (P : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] H := by
    exact (ContinuousMap.coeFn_toLp volume P).symm.trans (hLP ▸ hH.coeFn_toLp)
  let G (k : ℝ × ℝ) := P (q k)
  have hG : Continuous G := by
    apply P.continuous.comp
    exact continuous_pi fun i => (AddCircle.continuous_mk' 1).comp
      (by fin_cases i <;> simp [u] <;> fun_prop)
  have hGper (k : ℝ × ℝ) (m n : ℤ) :
      G (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) = G k := by
    change P (q _) = P (q k)
    apply congrArg P
    funext i
    fin_cases i <;> simp [q, u, add_div, mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  have hLiftG : infraredCentralTorusLift (infraredUnitChart G) = P := by
    funext t
    change P (q (kOf t)) = P t
    apply congrArg P
    funext i
    have h : (infraredCentralRep (t i) : UnitAddCircle) = t i := AddCircle.coe_equivIoc
    fin_cases i <;> simpa [q, kOf, u, mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)]
      using h
  have hInverse (x : ℤ × ℤ) : normalizedFourierInverse G x = normalizedFourierInverse f x := by
    obtain ⟨n, rfl⟩ := e.surjective x
    have hGp (x : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
        infraredUnitChart G (x + fun i => (n i : ℝ)) = infraredUnitChart G x := by
      simpa only [infraredUnitChart, Pi.add_apply, Prod.mk_add_mk, mul_add] using
        hGper (2 * Real.pi * x 0, 2 * Real.pi * x 1) (n 0) (n 1)
    change normalizedFourierInverse G (-(n 0), -(n 1)) = v n
    rw [← periodicUnitChart_fourierCoeff G hGp n, ← hHcoeff n, hLiftG]
    exact integral_congr_ae (hAe.mono fun t ht => congrArg (UnitAddTorus.mFourier (-n) t • ·) ht)
  have hAef : G =ᵐ[fatPatternMomentumMeasure] f := by
    have hb' (k : ℝ × ℝ) : ‖G k - f k‖ ≤ ‖P‖ + B :=
      (norm_sub_le _ _).trans (add_le_add (P.norm_coe_le_norm _) (hb _))
    have hzero (x : ℤ × ℤ) : normalizedFourierInverse (fun k => G k - f k) x = 0 := by
      let phase (k : ℝ × ℝ) := Complex.exp (Complex.I * (momentumPairing k (x.1, x.2) : ℂ))
      have hm : Measurable phase := by
        dsimp [phase]
        fun_prop [momentumPairing]
      have hnorm (k : ℝ × ℝ) : ‖phase k‖ = 1 := by simp [phase, Complex.norm_exp]
      have hi (a : ℝ × ℝ → ℂ) (ha : Measurable a) (b : ℝ) (hab : ∀ k, ‖a k‖ ≤ b) :
          Integrable (fun k => a k * phase k) fatPatternMomentumMeasure :=
        Integrable.of_bound (ha.mul hm).aestronglyMeasurable b
          (Eventually.of_forall (fun k => by simpa only [norm_mul, hnorm, mul_one] using hab k))
      have hz := hInverse x
      simp only [normalizedFourierInverse_eq_momentumIntegral] at hz ⊢
      change (∫ k, (G k - f k) * phase k ∂fatPatternMomentumMeasure) = 0
      simp only [sub_mul]
      rw [integral_sub (hi G hG.measurable ‖P‖ (fun k => P.norm_coe_le_norm (q k)))
        (hi f hfmeas B hb)]
      exact sub_eq_zero.mpr hz
    have hz := normalizedFourierInverse_ae_zero_of_bounded (fun k => G k - f k)
      ((hG.measurable.sub hfmeas).aestronglyMeasurable) (norm_nonneg _ |>.trans (hb' 0))
      (Eventually.of_forall hb') hzero
    exact hz.mono fun k hk => sub_eq_zero.mp hk
  have hAe' : G =ᵐ[(volume.prod volume).restrict momentumSquare] g := by
    rw [fatPatternMomentumMeasure, Measure.ae_ennreal_smul_measure_eq (by positivity)] at hAef
    have hbox : momentumSquare =ᵐ[volume.prod volume] interior momentumSquare := by
      rw [momentumSquare, interior_prod_eq, interior_Icc]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm
    have hbox' := Measure.restrict_congr_set hbox
    rw [hbox'] at hAef ⊢
    filter_upwards [hAef, ae_restrict_mem (μ := volume.prod volume) isOpen_interior.measurableSet] with k hk hki
    have hki' : k ∈ Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi := by
      simpa only [momentumSquare, interior_prod_eq, interior_Icc] using hki
    have hC := physicalTorusChartDifference_add_interior_shell 0 k
      hki'.1.1 hki'.1.2 hki'.2.1 hki'.2.2
    rw [zero_add] at hC
    simpa only [f, hC] using hk
  have hClosed : momentumSquare ⊆ closure (interior momentumSquare) := by
    rw [momentumSquare, interior_prod_eq, closure_prod_eq,
      closure_interior_Icc (ne_of_lt (by linarith [Real.pi_pos] : -Real.pi < Real.pi))]
  have heq := Measure.eqOn_of_ae_eq hAe' hG.continuousOn hg.continuousOn hClosed
  have hGp : G p = g (physicalTorusChartDifference p 0) := by
    obtain ⟨m, n, hp⟩ := physicalTorusChartDifference_reconstruct_shell p 0
    have hp' : p = physicalTorusChartDifference p 0 +
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by simpa only [zero_add] using hp
    exact (congrArg G hp').trans ((hGper _ _ _).trans (heq (centered_momentum_mem_square p)))
  have hphase (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourier n (q p) =
        Complex.exp (-Complex.I * (momentumPairing p ((e n).1, (e n).2) : ℂ)) := by
    simp only [q, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      fourier_coe_apply, div_one, Complex.ofReal_one]
    rw [← Complex.exp_add]
    congr 1
    simp [u, e, finTwoArrowEquiv, momentumPairing]
    field_simp
    ring
  rw [← hGp, ← e.tsum_eq]
  change (∑' n, v n * _) = (∑' n, M n) (q p)
  calc
    _ = ∑' n, (M n) (q p) := tsum_congr fun n => by
      simp only [M, ContinuousMap.smul_apply, hphase, smul_eq_mul]
    _ = _ := ContinuousMap.tsum_apply hM (q p)

/-- The two tied exterior rows recover the sampled multiplier and its
Kasteleyn transform at their own scale, including the faces of the
momentum square. Absolute summability is supplied by the first-step
record (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem FirstStepFamilyData.tiedExterior_latticeFourier
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (P : FirstParametersProfile)
    (hprofile : ∀ k, K.externalMultiplier y k =
      firstStepFamilyPeriodicExternal K.weights P.toFun (2 * C.scale) k)
    (j : Fin 2) (p : ℝ × ℝ) :
    (∑' x : HexCoord, K.externalKernelOfOrder y j x *
      Complex.exp (-Complex.I * (momentumPairing p (x.1, x.2) : ℂ))) =
      K.covariance.symbol p ^ (j : ℕ) * K.externalMultiplier y p := by
  let w := K.weights
  let d := 2 * C.scale
  let g : ℝ × ℝ → ℂ := fun k =>
    kasteleynSymbol w k ^ (j : ℕ) * firstIntegrationExternalCutoffSymbol w P.toFun d k
  have hg : Continuous g :=
    (firstIntegrationExternalSymbol_regular w P.gevrey.1
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) P.support)
      d (mul_pos (by norm_num) C.scale_pos) j).1
  have he (k : ℝ × ℝ) : g (physicalTorusChartDifference k 0) =
      K.covariance.symbol k ^ (j : ℕ) * K.externalMultiplier y k := by
    obtain ⟨m, n, hk⟩ := physicalTorusChartDifference_reconstruct_shell k 0
    have hsym : kasteleynSymbol w k = kasteleynSymbol w (physicalTorusChartDifference k 0) := by
      have hk' := congrArg (kasteleynSymbol w) hk
      simpa only [zero_add, kasteleynSymbol_integer_periods] using hk'
    rw [K.symbol_eq, hprofile, hsym]
    rfl
  have hrow (x : HexCoord) : K.externalKernelOfOrder y j x =
      normalizedFourierInverse (fun k => g (physicalTorusChartDifference k 0)) x := by
    simp_rw [he]
    fin_cases j
    · simpa [FirstStepFamilyData.externalKernelOfOrder] using K.external_fourier y x
    · simpa [FirstStepFamilyData.externalKernelOfOrder] using K.external_interior_fourier y x
  have hs := K.externalKernelOfOrder_summable y j
  simp_rw [hrow] at hs ⊢
  rw [← he]
  apply centeredSymbol_latticeFourier_of_summable g hg _ hs
  intro k m n
  rw [physicalTorusChartDifference_addPeriod]

end TiltedIsing.Impl.RG

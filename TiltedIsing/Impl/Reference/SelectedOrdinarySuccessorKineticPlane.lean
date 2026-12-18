-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKineticRestoration
public import TiltedIsing.Impl.Reference.SelectedFirstCenteredReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroMeasureLimit
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # The compensated kinetic coefficient at the second native shell -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem kineticSteinerWeight_le_unscaled (T : ℝ) [Fact (0 < T)] {κ k : ℝ}
    (hκ : 0 ≤ κ) (hk : κ ≤ k) (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    referenceUV_torusSteinerWeight T κ x ≤ ENNReal.ofReal
      (referenceUV_steinerEdgeWeight k (x (.inl 0) - x (.inl 1)) 0) := by
  classical
  let q := referenceUV_toSquareTorus T
  let u := x (Sum.inl 0)
  let v := x (Sum.inl 1)
  have hS : Finset.univ.image (q ∘ x) = {q u, q v} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with i | i
      · fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Fin.elim0 i
    · rintro (rfl | rfl)
      · exact ⟨.inl 0, rfl⟩
      · exact ⟨.inl 1, rfl⟩
  have hd : dist (q u) (q v) ≤ ‖u-v‖ := by
    rw [dist_eq_norm, ← show q (u-v) = q u - q v from
      Prod.ext (AddCircle.coe_sub T u.1 v.1) (AddCircle.coe_sub T u.2 v.2)]
    exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
  have hdist : dist (q u) (q v) ≤ dist (u-v) 0 := by simpa only [dist_zero_right] using hd
  unfold referenceUV_torusSteinerWeight
  change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image (q ∘ x))) ≤ _
  rw [hS, referenceUV_steinerWeight, referenceUV_steinerLength_pair, Finset.coe_insert,
    Finset.coe_singleton, Metric.diam_pair, referenceUV_steinerEdgeWeight]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_)
    (Real.exp_nonneg _) (sq_nonneg _))
  · exact pow_le_pow_left₀ (by positivity) (by linarith only [hdist]) 2
  · exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt hdist) (Real.sqrt_nonneg _)
      (by linarith)

/-- The kinetic subtraction entering depth one has a signed plane
coefficient and a uniform spatial variation bound. The sign and
quadratic field factor are those of the actual prepared input. -/
theorem selectedOrdinaryFirstInput_kineticPlaneBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d C κ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let t := packet7InitialRadius D/2
        let z := nativeStepRatio D g 1
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let K (L : ℝ) (w : ℤˣ) := (-(1+z)⁻¹) •
          nativeCenteredC3KineticCoefficient Q t (t*L) 1 z a w
        let Kplane (w : ℤˣ) := (-(1+z)⁻¹) •
          (volume.withDensityᵥ (shellInverseFourierInterpolation
            (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 1 z w q))).map
              nativeCenteredKineticPositions
        ‖z‖ ≤ 1/2 ∧
        (∀ w, IsFiniteMeasure (Kplane w).variation ∧
          Tendsto (fun L => VectorMeasure.etvDist (K L w) (Kplane w)) atTop (𝓝 0)) ∧
        ∀ (L : ℝ) [Fact (0 < t*L)],
          let T := t*L
          ∀ w, IsFiniteMeasure (K L w).variation ∧
            (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(K L w).variation) ≤
              ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨Ck, κ, hCk, hκ, hK⟩ := nativeCenteredC3KineticCoefficient_weightedMass nativeUVC3Parameters
  obtain ⟨d,C,hd,hC,hz⟩ := selectedNativeFirstSuccessor_kinetic_limit P
  refine ⟨min d (2*C)⁻¹, 2*Ck*C, κ, lt_min hd (by positivity), by positivity, hκ, ?_⟩
  intro i g hg D Q t z a K Kplane
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  obtain ⟨_,_,hZ⟩ := hz i g (hg.trans_le (min_le_left _ _))
  have hSmall : ‖z‖ ≤ 1/2 := hZ.trans (by
    have h := hg.trans_le (min_le_right _ _)
    rw [inv_eq_one_div, lt_div_iff₀ (show 0 < 2*C by positivity)] at h
    nlinarith only [h])
  refine ⟨hSmall, ?_, ?_⟩
  · intro w
    let m q := a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 1 z w q
    let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation m)).map nativeCenteredKineticPositions
    have h := tendsto_nativeCenteredC3KineticCoefficient_variation Q t 1 z a w
    have hFin : IsFiniteMeasure ν.variation := h.1
    have hLim : Tendsto (fun L => VectorMeasure.etvDist
        (nativeCenteredC3KineticCoefficient Q t (t*L) 1 z a w) ν) atTop (𝓝 0) :=
      h.2.comp (tendsto_id.const_mul_atTop ht)
    refine ⟨?_, tendsto_scaledCoefficient_variation (-(1+z)⁻¹)
      (fun L => nativeCenteredC3KineticCoefficient Q t (t*L) 1 z a w) ν hLim⟩
    change IsFiniteMeasure (((-(1+z)⁻¹) • ν).variation)
    rw [VectorMeasure.variation_smul]
    infer_instance
  · intro L hPeriod T w
    have hT : 0 < T := hPeriod.out
    let μ := nativeCenteredC3KineticCoefficient Q t T 1 z a w
    have hmass : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) ≤ ENNReal.ofReal (Ck*‖z‖) := by
      refine (lintegral_mono (kineticSteinerWeight_le_unscaled T hκ.le le_rfl)).trans ?_
      simpa only [μ, pow_one, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul, mul_one] using
        hK Q rfl t T ht hT 1 z w
    have : IsFiniteMeasure μ.variation := by
      refine ⟨?_⟩
      rw [← lintegral_one]
      exact ((lintegral_mono (referenceUV_torusSteinerWeight_one_le T κ hκ.le)).trans hmass).trans_lt
        ENNReal.ofReal_lt_top
    change IsFiniteMeasure (((-(1+z)⁻¹) • μ).variation) ∧
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂((-(1+z)⁻¹) • μ).variation) ≤ _
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def]
    refine ⟨⟨?_⟩, ?_⟩
    · change (‖-(1+z)⁻¹‖₊ : ℝ≥0∞) * μ.variation univ < ⊤
      exact (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)).lt_top
    have hInv : (‖-(1+z)⁻¹‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
      rw [← enorm_eq_nnnorm, ← ofReal_norm, norm_neg]
      exact ENNReal.ofReal_le_ofReal (inverseRatio_norm_le_two hSmall)
    refine (mul_le_mul' hInv hmass).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_left hZ hCk.le]

end TiltedIsing.Impl.Reference.Packet7R1

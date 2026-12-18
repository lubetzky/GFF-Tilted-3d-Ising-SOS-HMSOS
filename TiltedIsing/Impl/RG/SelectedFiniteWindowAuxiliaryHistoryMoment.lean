-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
public import TiltedIsing.Impl.Reference.PositionHistorySlopeLimit
import TiltedIsing.Impl.RG.SelectedMovingRatioTorusLine
import TiltedIsing.Impl.RG.SelectedMovingRatioResidual
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Period-independent first moment of a history at a prescribed ratio -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem norm_torusHistoryDensity_le_atRatio
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖z‖ ≤ 1/2)
    {q n : ℕ} (A : GaussianOccurrenceFamily V (q+q+n))
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) :
    ‖nativePositionHistoryDensity A
        (torusCovarianceAtRatio D z j L χ ψ u v d e) S H‖ ≤
      ‖contractionCovarianceProduct
          (torusCovarianceAtRatio D z j L χ ψ u v d e) H‖ *
        (((384/Real.pi^2)*((2 : ℝ)^j)⁻¹)^(q-S.toList.length) *
          (2*((2 : ℝ)^j)⁻¹)^((∑ i, (d (contractionResidualBlack H i)).length) +
            (∑ i, (e (contractionResidualWhite H i)).length))) := by
  let C := torusCovarianceAtRatio D z j L χ ψ u v d e
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  have hres : ‖∫ t in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det‖ ≤
      ((384/Real.pi^2)*((2 : ℝ)^j)⁻¹)^(q-S.toList.length) *
        (2*((2 : ℝ)^j)⁻¹)^((∑ i, (d (contractionResidualBlack H i)).length) +
          (∑ i, (e (contractionResidualWhite H i)).length)) := by
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Eventually.of_forall fun t =>
        norm_selectedTorusWickResidualDet_le_atRatio D z j hL hz χ ψ u v d e S
          A.blackVertex A.whiteVertex t H)
    simpa [C, torusCovarianceAtRatio, I, Real.volume_Icc_pi, Measure.real] using h
  have hsign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  unfold nativePositionHistoryDensity
  rw [norm_mul, norm_mul, norm_mul, hsign, firstTree_unitSign_norm, one_mul, one_mul]
  exact mul_le_mul_of_nonneg_left hres (norm_nonneg _)

/-- The same density majorant works for all sufficiently large auxiliary
periods and for every incoming ratio on the guarded disc. Its first
Steiner moment is integrable on the full translation space. -/
theorem selectedHistoryDensity_torusDomination_moment_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
    {V : Type*} [Fintype V] [LinearOrder V] {q k : ℕ} (A : GaussianOccurrenceFamily V (q+q+k))
    (Sf : Finset (ForestPair V)) (H : ContractionHistory q Sf.toList.length)
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (hde : ∀ h, (d (jetKernelOneStepHistoryBlackEmbedding H h)).length +
      (e (jetKernelOneStepHistoryWhiteEmbedding H h)).length ≤ 4)
    {Y : Type*} (u v : Y × (Fin Sf.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hDisp : ∀ p h, v p (jetKernelOneStepHistoryWhiteEmbedding H h) -
      u p (jetKernelOneStepHistoryBlackEmbedding H h) = p.2 h) :
    let D := packet7C3SelectedChart P i
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    ∃ G : (Fin Sf.toList.length → ℝ × ℝ) → ℝ, (∀ x, 0 ≤ G x) ∧
      Integrable G (Measure.pi fun _ => volume) ∧
      Integrable (fun x => (∏ h, referenceUV_steinerEdgeWeight 0 (R • x h) (0 : ℝ × ℝ)) * G x)
        (Measure.pi fun _ => volume) ∧
      ∀ L : ℝ, 0 < L → 1 ≤ R * L → ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ p,
        (∀ h, p.2 h ∈ Metric.closedBall (0 : ℝ × ℝ) (packet7InitialRadius D / 2 * L / 2)) →
        ‖nativePositionHistoryDensity A
          (torusCovarianceAtRatio D z j L χ ψ (u p) (v p) d e) Sf H‖ ≤
            G p.2 := by
  intro D R
  let n := Sf.toList.length
  let Bk := jetKernelOneStepHistoryBlackEmbedding H
  let Wk := jetKernelOneStepHistoryWhiteEmbedding H
  obtain ⟨B, κ₀, hB, hκ₀, Hdom⟩ := selectedOrdinaryLabelledPlacement_torusDomination_atRatio P
  have hGex (h : Fin n) := Hdom i j _ (hde h)
  choose G hGc hG0 hGint hGdom using hGex
  have hew (y : ℝ × ℝ) : 0 ≤ referenceUV_steinerEdgeWeight 0 (R • y) (0 : ℝ × ℝ) :=
    zero_le_one.trans (one_le_referenceUV_steinerEdgeWeight_zero _ _)
  have hewc : Continuous fun y : ℝ × ℝ => referenceUV_steinerEdgeWeight 0 (R • y) (0 : ℝ × ℝ) := by
    unfold referenceUV_steinerEdgeWeight
    fun_prop
  have hEi (h : Fin n) : Integrable
      (fun y => referenceUV_steinerEdgeWeight 0 (R • y) (0 : ℝ × ℝ) * G h y) volume := by
    refine ⟨(hewc.mul (hGc h)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => mul_nonneg (hew y) (hG0 h y))]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B * R^((d (Bk h)).length +
      (e (Wk h)).length) / R))
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (hGint h 0 le_rfl hκ₀.le)
    exact ENNReal.ofReal_mul (hew y)
  have hGi (h : Fin n) : Integrable (G h) volume := by
    refine (hEi h).mono' (hGc h).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hG0 h y)]
    calc G h y = 1 * G h y := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_referenceUV_steinerEdgeWeight_zero _ _) (hG0 h y)
  let Res : ℝ := ((384/Real.pi^2)*R)^(q-n) *
    (2*R)^((∑ h, (d (contractionResidualBlack H h)).length) +
      (∑ h, (e (contractionResidualWhite H h)).length))
  have hRes : 0 ≤ Res := by positivity
  refine ⟨fun x => Res * ∏ h, G h (x h), fun x =>
    mul_nonneg hRes (Finset.prod_nonneg fun h _ => hG0 h _),
    (Integrable.fintype_prod fun h => hGi h).const_mul Res, ?_, ?_⟩
  · have hfun : (fun x : Fin n → ℝ × ℝ =>
        (∏ h, referenceUV_steinerEdgeWeight 0 (R • x h) (0 : ℝ × ℝ)) * (Res * ∏ h, G h (x h))) =
        fun x => Res * ∏ h, (referenceUV_steinerEdgeWeight 0 (R • x h) (0 : ℝ × ℝ) * G h (x h)) := by
      funext x
      rw [Finset.prod_mul_distrib]
      ring
    rw [hfun]
    exact (Integrable.fintype_prod (f := fun h y =>
      referenceUV_steinerEdgeWeight 0 (R • y) (0 : ℝ × ℝ) * G h y) hEi).const_mul Res
  intro L hL hRL z hz p hp
  have hdens := norm_torusHistoryDensity_le_atRatio D z j hL hz A χ ψ (u p) (v p) d e Sf H
  have hprod : ‖contractionCovarianceProduct
      (torusCovarianceAtRatio D z j L χ ψ (u p) (v p) d e) H‖ ≤
      ∏ h, G h (p.2 h) := by
    rw [jetKernelOneStep_history_covariance_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun h _ => ?_
    have hmem : v p (Wk h) - u p (Bk h) ∈
        Metric.closedBall (0 : ℝ × ℝ) (packet7InitialRadius D / 2 * L / 2) := by
      rw [hDisp]
      exact hp h
    have := hGdom h hRL z hz χ ψ (u p) (v p) d e (Bk h) (Wk h) rfl hmem
    rwa [hDisp] at this
  calc
    _ ≤ _ := hdens
    _ ≤ (∏ h, G h (p.2 h)) * Res := by gcongr
    _ = _ := mul_comm _ _

end TiltedIsing.Impl.Reference.Packet7R1

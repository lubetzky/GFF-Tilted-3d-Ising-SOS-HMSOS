-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledSpanningMass
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import Mathlib.Tactic

/-! # Weighted central section of a native labelled placement -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters

private theorem measurable_weightedCentralLine
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) (b w : Fin q)
    (r κ : ℝ) :
    Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
        ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (fun _ => 0) (fun _ => x) d e b w‖ₑ) := by
  let v₀ (x : ℝ × ℝ) : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) := (fun _ => 0, fun _ => x)
  have hv₀ : Measurable v₀ := by
    unfold v₀
    exact measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id)
  have hW : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0)) := by
    unfold referenceUV_steinerEdgeWeight
    fun_prop
  have hC := continuous_nativeOrdinaryLabelledPlacementCovariance D g j hL χ ψ d e b w
  exact hW.mul (hC.measurable.comp hv₀).enorm

/-- Once the centre coordinates fix the displacements of the selected
lines, the section of the actual signed density pays all contracted
derivatives, without spending any incoming spatial weight on field
division or trimming. Here the test envelope carries the incoming
vertex weights and the selected-line spatial weights. -/
theorem selectedOrdinaryLabelledPlacement_weightedSection_le_of_displacements
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ {L : ℝ}, 0 < L →
        ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {V : Type} [Fintype V] [LinearOrder V] {q n m : ℕ}
          (A : GaussianOccurrenceFamily V (q+q+n)) (E : Fin n → GeneratorSpace m)
          (a : Finset (Fin (2*m))) (S : Finset (ForestPair V))
          (H : ContractionHistory q S.toList.length)
          (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)),
          let I := Fin S.toList.length
          let Bk := jetKernelOneStepHistoryBlackEmbedding H
          let Wk := jetKernelOneStepHistoryWhiteEmbedding H
          let Wgt (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0)
          let μ := (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 ((c/2)*L/2))
          let k := (∑ h, (d h).length) + (∑ l, (e l).length)
          (∀ h : I, (d (Bk h)).length + (e (Wk h)).length ≤ 4) →
          ∀ (u v : (I → ℝ × ℝ) → Fin q → ℝ × ℝ)
            (_hx : ∀ x h, v x (Wk h) - u x (Bk h) = x h)
            (F : (I → ℝ × ℝ) → ℂ) (M : ENNReal),
          (∀ x, ‖F x‖ₑ ≤ M * ∏ h, Wgt (x h)) →
          (∫⁻ x, ‖F x * referenceUV_markedDensity A id id E
            (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u x) (v x) d e)
            a S H‖ₑ ∂Measure.pi (fun _ : I => μ)) ≤
            (M * ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ n E)‖ₑ) *
              (ENNReal.ofReal (B/r)^S.toList.length *
                ENNReal.ofReal (((384/Real.pi^2)*r)^(q-S.toList.length)) *
                ENNReal.ofReal ((2*r)^k)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ := selectedOrdinaryLabelledPlacement_centralMass_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D c r hz L hL κ hκ hκ' V _ _ q n m A E a S H χ ψ d e I Bk Wk Wgt μ k hd
    u v hx F M hF
  let C (x : I → ℝ × ℝ) :=
    nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u x) (v x) d e
  let ks (h : I) := (d (Bk h)).length + (e (Wk h)).length
  let kr := (∑ h, (d (contractionResidualBlack H h)).length) +
    (∑ l, (e (contractionResidualWhite H l)).length)
  let J := ((384/Real.pi^2)*r)^(q-S.toList.length)
  let U := ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ n E)‖ₑ
  let C₀ (x : ℝ × ℝ) :=
    nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (fun _ => 0) (fun _ => x) d e
  let G (h : I) (x : ℝ × ℝ) := Wgt x * ‖C₀ x (Bk h) (Wk h)‖ₑ
  have hcoord (x : I → ℝ × ℝ) (h : I) :
      C x (Bk h) (Wk h) = C₀ (x h) (Bk h) (Wk h) := by
    have h₁ := nativeOrdinaryOccurrenceJet_contract_units D g hL j
      (χ (Bk h)) (ψ (Wk h)) (u x (Bk h)) (v x (Wk h)) (d (Bk h)) (e (Wk h))
    have h₂ := nativeOrdinaryOccurrenceJet_contract_units D g hL j
      (χ (Bk h)) (ψ (Wk h)) 0 (x h) (d (Bk h)) (e (Wk h))
    change C x (Bk h) (Wk h) = _ at h₁
    change C₀ (x h) (Bk h) (Wk h) = _ at h₂
    rw [h₁, h₂]
    simp only [hx, sub_zero]
  have hG (h : I) : Measurable (G h) :=
    measurable_weightedCentralLine D g j hL χ ψ d e (Bk h) (Wk h) r κ
  have hbound (x : I → ℝ × ℝ) :
      ‖F x * referenceUV_markedDensity A id id E (C x) a S H‖ₑ ≤
        (∏ h, G h (x h)) * (M * (ENNReal.ofReal (J*(2*r)^kr) * U)) := by
    rw [enorm_mul]
    refine (mul_le_mul' (hF x) (enorm_nativeOrdinaryLabelled_markedDensity_le
      D g j hL hz A E a S H χ ψ (u x) (v x) d e)).trans_eq ?_
    change (M * ∏ h, Wgt (x h)) *
        (‖contractionCovarianceProduct (C x) H‖ₑ * ENNReal.ofReal (J*(2*r)^kr) * U) = _
    rw [← ofReal_norm, jetKernelOneStep_history_covariance_prod, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm, G, Finset.prod_mul_distrib]
    have hCprod : (∏ h : I, ‖C x (Bk h) (Wk h)‖ₑ) =
        ∏ h : I, ‖C₀ (x h) (Bk h) (Wk h)‖ₑ := by simp_rw [hcoord]
    change _ * ((∏ h : I, ‖C x (Bk h) (Wk h)‖ₑ) * _ * _) = _
    rw [hCprod]
    exact (show ∀ a b c d e : ENNReal, (a*b)*(c*d*e) = (b*c)*(a*(d*e))
      from fun a b c d e => by ac_rfl) _ _ _ _ _
  let hGprod : Measurable (fun x : I → ℝ × ℝ => ∏ h, G h (x h)) :=
    Finset.measurable_prod _ fun h _ => (hG h).comp (measurable_pi_apply h)
  have hr : 0 < r := by dsimp [r]; positivity
  have hk : k = (∑ h : I, ks h) + kr := labelledHistory_contracted_order H d e
  calc
    _ ≤ ∫⁻ x, (∏ h, G h (x h)) * (M * (ENNReal.ofReal (J*(2*r)^kr) * U))
        ∂Measure.pi (fun _ : I => μ) := lintegral_mono hbound
    _ ≤ (∏ h : I, ENNReal.ofReal (B*r^(ks h)/r)) *
        (M * (ENNReal.ofReal (J*(2*r)^kr) * U)) := by
      rw [lintegral_mul_const _ hGprod, referencePlanar_lintegral_pi_prod μ G hG]
      refine mul_le_mul' (Finset.prod_le_prod fun h _ => ?_) le_rfl
      exact hLine i g j hz hL κ hκ hκ' χ ψ d e (Bk h) (Wk h) (hd h)
        (fun _ _ => 0) (fun x _ => x) (fun x => sub_zero x)
    _ ≤ _ := by
      have hFactor (h : I) : ENNReal.ofReal (B*r^(ks h)/r) =
          ENNReal.ofReal (B/r) * ENNReal.ofReal (r^(ks h)) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B/r)]
        congr 1
        ring
      let K := ∑ h : I, ks h
      let Cline := ENNReal.ofReal (B/r)^S.toList.length
      have hCard : Fintype.card I = S.toList.length := Fintype.card_fin _
      have hprod : (∏ h : I, ENNReal.ofReal (B*r^(ks h)/r)) =
          Cline * ENNReal.ofReal (r^K) := by
        simp_rw [hFactor]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          ← ENNReal.ofReal_prod_of_nonneg (fun h : I => fun _ => pow_nonneg hr.le (ks h)),
          Finset.prod_pow_eq_pow_sum, hCard]
      have hres : ENNReal.ofReal (J*(2*r)^kr) =
          ENNReal.ofReal J * ENNReal.ofReal ((2*r)^kr) :=
        ENNReal.ofReal_mul (by dsimp [J]; positivity)
      have ht : ENNReal.ofReal ((2*r)^k) =
          ENNReal.ofReal ((2*r)^K) * ENNReal.ofReal ((2*r)^kr) := by
        rw [hk, pow_add, ENNReal.ofReal_mul (by positivity)]
      change _ ≤ (M * U) * (Cline * ENNReal.ofReal J * ENNReal.ofReal ((2*r)^k))
      rw [hprod, hres, ht]
      have hp : ENNReal.ofReal (r^K) ≤ ENNReal.ofReal ((2*r)^K) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le (by linarith) _)
      refine (mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl).trans_eq ?_
      exact (show ∀ a b c d e f : ENNReal, (a*b)*(c*(d*e*f)) = (c*f)*(a*d*(b*e))
        from fun a b c d e f => by ac_rfl) _ _ _ _ _ _

end TiltedIsing.Impl.Reference.Packet7R1

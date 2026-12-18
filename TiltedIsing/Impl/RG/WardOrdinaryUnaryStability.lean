-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryPretrimOrderSum
import TiltedIsing.Impl.Reference.PositionTorusUnaryBudget
import TiltedIsing.Impl.Reference.PositionTorusHistoryTelescope
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- A proper unary contraction can be applied to the signed input
difference before pricing the output rows at the incoming radius. -/
theorem selectedWardOrdinaryUnary_pretrimDifference_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels)
        (a A : ℝ), 0 ≤ a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      (∀ l, IsFiniteMeasure (U 0 l).variation) → (∀ l, IsFiniteMeasure (V 0 l).variation) →
      let tor := wardOrdinaryPretrimRow labels (nativePositionShellGeometryT D g j L)
      ∀ l : I 0, ENNReal.ofReal (4/R^2) * (∑' K,
        let u : WardOrdinaryPretrimLabel labels := .inr ⟨0,nativePositionRootedTuple l Fin.elim0,K⟩
        ENNReal.ofReal ((a*Real.sqrt R)^(wardOrdinaryPretrimDegree labels u)*
          R^(ordinaryJetOrder (wardOrdinaryPretrimDirs labels u))) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor U u-tor V u).variation) ≤
        4 * nativeJetMass T κ A R R (labels.directions 0 l) (U 0 l - V 0 l) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hUnary⟩ := selectedPositionTorusProperUnary_engineeringMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R hz L hL T _ _ κ hκ hCap I labels U V a A ha hA hRes hGram hDirs hU hV tor l
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let C (f : ℕ) (dirs : Fin f → List (Fin 2))
      (X Y : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    ENNReal.ofReal ((a*Real.sqrt R)^f*R^(ordinaryJetOrder dirs)) *
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(X-Y).variation
  let G := nativePositionShellGeometryT D g j L
  rw [show (∑' K, let u : WardOrdinaryPretrimLabel labels := .inr ⟨0,nativePositionRootedTuple l Fin.elim0,K⟩
      C (wardOrdinaryPretrimDegree labels u) (wardOrdinaryPretrimDirs labels u) (tor U u) (tor V u)) = _
    from wardOrdinaryPretrim_unarySum_eq labels C G G U V l]
  let X := U 0 l-V 0 l
  letI := hU l
  letI := hV l
  letI : IsFiniteMeasure X.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  let row (K : NativePositionProperUnarySubset (labels.colors 0 l))
      (Y : VectorMeasure ((Fin (labels.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    K.val.coefficient G 0 (fun _ => labels.directions 0 l) (fun v => ⟨0,v⟩)
      (fun _ => Y) (fun _ => 1) 1
  have hRow (K : NativePositionProperUnarySubset (labels.colors 0 l)) :
      row K (U 0 l)-row K (V 0 l) = row K X := by
    have h := K.val.coefficientT_sub_eq_sum D g j hL 0 (fun _ => labels.directions 0 l)
      (fun v : Fin 0 => ⟨0,v⟩) (fun _ => U 0 l) (fun _ => V 0 l) (fun _ => 1) 1
    dsimp only at h
    rw [Fin.sum_univ_one] at h
    simpa only [row, X, G, Fin.eq_zero, ite_true] using h
  change ENNReal.ofReal (4/R^2) * (∑' K, C _ _ (row K (U 0 l)) (row K (V 0 l))) ≤ _
  simp only [C, hRow]
  have h := (hUnary i g j hz hL κ hκ hCap (labels.even 0 l) (labels.colors 0 l)
    (labels.directions 0 l) (hDirs l) X 1 a A ha hA hRes hGram).2
  simp only [one_pow, enorm_one, mul_one] at h
  refine (mul_le_mul' le_rfl h).trans ?_
  have hCost : 16*Γ/A^2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hA)).mpr
    nlinarith
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCost (pow_nonneg hA.le _))))).trans_eq ?_
  simp only [one_mul, nativeJetMass, Fin.val_zero, Nat.add_zero]
  have hW : ENNReal.ofReal (A^labels.degree 0 l*(Real.sqrt R)^labels.degree 0 l*
      R^(ordinaryJetOrder (labels.directions 0 l))) =
      ENNReal.ofReal (A^labels.degree 0 l) * ENNReal.ofReal
        ((Real.sqrt R)^labels.degree 0 l*R^(ordinaryJetOrder (labels.directions 0 l))) := by
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR),
    ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR), hW, ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv]
  let q := ENNReal.ofReal ((Real.sqrt R)^labels.degree 0 l*R^(ordinaryJetOrder (labels.directions 0 l)))
  let J := ∫⁻ (x : (Fin (labels.degree 0 l) ⊕ Fin 0) → ℝ × ℝ),
    referenceUV_torusSteinerWeight (R*T) κ (fun v => R • x v) ∂X.variation
  change (4*(ENNReal.ofReal (R^2))⁻¹)*(J*q*ENNReal.ofReal (A^labels.degree 0 l)) =
    4*(ENNReal.ofReal (A^labels.degree 0 l)*q*(ENNReal.ofReal (R^2))⁻¹*J)
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger

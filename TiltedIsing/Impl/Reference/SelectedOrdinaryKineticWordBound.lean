-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticWord
import all TiltedIsing.Impl.Reference.SelectedOrdinaryKineticPin
import all TiltedIsing.Impl.Reference.SelectedCenteredVacuumBudget
import Mathlib.Tactic

/-! # A degree reserve for the signed ordinary kinetic word -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem ordinaryKinetic_placementCard_le {n : ℕ} (f : Fin (n+1) → ℕ) :
    Nat.card {k : ∀ i, Fin (f i) → Option (Fin 2) // referenceUV_hasUniquePlacementLabels k} ≤
      3^(∑ i, f i) := by
  classical
  let K := ∀ i, Fin (f i) → Option (Fin 2)
  let P := {k : K // referenceUV_hasUniquePlacementLabels k}
  have hc := Nat.card_le_card_of_injective (Subtype.val : P → K) Subtype.val_injective
  refine hc.trans_eq ?_
  simp only [K, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_fun,
    Fintype.card_option, Fintype.card_fin, ← Finset.prod_pow_eq_pow_sum]
  norm_num

/-- Summing the signed histories and their two surviving field slots costs
only an exponential degree reserve. The incoming norms supply one
Steiner moment per block in the undivided outgoing kinetic units. -/
theorem selectedOrdinaryKineticWord_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ A B κ₀ : ℝ, 1 ≤ A ∧ 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) {L : ℝ}, 0 < L →
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let T := (c/2)*L
        ‖nativeStepRatio D g 0‖ ≤ 1/2 → ‖adaptedMode L (0,0)‖ ≤ c →
        (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)), n ∈ irModes c L) →
        ∀ [Fact (0 < T)] {n : ℕ} {f : Fin (n+1) → ℕ}
          (hPos : ∀ i, 0 < f i) (hEven : ∀ i, Even (f i))
          (β : ∀ i, Fin (f i) → Bool × Bool)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (η : ℝ), 0 ≤ η → η ≤ κ₀ →
        ‖nativeOrdinaryKineticWord D g L 0 β U‖ₑ ≤
          (ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal ((n+1).factorial * B^n)) *
            ∏ k, ENNReal.ofReal (A^(f k)) *
              ∫⁻ x, referenceUV_torusSteinerWeight T η x ∂(U k).variation := by
  classical
  obtain ⟨Γ,B,κ₀,hΓ,hB,hκ₀,H⟩ := selectedOrdinaryKineticHistory_integral_le P
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  let A := 12*Γ
  refine ⟨A,B,κ₀,by dsimp [A]; linarith,hB,hκ₀,?_⟩
  intro i g L hL D Q c T hz hp hMode _ n f hPos hEven β U _ η hη hηκ
  let K := {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k}
  let mTot := ∑ l, f l
  let C := ENNReal.ofReal Q.sqrtDisc *
    (∏ k, ∫⁻ x, referenceUV_torusSteinerWeight T η x ∂(U k).variation) * ENNReal.ofReal (B^n)
  let R := (ENNReal.ofReal ((n+1).factorial : ℝ)) * ENNReal.ofReal ((4*Γ)^mTot) * C
  have hplace (k : K) : ‖nativeOrdinaryKineticPlacement D g L 0 β k.val k.property U‖ₑ ≤ R := by
    by_cases hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastBlack
    · let role := referenceUV_torusPlacedRole β k.val
      let m := firstTreeRoleCount role .fastBlack
      let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let pick := nativeCenteredPlacementSlots β k.val k.property hb
      let u (l : Fin m) := pick (.inl l)
      let v (l : Fin m) := pick (.inr (.inl l))
      let w (l : Fin 2) := pick (.inr (.inr l))
      let χ (l : Fin m) := (β (u l).1 (u l).2).1
      let ψ (l : Fin m) := (β (v l).1 (v l).2).1
      let α (l : Fin 2) := β (w l).1 (w l).2
      let ε := (nativeCenteredExteriorPair_uniformSign (nativeCenteredExternalLabels β k.val k.property)).choose
      let Hist := JetKernelOneStepWickHistories F.blackVertex F.whiteVertex
      let capacity (l : Fin (n+1)) := f l - (referenceUV_placedSlots k.val l).card
      have hcap (l : Fin (n+1)) :
          Nat.card {q // Sum.elim F.blackVertex F.whiteVertex q = l} = capacity l :=
        referenceUV_torusPlaced_capacity β k.val hb l
      have hcount : Fintype.card Hist ≤ (n+1).factorial * 4^mTot := by
        have hh := jetKernelOneStep_wick_histories_sum_le_assigned F.blackVertex F.whiteVertex
        simp_rw [hcap] at hh
        rw [← Finset.sum_coe_sort] at hh
        have hcard : Fintype.card Hist ≤ Nat.card (JetKernelOneStepAssignedWickTrees capacity) := by
          simpa only [Hist, JetKernelOneStepWickHistories, Fintype.card_sigma,
            JetKernelOneStepCompatibleHistories, Fintype.card_coe, Finset.card_eq_sum_ones] using hh
        refine hcard.trans ((assigned_count_le_factorial_four capacity).trans ?_)
        rw [Finset.prod_pow_eq_pow_sum]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (Finset.sum_le_sum fun l _ => Nat.sub_le _ _))
      have hm : m ≤ mTot := by
        have h := referenceUV_torusPlaced_sum_capacity β k.val hb
        change (∑ l, capacity l) = 2*m at h
        have hle : (∑ l, capacity l) ≤ mTot := Finset.sum_le_sum fun l _ => Nat.sub_le _ _
        omega
      rw [(nativeOrdinaryKineticPlacement_eq_histories D g hL 0 hMode β k.val k.property hb U).2]
      change ‖(if α 0 = (true,true) ∧ α 1 = (true,false) then ∑ H : Hist,
        ((ε : ℂ) * (F.wickSign * (contractionHistorySign H.2.val : ℂ))) *
          ∫ᵛ y, nativeOrdinaryKineticHistoryTest D g L 0 H.1.val H.2.val pick χ ψ α y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
              (fun l => referenceUV_restoreCoefficient T (U l))] else 0)‖ₑ ≤ R
      split_ifs with hα
      · have hHistory (J : Hist) :
            ‖((ε : ℂ) * (F.wickSign * (contractionHistorySign J.2.val : ℂ))) *
              ∫ᵛ y, nativeOrdinaryKineticHistoryTest D g L 0 J.1.val J.2.val pick χ ψ α y
                ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
                  (fun l => referenceUV_restoreCoefficient T (U l))]‖ₑ ≤
              C * ENNReal.ofReal (Γ^mTot) := by
          obtain ⟨e, he⟩ := F.wickSign_is_unit_sign
          rw [enorm_mul, ← ofReal_norm, norm_mul, norm_mul, he,
            firstTree_unitSign_norm, firstTree_unitSign_norm, firstTree_unitSign_norm,
            mul_one, mul_one, ENNReal.ofReal_one, one_mul]
          have hh := H i g hL hz hp hMode hPos 0 J.1.val J.1.property u v χ ψ J.2 U w α η hη hηκ
          refine hh.trans ?_
          have hPow : ENNReal.ofReal (Γ^(m-n)) ≤ ENNReal.ofReal (Γ^mTot) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hΓ ((Nat.sub_le _ _).trans hm))
          calc
            _ ≤ ((ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal (Γ^mTot)) *
              ∏ l, ∫⁻ x, referenceUV_torusSteinerWeight T η x ∂(U l).variation) *
                 ENNReal.ofReal (B^n) := by gcongr
            _ = _ := by dsimp only [C]; ac_rfl
        calc
          _ ≤ ∑ J : Hist, C * ENNReal.ofReal (Γ^mTot) :=
            (enorm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => hHistory J)
          _ = (Fintype.card Hist : ℝ≥0∞) * (C * ENNReal.ofReal (Γ^mTot)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((n+1).factorial * (4:ℝ)^mTot) *
              (C * ENNReal.ofReal (Γ^mTot)) := by
            apply mul_le_mul' _ le_rfl
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcount)
          _ = R := by
            dsimp only [R]
            rw [mul_pow, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4^mTot),
              ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (n+1).factorial)]
            let F := ENNReal.ofReal ((n+1).factorial : ℝ)
            let P₀ := ENNReal.ofReal ((4:ℝ)^mTot)
            let P₁ := ENNReal.ofReal (Γ^mTot)
            change (F * P₀) * (C * P₁) = (F * (P₀ * P₁)) * C
            ac_rfl
      · simp
    · simp [nativeOrdinaryKineticPlacement, nativeOrdinaryRetainedPair, hb]
  let μ := referenceUV_coefficientProduct (fun l => referenceUV_restoreCoefficient T (U l))
  have hintegrable (k : K) : μ.Integrable (fun y =>
      nativeKineticTestTwo c L (nativeOrdinaryRetainedPair D g L 0 β k.val k.property y)) :=
    by
      by_cases hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastWhite =
          firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastBlack
      · exact (nativeOrdinaryKineticPlacement_eq_histories D g hL 0 hMode β k.val k.property hb U).1
      · simp [nativeOrdinaryRetainedPair, hb]
  have he : nativeOrdinaryKineticWord D g L 0 β U =
      ∑ k : K, nativeOrdinaryKineticPlacement D g L 0 β k.val k.property U := by
    unfold nativeOrdinaryKineticWord
    dsimp only
    simp_rw [nativeOrdinaryKineticCumulant_eq_histories D g L 0 β hEven]
    exact VectorMeasure.integral_finsetSum _ (fun k _ => hintegrable k)
  rw [he]
  calc
    _ ≤ ∑ _ : K, R := (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hplace k)
    _ = (Nat.card K : ℝ≥0∞) * R := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ENNReal.ofReal ((3:ℝ)^mTot) * R := by
      apply mul_le_mul' _ le_rfl
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast ordinaryKinetic_placementCard_le f)
    _ = _ := by
      dsimp only [R, C]
      rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
        Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (n+1).factorial)]
      change _ = _ * (ENNReal.ofReal (A^mTot) * _)
      have hA : ENNReal.ofReal ((3:ℝ)^mTot) * ENNReal.ofReal ((4*Γ)^mTot) =
          ENNReal.ofReal (A^mTot) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
          show (3:ℝ)*(4*Γ) = A by dsimp only [A]; ring]
      rw [← hA]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1

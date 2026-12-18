-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootHistoryMass
import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1

/-- The fully contracted two-root histories retain both source positions
in their weighted variation. The missing translation gains two scale
powers even in the scalar channel. -/
theorem selectedWardTwoRootScalarHistory_weightedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L →
        let T := (packet7InitialRadius D / 2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {n q : ℕ} {f src : Fin (n+2) → ℕ} (keep : Fin 2 → Σ i, Fin (src i))
          (A : GaussianOccurrenceFamily (Fin (n+2)) (q+q+0))
          (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
          (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
          (∀ i l, (dirs i l).length ≤ 2) →
          A.blackVertex = (fun l => (pick (.inl l)).1) →
          A.whiteVertex = (fun l => (pick (.inr (.inl l))).1) →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
          let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
          let row (H : Hist) := factor • wardTwoRootAbsoluteHistoryRow D g j L A
            (Fin.elim0 : Fin 0 → GeneratorSpace 0) ∅ pick χ ψ dirs keep H U
          let Wgt (y : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :=
            referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)
          (∀ H, IsFiniteMeasure (row H).variation) ∧
          (∑' H, ∫⁻ y, Wgt y ∂(row H).variation) ≤
            ((∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation) *
                ENNReal.ofReal (R^2)) *
              ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
                (‖factor‖ₑ * (ENNReal.ofReal (B/R)^(n+1) *
                  ENNReal.ofReal (((384/Real.pi^2)*R)^(q-(n+1))) *
                  ENNReal.ofReal ((2*R)^(∑ k, ordinaryJetOrder (dirs k)))))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ, hHist⟩ := selectedWardTwoRootAbsoluteHistory_weightedMass P
  refine ⟨B, κ₀, hB, hκ, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ₀ hκcap n q f src keep A pick χ ψ dirs hDirs hb hw U _ factor
    Hist row Wgt
  let e := (Equiv.sumCongr (Equiv.refl (Fin q)) (Equiv.sumEmpty (Fin q) (Fin 0))).symm.trans pick
  have hEval (a : Fin q ⊕ Fin q) : (e a).1 = Sum.elim A.blackVertex A.whiteVertex a := by
    cases a with
    | inl a => exact (congrFun hb a).symm
    | inr a => exact (congrFun hw a).symm
  have hCap (i : Fin (n+2)) :
      Nat.card {a : Fin q ⊕ Fin q // Sum.elim A.blackVertex A.whiteVertex a = i} = f i := by
    let e' := e.subtypeEquiv (p := fun a => Sum.elim A.blackVertex A.whiteVertex a = i)
      (q := fun b => b.1 = i) (fun a => by rw [hEval])
    let e'' : {b : Σ k, Fin (f k) // b.1 = i} ≃ Fin (f i) :=
      { toFun := fun a => a.property ▸ a.val.2
        invFun := fun a => ⟨⟨i,a⟩,rfl⟩
        left_inv := by rintro ⟨⟨k,a⟩,h⟩; cases h; rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr (e'.trans e''), Nat.card_fin]
  have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
  rw [funext hCap] at hCard
  have hOrder :
      (∑ l, (dirs (pick (.inl l)).1 (pick (.inl l)).2).length) +
        (∑ l, (dirs (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).length) =
      ∑ l, ordinaryJetOrder (dirs l) := by
    have h := e.sum_comp (fun a : Σ i, Fin (f i) => (dirs a.1 a.2).length)
    rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h
    exact h
  let M := ∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
  let area := ENNReal.ofReal (R^2)
  let cost := ENNReal.ofReal (B/R)^(n+1) * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-(n+1))) *
    ENNReal.ofReal ((2*R)^(∑ k, ordinaryJetOrder (dirs k)))
  have hRow (H : Hist) : IsFiniteMeasure (row H).variation ∧
      (∫⁻ y, Wgt y ∂(row H).variation) ≤ (M*area) * (‖factor‖ₑ * cost) := by
    obtain ⟨hFin, hMass⟩ := hHist i g j hz hrL κ hκ₀ hκcap A
      (Fin.elim0 : Fin 0 → GeneratorSpace 0) ∅ pick χ ψ dirs hDirs hb hw keep (.inr 0) H U
    have hUnit : (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ 0 Fin.elim0) = 1 :=
      nativeCenteredRetainedWord_coord_eq_one 0
    have hLen := wickSpanningTrees_toList_length H.1.val H.1.property
    simp only [hUnit, enorm_one, one_mul, hOrder, hLen] at hMass
    let ν := wardTwoRootAbsoluteHistoryRow D g j L A
      (Fin.elim0 : Fin 0 → GeneratorSpace 0) ∅ pick χ ψ dirs keep H U
    haveI : IsFiniteMeasure ν.variation := hFin
    have hMass' : (∫⁻ y, Wgt y ∂ν.variation) ≤ M * (area * cost) := by
      refine hMass.trans_eq ?_
      dsimp only [M, cost, area, R, T, D]
      simp only [mul_assoc]
    change IsFiniteMeasure (factor • ν).variation ∧ (∫⁻ y, Wgt y ∂(factor • ν).variation) ≤ _
    rw [VectorMeasure.variation_smul]
    refine ⟨inferInstance, ?_⟩
    rw [lintegral_smul_measure, ENNReal.smul_def]
    refine (mul_le_mul' le_rfl hMass').trans_eq ?_
    change ‖factor‖ₑ * (M * (area * cost)) = (M * area) * (‖factor‖ₑ * cost)
    rw [mul_assoc M area, mul_left_comm ‖factor‖ₑ M, mul_left_comm ‖factor‖ₑ area]
  refine ⟨fun H => (hRow H).1, ?_⟩
  calc
    _ ≤ ∑' _ : Hist, (M*area) * (‖factor‖ₑ*cost) := ENNReal.tsum_le_tsum fun H => (hRow H).2
    _ = (M*area) * ((Nat.card Hist : ℝ≥0∞) * (‖factor‖ₑ*cost)) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      rw [mul_left_comm]
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard) le_rfl)

end TiltedIsing.Impl.RG.Weak51.WardMerger

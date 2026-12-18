-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteHistoryMass
import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1

/-- Fully contracted histories can keep the position of the distinguished
source while testing their output against the constant one. Their absolute
scalar masses pay for all ordinary tree translations and for no common
translation of the root. -/
theorem selectedWardAbsoluteScalarHistory_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 0 < L →
        let T := (packet7InitialRadius D / 2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {r q : ℕ} {f src : Fin (r+1) → ℕ} (hRoot : 0 < src 0)
          (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
          (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
          (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
          (∀ i l, (dirs i l).length ≤ 2) →
          A.blackVertex = (fun l => (pick (.inl l)).1) →
          A.whiteVertex = (fun l => (pick (.inr (.inl l))).1) →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
          let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
          let row (H : Hist) := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
            A pick H 0 χ ψ dirs (fun _ : Fin 1 => ⟨0,⟨0,hRoot⟩⟩) (.inr 0) U factor
          (∀ H, IsFiniteMeasure (row H).variation) ∧
          (∑' H, ‖row H Set.univ‖ₑ) ≤
            (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation) *
              ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
                (‖factor‖ₑ * (ENNReal.ofReal (B/R)^r *
                  ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) *
                  ENNReal.ofReal ((2*R)^(∑ k, ordinaryJetOrder (dirs k)))))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ, hHist⟩ := selectedWardAbsoluteHistory_weightedMass P
  refine ⟨B, κ₀, hB, hκ, ?_⟩
  intro i g j D R hz L hL T _ _ κ hκ₀ hκcap r q f src hRoot A pick χ ψ dirs hDirs hb hw U _ factor
    Hist row
  let e := (Equiv.sumCongr (Equiv.refl (Fin q)) (Equiv.sumEmpty (Fin q) (Fin 0))).symm.trans pick
  have hEval (a : Fin q ⊕ Fin q) : (e a).1 = Sum.elim A.blackVertex A.whiteVertex a := by
    cases a with
    | inl a => exact (congrFun hb a).symm
    | inr a => exact (congrFun hw a).symm
  have hCap (i : Fin (r+1)) :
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
  let C := ‖factor‖ₑ * (ENNReal.ofReal (B/R)^r * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) *
    ENNReal.ofReal ((2*R)^(∑ k, ordinaryJetOrder (dirs k))))
  have hRow (H : Hist) : IsFiniteMeasure (row H).variation ∧ ‖row H Set.univ‖ₑ ≤ M*C := by
    obtain ⟨hFin, hMass⟩ := hHist i g j hz L hL κ hκ₀ hκcap A
      (Fin.elim0 : Fin 0 → GeneratorSpace 0) ∅ pick χ ψ
      (fun _ : Fin 1 => ⟨0,⟨0,hRoot⟩⟩) (.inr 0) dirs hDirs hb hw H 0 U
    have hUnit : (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ 0 Fin.elim0) = 1 :=
      nativeCenteredRetainedWord_coord_eq_one 0
    rw [hUnit] at hFin hMass
    simp only [enorm_one, one_mul, hOrder] at hMass
    have hScale : row H = factor • nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
        A pick H 0 χ ψ dirs (fun _ : Fin 1 => ⟨0,⟨0,hRoot⟩⟩) (.inr 0) U 1 :=
      nativePositionPlacedHistoryRow_factor _ _ _ _ _ _ _ _ _ _ _ _
    let ν := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
      A pick H 0 χ ψ dirs (fun _ : Fin 1 => ⟨0,⟨0,hRoot⟩⟩) (.inr 0) U 1
    haveI : IsFiniteMeasure ν.variation := hFin
    rw [hScale]
    have hFin' : IsFiniteMeasure (factor • ν).variation := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    refine ⟨hFin', ?_⟩
    change ‖(factor • ν) Set.univ‖ₑ ≤ M*C
    rw [smul_apply, smul_eq_mul, enorm_mul]
    have hVar : ν.variation Set.univ ≤
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂ν.variation := by
      rw [← lintegral_one]
      exact lintegral_mono (fun y => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ₀ _)
    refine (mul_le_mul' le_rfl ((ν.enorm_measure_le_variation _).trans (hVar.trans hMass))).trans_eq ?_
    dsimp only [C, M, R, T, D]
    ac_rfl
  refine ⟨fun H => (hRow H).1, ?_⟩
  calc
    _ ≤ ∑' _ : Hist, M*C := ENNReal.tsum_le_tsum fun H => (hRow H).2
    _ = M * ((Nat.card Hist : ℝ≥0∞) * C) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard) le_rfl)

end TiltedIsing.Impl.RG.Weak51.WardMerger

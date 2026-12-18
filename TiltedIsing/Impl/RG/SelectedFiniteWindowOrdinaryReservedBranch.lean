-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryBranchBudget
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryGroupedCarryBudget
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedProperUnary

/-! # Ordinary outgoing branch bounds at one fixed degree weight -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- At a guarded outgoing divisor, the same degree weight prices the
incoming table and the outgoing Taylor branches. Proper unary cuts cost
a factor proportional to the inverse squared degree weight. -/
theorem selectedFiniteWindowOrdinaryTrimBranchMass_le_of_reservedInput_and_connectedPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ (Γ κ₀ : ℝ) (C : ℝ≥0∞), 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ) (κ ρ : ℝ) (U : SelectedPlaneWords)
        (e : PlaneInputIndex → ℝ≥0∞) (t : ℝ≥0∞),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius w.D / 2*L
      let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
      let dirs (v : SelectedScalarInputWord) := selectedPlaneDirections ∘ v.2
      let alloc : Fin 0 → Fin 1 := Fin.elim0
      let V (v : SelectedScalarInputWord) := U v.1.val (finiteWindowAllocationDegree alloc 0) v.2
        (fun l => Fin.elim0 ((finiteWindowAllocationSlots alloc).symm ⟨0,l⟩))
      let irr (v : SelectedScalarInputWord) := 3 ≤ v.1.val/2 + ordinaryJetOrder (dirs v)
      let a := ρ * Real.sqrt (‖(1+zAt w g (j+1))⁻¹‖/2)
      let E := ∑' p, e p
      0 < κ → κ ≤ κ₀ → 0 < ρ → 4 * Real.sqrt Γ ≤ ρ →
      ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L → 1 < R*T → ‖(1+zAt w g (j+1))⁻¹‖ ≤ 201/200 →
      (∀ v, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(V v).variation) < ⊤) →
      (∀ v, ¬ irr v → ∃ c, V v = VectorMeasure.dirac 0 c) →
      (∀ r (p : FiniteWindowGroupedCutIndex r), IsFiniteMeasure
        (finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.1 p.2).variation) →
      t * E ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ n : ℕ, finiteWindowGroupedCutMass (r := n+1) w g j κ a R R U Fin.elim0 Fin.elim0 ≤
        ∑' p : Fin (n+2) → PlaneInputIndex, 32 * (t^(n+1) * ∏ k, e (p k))) →
      finiteWindowGroupedOrdinaryTrimBranchMass w g j κ ρ U ≤
        (51/100 : ℝ≥0∞) * (∑' v, nativeJetMass T κ ρ R R (dirs v) (if irr v then V v else 0)) +
          32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
            (ENNReal.ofReal (16*Γ/ρ^2) * (∑' v, nativeJetMass T κ ρ R R (dirs v) (V v)) +
              C * t * E^2) := by
  obtain ⟨Γ,κu,hΓ,hκu,hUnary⟩ := finiteWindowGroupedProperUnaryCutMass_le_of_inputMass P
  obtain ⟨κc,hκc,hCarry⟩ := selectedFiniteWindowGroupedOrdinaryCarry_le_irrelevant_of_atomicContacts P
  obtain ⟨C,hC,hBranch⟩ := finiteWindowGroupedOrdinaryTrimBranchMass_le_of_carry_and_cutPrices
  refine ⟨Γ,min κu κc,C,hΓ,lt_min hκu hκc,hC,?_⟩
  intro i g j L hL N κ ρ U e t w R T ht hrt dirs alloc V irr a E
    hκ hCap hρ hReserve hz hSize hRT hDiv hV hAtom hFin hSmall hConnected
  let : Fact (0 < T) := ht
  let : Fact (0 < R*T) := hrt
  have ha : 0 ≤ a := mul_nonneg hρ.le (Real.sqrt_nonneg _)
  have hRoot : Real.sqrt (‖(1+zAt w g (j+1))⁻¹‖/2) ≤ 3/4 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3/4)]
    linarith
  have haρ : a + ρ/4 ≤ ρ := by
    have h := mul_le_mul_of_nonneg_left hRoot hρ.le
    dsimp only [a]
    linarith
  have hΓρ : Γ ≤ (ρ/4)^2 := by
    have h : Real.sqrt Γ ≤ ρ/4 := by linarith
    exact (Real.sq_sqrt (zero_le_one.trans hΓ)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  have hY := hUnary i g κ a ρ j L hL N hκ.le (hCap.trans (min_le_left _ _)) hz hSize
    ha hρ haρ hΓρ (m := 0) U Fin.elim0 alloc hV
  have hX := hCarry i g j L hL N κ ρ U hκ.le (hCap.trans (min_le_right _ _)) hρ.le
    hz hSize hRT hDiv hV hAtom
  exact hBranch w g j κ ρ hκ hρ.le U _ _ e t hFin hX hY hSmall hConnected

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

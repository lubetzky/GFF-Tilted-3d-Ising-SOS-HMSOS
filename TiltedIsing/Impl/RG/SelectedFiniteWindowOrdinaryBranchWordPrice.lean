-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryReservedBranch
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCutPrice

/-! # The ordinary branch recurrence from the incoming word envelope -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The incoming word envelope prices the connected outgoing branches at
the effective degree weight. One reserve works for the carry, the proper
unary contribution and the quadratic contribution of connected orders. -/
theorem selectedFiniteWindowOrdinaryTrimBranchMass_le_of_wordPrice_and_atomicContacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ (θ Γ κ₀ : ℝ) (C : ℝ≥0∞), 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ) (κ ρ : ℝ) (U : SelectedPlaneWords)
        (M : PlaneInputIndex → ℝ≥0∞),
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
      let E := ∑' p, 2 * envelopeActivity ρ 1 j M p
      0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L → 1 < R*T → ‖(1+zAt w g (j+1))⁻¹‖ ≤ 201/200 →
      (∀ p, M p < ⊤) → (∀ p, torusReceivingWordMass T κ j U p ≤ M p) →
      (∀ v, ¬ irr v → ∃ c, V v = VectorMeasure.dirac 0 c) →
      (∀ r (p : FiniteWindowGroupedCutIndex r), IsFiniteMeasure
        (finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.1 p.2).variation) →
      ENNReal.ofReal θ * E ≤ (2 : ℝ≥0∞)⁻¹ →
      finiteWindowGroupedOrdinaryTrimBranchMass w g j κ ρ U ≤
        (51/100 : ℝ≥0∞) * (∑' v, nativeJetMass T κ ρ R R (dirs v) (if irr v then V v else 0)) +
          32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
            (ENNReal.ofReal (16*Γ/ρ^2) * (∑' v, nativeJetMass T κ ρ R R (dirs v) (V v)) +
              C * ENNReal.ofReal θ * E^2) := by
  obtain ⟨Γu,κu,C,hΓu,hκu,hC,hBranch⟩ :=
    selectedFiniteWindowOrdinaryTrimBranchMass_le_of_reservedInput_and_connectedPrice P
  obtain ⟨θ,Γc,κc,hθ,hΓc,hκc,hConn⟩ := finiteWindowGroupedConnectedCutMass_of_wordPrice P
  refine ⟨θ,max Γu Γc,min κu κc,C,hθ,hΓu.trans (le_max_left ..),lt_min hκu hκc,hC,?_⟩
  intro i g j L hL N κ ρ U M w R T ht hrt dirs alloc V irr E
    hκ hκ₀ hρ hReserve hz hSize hRT hDiv hM hWord hAtom hFin hSmall
  let : Fact (0 < T) := ht
  let : Fact (0 < R*T) := hrt
  let a := ρ * Real.sqrt (‖(1+zAt w g (j+1))⁻¹‖/2)
  have hRoot : Real.sqrt (‖(1+zAt w g (j+1))⁻¹‖/2) ≤ 3/4 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3/4)]
    linarith
  have hReserve' : a + 4*Real.sqrt Γc ≤ ρ := by
    have h := mul_le_mul_of_nonneg_left hRoot hρ.le
    have hc := Real.sqrt_le_sqrt (le_max_right Γu Γc)
    dsimp only [a]
    linarith
  have hReserveU : 4 * Real.sqrt Γu ≤ ρ := by
    have hu := Real.sqrt_le_sqrt (le_max_left Γu Γc)
    linarith [Real.sqrt_nonneg (max Γu Γc)]
  have hV (v : SelectedScalarInputWord) :
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(V v).variation) < ⊤ := by
    let p := finiteWindowAllocatedInputIndex Fin.elim0 alloc 0 v
    exact (hWord p).trans_lt (hM p)
  have hPrice (n : ℕ) := (hConn i g κ a ρ 1 j hκ.le (hκ₀.trans (min_le_right _ _))
    (mul_nonneg hρ.le (Real.sqrt_nonneg _)) hReserve' one_pos M hM hSmall).2
      L hL N n hz hSize (m := 0) (Nat.zero_le 2) U Fin.elim0 Fin.elim0
      (fun h v => hWord (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 h v))
  have h := hBranch i g j L hL N κ ρ U (fun p => 2 * envelopeActivity ρ 1 j M p)
    (ENNReal.ofReal θ) hκ (hκ₀.trans (min_le_left _ _)) hρ hReserveU hz hSize hRT hDiv
    hV hAtom hFin hSmall (by simpa only [one_pow, one_mul, ENNReal.ofReal_one] using hPrice)
  refine h.trans ?_
  gcongr
  exact le_max_left Γu Γc

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

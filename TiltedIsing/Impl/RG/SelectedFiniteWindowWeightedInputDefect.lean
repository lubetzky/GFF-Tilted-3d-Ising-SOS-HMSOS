-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedInputDifference
import TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowRelativeInputEnvelope

/-! # The full same-period pretrim price of a prepared input defect -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- At the outgoing degree weight, one signed input mass bounds the sum
of all same-period pretrim defects. The common word price is obtained
from the two incoming budgets and their weighted signed difference. -/
theorem finiteWindowGroupedOrdinaryCut_differenceSeries_le_of_weightedInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D/2*L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L → 0 ≤ a → 0 < A →
      a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
      ∀ (U V : SelectedPlaneWords) (e Δ : ℝ≥0∞), e ≠ 0 → e < ⊤ → Δ < ⊤ →
        let t := ENNReal.ofReal (2*(2*B/Γ))
        let x Y := ∑' q, envelopeActivity A 1 j (torusReceivingWordMass T κ j Y) q
        t*(6*e) ≤ (2 : ℝ≥0∞)⁻¹ → x U ≤ e → x V ≤ e → x (U-V) ≤ Δ →
        (∑' p : Σ r, FiniteWindowGroupedCutIndex r,
          let K := finiteWindowGroupedCut p.2.1 p.2.2
          let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
          let cut Y := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L) Y p.2
          nativeJetMass T κ a R R (K.directions dirs) (cut U-cut V)) ≤ C*Δ := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := finiteWindowGroupedOrdinaryCut_difference_le_of_wordPrice P
  obtain ⟨K,hK,hPrice⟩ := finiteWindowGroupedOrdinaryCutPrice_counted_of_quarterReserve
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,(1+K)*6,by finiteness,?_⟩
  intro i z κ a A j L hL D T R hκ hκCap hz hside ha hA haA hGram hConn U V e Δ he₀ he hΔ
    t x hSmall hU hV hDiff
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
  let w := envelopeActivity A 1 j (fun _ => 1)
  have hAct (M : PlaneInputIndex → ℝ≥0∞) (q : PlaneInputIndex) :
      envelopeActivity A 1 j M q = w q*M q := by
    rcases q with ⟨f,m,β,c⟩
    simp only [w, envelopeActivity]
    split_ifs <;> simp
  have hActive {r : ℕ} (p : FiniteWindowGroupedCutIndex r) (k : Fin (r+1)) :
      w (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k)) ≠ 0 := by
    have hm : finiteWindowAllocationDegree (Fin.elim0 : Fin 0 → Fin (r+1)) k = 0 :=
      Fintype.card_eq_zero
    dsimp only [w, finiteWindowAllocatedInputIndex, envelopeActivity]
    simp only [hm, (p.1 k).1.property.1, (p.1 k).1.property.2, Nat.zero_le, and_self, ite_true, mul_one]
    refine (ENNReal.ofReal_pos.mpr ?_).ne'
    positivity
  have hx (Y : SelectedPlaneWords) : x Y = ∑' q, w q * torusReceivingWordMass T κ j Y q :=
    tsum_congr (hAct _)
  obtain ⟨M,hMass,hM⟩ := finiteWindow_relativeInputEnvelope_of_weightedMass w
    (torusReceivingWordMass T κ j U) (torusReceivingWordMass T κ j V)
    (torusReceivingWordMass T κ j (U-V)) he₀ he hΔ
    ((hx U).ge.trans hU) ((hx V).ge.trans hV) ((hx (U-V)).ge.trans hDiff)
  let y := ∑' q, envelopeActivity A 1 j M q
  have hy : y ≤ 3*e := (tsum_congr (hAct M)).trans_le hMass
  have h₂ : 2*y ≤ 6*e := (mul_le_mul' le_rfl hy).trans_eq (by rw [← mul_assoc]; norm_num)
  have hSmall' : t*(2*y) ≤ (2 : ℝ≥0∞)⁻¹ := (mul_le_mul' le_rfl h₂).trans hSmall
  let price (p : Σ r, FiniteWindowGroupedCutIndex r) :=
    finiteWindowGroupedRetainedPrice j a B Γ M (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0 p.2.1 p.2.2
  let δ := Δ*e⁻¹
  have hPrice' := hPrice j a A B Γ ha hA hB.le hΓ haA hGram hConn M hSmall'
  calc
    _ ≤ ∑' p : Σ r, FiniteWindowGroupedCutIndex r, δ*((p.1+1 : ℕ)*price p) := by
      refine ENNReal.tsum_le_tsum fun p => ?_
      let h k := hM _ (hActive p.2 k)
      exact (H i z κ a j L hL hκ hκCap hz hside ha p.2 U V M δ
        (fun k => (h k).1) (fun k => (h k).2.1)
        (fun k => (h k).2.2.1) (fun k => (h k).2.2.2)).trans_eq (mul_assoc ..)
    _ ≤ δ*(2*y + K*t*(2*y)^2) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl hPrice'
    _ ≤ δ*((1+K)*(6*e)) := by
      have hSmall₁ : t*(2*y) ≤ 1 := hSmall'.trans (ENNReal.inv_le_one.mpr (by norm_num))
      rw [add_mul, one_mul]
      refine mul_le_mul' le_rfl (add_le_add h₂ ?_)
      rw [pow_two, mul_assoc K, ← mul_assoc t]
      exact mul_le_mul' le_rfl ((mul_le_mul' hSmall₁ h₂).trans_eq (one_mul _))
    _ = _ := by
      calc
        δ*((1+K)*(6*e)) = ((1+K)*6)*(Δ*(e⁻¹*e)) := by dsimp [δ]; ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel he₀ he.ne, mul_one]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

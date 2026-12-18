-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedRetainedPrice

/-! # A common price on the actual untrimmed marked cuts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- At arbitrary ordered source degree, one summable price on allocations and
retained cuts bounds the untrimmed physical rows whenever the incoming words
have the common price. The price is chosen before the period, cutoff and
incoming ratio, and applies to the cutoff-free incoming words at fixed period
as well. -/
theorem packet9MarkedRawCutEnvelope_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      (κ a A δ : ℝ) (M : PlaneInputIndex → ℝ≥0∞) {m : ℕ} (col : Fin m → Fin 3),
      let R := ((2 : ℝ)^j)⁻¹
      let x := ∑' q, packet9MarkedEnvelopeActivity m A δ j M q
      0 ≤ κ → κ ≤ κ₀ → 0 ≤ a → 0 < A → 0 < δ →
      a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
      (∀ q, M q < ⊤) → x < ⊤ → ENNReal.ofReal (2*(B/Γ))*x ≤ (2 : ℝ≥0∞)⁻¹ →
      let I := Σ r : ℕ, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r
      ∃ e : I → ℝ≥0∞, (∑' p, e p) < ⊤ ∧
        ∀ (L : ℝ) (hL : 0 < L) (z : ℂ) (U : SelectedPlaneWords),
          let D := packet7C3SelectedChart P i
          let T := packet7InitialRadius D/2*L
          letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
          letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
          1 ≤ R*L → ‖z‖ ≤ 1/2 →
          (∀ q : PlaneInputIndex, Even q.1 → 0 < q.1 → q.2.1 ≤ m →
            torusReceivingWordMass T κ j U q ≤ M q) →
          ∀ p : I,
            let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
            let keep := finiteWindowAllocationSlots p.2.1
            let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.2.1 k).2
            let ν := K.coefficient (selectedTorusGeometryAtRatio D z j L) 0 dirs keep
              (fun k => U (p.2.2.1 k).1.val (finiteWindowAllocationDegree p.2.1 k)
                (p.2.2.1 k).2 (fun l => col (keep.symm ⟨k,l⟩)))
              (fun _ => 1) ((p.1+1 : ℂ)⁻¹)
            IsFiniteMeasure ν.variation ∧ nativeJetMass T κ a R R (K.directions dirs) ν ≤ e p := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,hCut⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i j κ a A δ M m col R x hκ hκcap ha hA hδ hUnary hGram hConnected hM hx hSmall I
  let e (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M col p.2.1 p.2.2.1 p.2.2.2
  refine ⟨e, packet9MarkedRetainedPrice_series_lt_top j a A B Γ δ
    ha hA hB.le hΓ hδ hUnary hGram hConnected M col hx hSmall, ?_⟩
  intro L hL z U D T hSide hz hWords p K keep dirs ν
  refine hCut i z κ a j L hL hκ hκcap hz hSide ha U M col p.2.1 p.2.2.1
    p.2.2.2 (fun k => hM _) (fun k => hWords _ (p.2.2.1 k).1.property.1
      (p.2.2.1 k).1.property.2 ?_)
  change Fintype.card {l : Fin m // p.2.1 l = k} ≤ m
  simpa only [Fintype.card_fin] using
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
      Fintype.card {l : Fin m // p.2.1 l = k} ≤ Fintype.card (Fin m))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorIterated
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedFullPrice

/-! # A guarded raw cut price for all allocations of up to two marks -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- One price bounds all ordered retained cuts in a sector, before the
period and the ratios. The field-degree reserve pays both the connected
lines and the outgoing field division. The ordinary activity margin
allows the source weight to be chosen at the current depth. -/
theorem selectedFiniteWindowGroupedRawPrice_of_fullDegreeEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (κ ρ : ℝ),
        0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ∀ (M : PlaneInputIndex → ℝ≥0∞) (cap : ℝ≥0∞),
        (∀ p, M p < ⊤) → cap < ⊤ →
        ENNReal.ofReal (2*(B/Γ))*(2*cap) ≤ (2 : ℝ≥0∞)⁻¹ →
        (∑' p, envelopeActivity ρ 0 j M p) < cap →
        (∑' p, envelopeActivity ρ 1 j M p) < ⊤ →
      ∀ {m : ℕ}, m ≤ 2 → ∀ col : Fin m → Fin 3,
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let I := Σ r : ℕ, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r
        let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
        let dirs (p : I) := fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2
        ∃ e : I → ℝ≥0∞, (∑' p, e p) < ⊤ ∧
          ∀ (L : ℝ) (hL : 0 < L) (z ζ : ℂ) (U : SelectedPlaneWords),
            let T := packet7InitialRadius D/2*L
            letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
            letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
            let cut (p : I) := (K p).coefficient (selectedTorusGeometryAtRatio D z j L) 0 (dirs p)
              (finiteWindowAllocationSlots p.2.1)
              (fun k => U (p.2.2.1 k).1.val (finiteWindowAllocationDegree p.2.1 k) (p.2.2.1 k).2
                (fun l => col ((finiteWindowAllocationSlots p.2.1).symm ⟨k,l⟩)))
              (fun _ => 1) ((p.1+1 : ℂ)⁻¹)
            ‖z‖ ≤ 1/2 → 1 ≤ R*L → ‖ζ⁻¹‖ ≤ 9/8 →
            (∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ m →
              torusReceivingWordMass T κ j U p ≤ M p) →
            ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ 3*ρ/4 ∧
            ∀ p, IsFiniteMeasure (cut p).variation ∧
              nativeJetMass T κ (3*ρ/4) R R ((K p).directions (dirs p)) (cut p) ≤ e p := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i j κ ρ hκ hκCap hρ hReserve M cap hM hCap hSmall hOrd hFinite m hm col D R I K dirs
  obtain ⟨δ,hδ,hActivity⟩ :=
    MarkedSuccessor.exists_sourceWeight_of_small_ordinaryPrice ρ hρ.le j M cap hFinite hOrd
  let a := 3*ρ/4
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hΓ₀ := zero_le_one.trans hΓ
  have hSqrt : Real.sqrt Γ ≤ ρ/4 := by linarith [Real.sqrt_nonneg Γ]
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt hΓ₀]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) hSqrt 2
  let e (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M col p.2.1 p.2.2.1 p.2.2.2
  have he : (∑' p, e p) < ⊤ :=
    finiteWindowGroupedRetainedPrice_full_series_lt_top hm j a ρ B Γ δ ha hρ hB.le hΓ hδ
      (by dsimp [a]; linarith) hGram (by dsimp [a]; linarith) M col (hActivity.trans hCap)
      ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hActivity.le)).trans hSmall)
  refine ⟨e,he,?_⟩
  intro L hL z ζ U T cut hz hSize hInv hWord
  refine ⟨MarkedSuccessor.fullDegreePrice_of_smallDisc hρ.le hInv,?_⟩
  intro p
  refine H i z κ a j L hL hκ.le hκCap hz hSize ha U M col p.2.1 p.2.2.1 p.2.2.2
    (fun k => hM _) (fun k => ?_)
  refine hWord _ (p.2.2.1 k).1.property.1 (p.2.2.1 k).1.property.2 ?_
  change finiteWindowAllocationDegree p.2.1 k ≤ m
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (Subtype.val : {l : Fin m // p.2.1 l = k} → Fin m) Subtype.val_injective

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

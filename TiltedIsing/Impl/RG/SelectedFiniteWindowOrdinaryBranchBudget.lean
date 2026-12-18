-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryBranchSplit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedConnectedCutBudget

/-! # Summing the half-scale prices on the ordinary grouped table -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The sharp carry allowance and the proper unary pretrim price combine
with the quadratic connected price on the actual outgoing branch table. -/
theorem finiteWindowGroupedOrdinaryTrimBranchMass_le_of_carry_and_cutPrices :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
        (U : SelectedPlaneWords) (M N : ℝ≥0∞) (e : PlaneInputIndex → ℝ≥0∞) (t : ℝ≥0∞),
        let T := packet7InitialRadius w.D/2*w.L
        let R := ((2 : ℝ)^j)⁻¹
        let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
        let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        let a := ρ * Real.sqrt (‖(1+zAt w g (j+1))⁻¹‖/2)
        let K {r : ℕ} (p : FiniteWindowGroupedCutIndex r) := finiteWindowGroupedCut p.1 p.2
        let ν {r : ℕ} (p : FiniteWindowGroupedCutIndex r) :=
          finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.1 p.2
        let E := ∑' p, e p
        (∀ r (p : FiniteWindowGroupedCutIndex r), IsFiniteMeasure (ν p).variation) →
        (∑' p : FiniteWindowGroupedCutIndex 0, if (K p).pairs = 0 then
          finiteWindowGroupedOrdinaryTrimCutMass w g j κ ρ U p else 0) ≤ (51/100 : ℝ≥0∞) * M →
        (∑' p : FiniteWindowGroupedCutIndex 0, if 0 < (K p).pairs then
          nativeJetMass T κ a R R ((K p).directions (fun k => selectedPlaneDirections ∘ (p.1 k).2))
            (ν p) else 0) ≤ N →
        t * E ≤ (2 : ℝ≥0∞)⁻¹ →
        (∀ n : ℕ, finiteWindowGroupedCutMass (r := n+1) w g j κ a R R U Fin.elim0 Fin.elim0 ≤
          ∑' p : Fin (n+2) → PlaneInputIndex, 32 * (t^(n+1) * ∏ k, e (p k))) →
        finiteWindowGroupedOrdinaryTrimBranchMass w g j κ ρ U ≤
          (51/100 : ℝ≥0∞) * M +
            32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * (N + C * t * E^2) := by
  obtain ⟨C,hC,H⟩ := finiteWindowGroupedConnectedCutSeries_mass_le_of_orderPrice
  refine ⟨C,hC,?_⟩
  intro w g j κ ρ hκ hρ U M N e t T R ht hrt a K ν E hFin hCarry hUnary hSmall hPrice
  let : Fact (0 < T) := ht
  let : Fact (0 < R*T) := hrt
  let L := 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let raw {r : ℕ} (p : FiniteWindowGroupedCutIndex r) :=
    nativeJetMass T κ a R R ((K p).directions (fun k => selectedPlaneDirections ∘ (p.1 k).2)) (ν p)
  let trim {r : ℕ} (p : FiniteWindowGroupedCutIndex r) :=
    finiteWindowGroupedOrdinaryTrimCutMass w g j κ ρ U p
  have hTerm {r : ℕ} (p : FiniteWindowGroupedCutIndex r) : trim p ≤ L * raw p :=
    finiteWindowGroupedOrdinaryTrimCutMass_le_of_weightedPretrim w g j κ ρ hκ hρ U p (hFin r p)
  have hUnary' : (∑' p : FiniteWindowGroupedCutIndex 0,
      if (K p).pairs = 0 then 0 else trim p) ≤ L * N := by
    refine le_trans ?_ (mul_le_mul' le_rfl hUnary)
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    by_cases hp : (K p).pairs = 0
    · simp [hp]
    · simpa only [if_neg hp, if_pos (Nat.pos_of_ne_zero hp)] using hTerm p
  have hConn : (∑' n, ∑' p : FiniteWindowGroupedCutIndex (n+1), raw p) ≤ C * t * E^2 := by
    have h := H (m := 0) (by omega) w g j κ a R U Fin.elim0 e t 1 hSmall
      (fun n alloc => by
        have hAlloc : alloc = Fin.elim0 := Subsingleton.elim _ _
        simpa only [hAlloc, one_pow, one_mul] using hPrice n)
    simp only [one_pow, one_mul] at h
    refine le_trans ?_ h
    apply ENNReal.tsum_le_tsum
    intro n
    exact ENNReal.le_tsum (f := fun alloc : Fin 0 → Fin (n+2) =>
      finiteWindowGroupedCutMass w g j κ a R R U Fin.elim0 alloc) Fin.elim0
  have hConn' : (∑' n, ∑' p : FiniteWindowGroupedCutIndex (n+1), trim p) ≤ L * (C * t * E^2) := by
    refine le_trans ?_ (mul_le_mul' le_rfl hConn)
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hTerm
  rw [finiteWindowGroupedOrdinaryTrimBranchMass_eq_parts]
  exact (add_le_add (add_le_add hCarry hUnary') hConn').trans_eq (by
    rw [add_assoc, ← mul_add])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.PositionShellSubsets
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlacedMass
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity

/-! # Weighted retained ordinary words at an independent complex ratio -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoRun

/-- The anchored coefficient of a nonempty retained subset has the
weighted connected-tree price at a prescribed ratio. Every incoming
vertex is ordinary, so all parent displacements are integrated. The
anchor and ordered retained occurrences are those of the original
signed coefficient. -/
theorem stagedOrdinaryRetainedSubset_anchoredVariation_le_atPrescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let R := stagedScale j
      letI : Fact (0 < packet7InitialRadius w.D / 2 * L) :=
        ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      ‖z‖ ≤ 1/2 → 1 ≤ R*L → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r : ℕ} (tt : Fin (r+1) → StagedTerm w) (root : Fin (r+1))
        (K : NativePositionRetainedSubset (fun k => (tt k).f) (fun k => (tt k).β))
        (orderFactor : ℂ),
      let dirs (k : Fin (r+1)) := (tt k).dirs
      let M (k : Fin (r+1)) := stagedAnchoredVariation w κ R (stagedScale_pos j) (tt k).kernel
      let U := K.coefficient (selectedTorusGeometryAtRatio w.D z j L) root dirs
        (Fin.elim0 : Fin 0 → Σ k : Fin (r+1), Fin 0) (fun k => (tt k).kernel) (fun _ => 1) orderFactor
      let d (l : Fin K.pairs) := let a := K.pick (.inl l); dirs a.1 a.2
      let e (l : Fin K.pairs) := let a := K.pick (.inr (.inl l)); dirs a.1 a.2
      let cap (k : Fin (r+1)) := (tt k).f - (K.slots k).card
      (∀ k, M k < ⊤) →
      stagedAnchoredVariation w κ R (stagedScale_pos j) U ≤ (∏ k, M k) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees cap) : ℝ≥0∞) *
          (‖orderFactor * (r.factorial : ℂ)⁻¹‖ₑ * (ENNReal.ofReal (B/R)^r *
            ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r)) *
            ENNReal.ofReal ((2*R)^((∑ h, (d h).length) + ∑ h, (e h).length))))) := by
  classical
  obtain ⟨B,κ₀,hB,hκ₀,hRow⟩ := selectedPositionTorusPlacedHistory_weightedMass_atRatio P
  refine ⟨B,κ₀,hB,hκ₀,?_⟩
  intro i z j L hL N w R hz hSide κ hκ hκcap r tt root K orderFactor dirs M U d e cap hFin
  let T := (packet7InitialRadius w.D/2)*L
  let hT : Fact (0 < (packet7InitialRadius w.D/2)*L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
  let : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) hT.out⟩
  let : Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i)/2)*L)) :=
    ⟨mul_pos (stagedScale_pos j) hT.out⟩
  let (k : Fin (r+1)) : IsFiniteMeasure (tt k).kernel.variation := (tt k).finite_variation
  let A := K.occurrences
  let χ (l : Fin K.pairs) := ((tt (K.pick (.inl l)).1).β (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := ((tt (K.pick (.inr (.inl l))).1).β (K.pick (.inr (.inl l))).2).1
  let factor := orderFactor * (r.factorial : ℂ)⁻¹
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let row (h : Hist) := nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio w.D z j L)
    A K.pick h root χ ψ dirs Fin.elim0 (.inl ⟨0,K.degree_pos⟩) (fun k => (tt k).kernel) factor
  let weight (u : Pos K.degree 0) := referenceUV_torusSteinerWeight (R*T) κ (fun l => R • u l)
  let C := ‖factor‖ₑ * (ENNReal.ofReal (B/R)^r *
    ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r)) *
    ENNReal.ofReal ((2*R)^((∑ h, (d h).length) + ∑ h, (e h).length)))
  have hCapacity (k : Fin (r+1)) :
      Nat.card {v : Fin K.pairs ⊕ Fin K.pairs // Sum.elim A.blackVertex A.whiteVertex v = k} = cap k := by
    let placement := Classical.choice (centeredProjected_placement_exists K.slots)
    change _ = (tt k).f - (K.slots k).card
    rw [← placement.property.2]
    exact referenceUV_torusPlaced_capacity (fun i => (tt i).β) placement.val K.balanced k
  have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
  rw [funext hCapacity] at hCard
  have hU : U = ∑ h : Hist, row h := by
    simp only [U, NativePositionRetainedSubset.coefficient, one_pow, Finset.prod_const_one, mul_one,
      row, A, χ, ψ, factor]
    rfl
  have hEach (h : Hist) : (∫⁻ u, weight u ∂(row h).variation) ≤ (∏ k, M k) * C := by
    exact hRow i z j hz hL hSide κ hκ hκcap A K.pick rfl rfl h root χ ψ dirs
      (fun k => (tt k).dirs_len) Fin.elim0 (.inl ⟨0,K.degree_pos⟩)
      (fun k => (tt k).kernel) factor hFin
  change (∫⁻ u, weight u ∂U.variation) ≤ _
  rw [hU]
  refine (referenceUV_weightedVariation_finsetSum_le Finset.univ row weight).trans ?_
  calc
    _ ≤ ∑ _ : Hist, (∏ k, M k) * C := Finset.sum_le_sum fun h _ => hEach h
    _ = (∏ k, M k) * ((Fintype.card Hist : ℝ≥0∞) * C) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ac_rfl
    _ ≤ _ := by
      rw [← Nat.card_eq_fintype_card]
      exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard) le_rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

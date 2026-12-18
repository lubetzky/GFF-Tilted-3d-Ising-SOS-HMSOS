-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryRetained
import TiltedIsing.Impl.RG.FiniteWindowStagedMixedEngineering
import all TiltedIsing.Impl.Reference.PositionTorusTupleMass

/-! # Engineering mass of the connected ordinary retained subsets -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoRun

/-- The connected retained words of an ordinary tuple have summable
field-degree prices at the incoming scale. The only ratio in their
covariance is the prescribed one. The price restores the ordinary volume
only in the input weights and does not acquire the physical torus area. -/
theorem stagedOrdinaryRetainedTuple_weightedMass_le_atPrescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ Γ : ℝ, 0 < B ∧ 0 < κ₀ ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let R := stagedScale j
      letI : Fact (0 < packet7InitialRadius w.D / 2 * L) :=
        ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      ‖z‖ ≤ 1/2 → 1 ≤ R*L → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ a A : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
      ∀ {r : ℕ}, 0 < r → ∀ (tt : Fin (r+1) → StagedTerm w) (root : Fin (r+1))
        (orderFactor : ℂ),
      let dirs (k : Fin (r+1)) := (tt k).dirs
      let M (k : Fin (r+1)) := stagedAnchoredVariation w κ R (stagedScale_pos j) (tt k).kernel
      let ν (K : NativePositionRetainedSubset (fun k => (tt k).f) (fun k => (tt k).β)) :=
        K.coefficient (selectedTorusGeometryAtRatio w.D z j L) root dirs
          (Fin.elim0 : Fin 0 → Σ k : Fin (r+1), Fin 0) (fun k => (tt k).kernel) (fun _ => 1) orderFactor
      (∀ k, M k < ⊤) →
      (∑' K, ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
        stagedAnchoredVariation w κ R (stagedScale_pos j) (ν K)) ≤
      (∏ k, M k) * (‖orderFactor * (r.factorial : ℂ)⁻¹‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ k, (tt k).f) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
        ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r * A^(∑ k, (tt k).f)) := by
  classical
  obtain ⟨B,κ₀,hB,hκ₀,hPrice⟩ := stagedOrdinaryRetainedSubset_anchoredVariation_le_atPrescribedRatio P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16*G)
  refine ⟨B,κ₀,Γ,hB,hκ₀,le_max_left _ _,?_⟩
  intro i z j L hL N w R hz hSide κ hκ hκcap a A ha hReserve r hr tt root orderFactor dirs M ν hFin
  let factor := orderFactor * (r.factorial : ℂ)⁻¹
  let E := ‖factor‖ₑ * ENNReal.ofReal
    ((Real.sqrt R)^(∑ k, (tt k).f) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  let price (K : NativePositionRetainedSubset (fun k => (tt k).f) (fun k => (tt k).β)) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
      stagedAnchoredVariation w κ R (stagedScale_pos j) (ν K)
  apply positionSubsetSum_le_of_treeBound hr (16*B) Γ a A (by positivity) (le_max_left _ _)
    ha hReserve price ((∏ k, M k) * E)
  intro K
  by_cases hq : r ≤ K.pairs
  · have hVolume := hPrice i z j L hL N hz hSide κ hκ hκcap tt root K orderFactor hFin
    have h := stagedMixedRetainedSubset_engineeringMass_le K (p := r) le_rfl hq dirs
      (fun k => (tt k).dirs_len) a B G R Γ ha hB (by dsimp [G]; positivity) (stagedScale_pos j)
      (le_max_right _ _) (∏ k, M k)
      (stagedAnchoredVariation w κ R (stagedScale_pos j) (ν K)) factor
    have hEq : (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(K.pairs-r)) *
        ENNReal.ofReal ((2*R)^((∑ l : Fin K.pairs, (dirs (K.pick (.inl l)).1 (K.pick (.inl l)).2).length) +
          ∑ l : Fin K.pairs, (dirs (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).length))) =
      ENNReal.ofReal ((B/R)^r * (G*R)^(K.pairs-r) *
        (2*R)^((∑ l : Fin K.pairs, (dirs (K.pick (.inl l)).1 (K.pick (.inl l)).2).length) +
          ∑ l : Fin K.pairs, (dirs (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).length)) := by
      have hR := stagedScale_pos j
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    have hVolume' : stagedAnchoredVariation w κ R (stagedScale_pos j) (ν K) ≤ _ := hVolume
    rw [hEq] at hVolume'
    simpa only [price, E, Nat.sub_self, pow_zero, mul_one] using h hVolume'
  · let Hist := JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex
    letI : IsEmpty Hist := ⟨fun H => by
      have hLength : H.1.val.toList.length = r :=
        wickSpanningTrees_toList_length H.1.val H.1.property
      have hPairs := contractionHistory_le H.2.val
      omega⟩
    have hZero : ν K = 0 := by
      unfold ν NativePositionRetainedSubset.coefficient
      simp
    simp [price, hZero, stagedAnchoredVariation]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

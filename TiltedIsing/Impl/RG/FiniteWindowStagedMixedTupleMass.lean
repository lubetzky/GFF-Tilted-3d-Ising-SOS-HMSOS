-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedEngineering
import all TiltedIsing.Impl.Reference.PositionTorusTupleMass

/-! # The weighted sum over retained subsets of a mixed tuple -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- The outgoing weighted coefficient sum on a selected chart. One
ordinary translation charge is assigned to each of the (p) ordinary
vertices. The connected tree count uses every vertex, including the
fixed input directions. -/
theorem stagedMixedRetainedTuple_weightedMass_le_atPrescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ Γ ≤ 16 * (768 / Real.pi ^ 2) ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (ζ : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        let R := ((2 : ℝ)^j)⁻¹
        ‖ζ‖ ≤ 1 / 2 → 1 ≤ R * L →
        ∀ (a A : ℝ), 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        ∀ {r p : ℕ}, 0 < r → ∀ (tt : Fin (r + 1) → StagedTerm w)
          (root : Fin (r + 1)) (o : Fin p ↪ {v : Fin (r + 1) // v ≠ root})
          (factor : ℂ),
          let β (k : Fin (r+1)) := (tt k).β
          let dirs (k : Fin (r+1)) := (tt k).dirs
          let o' := o.trans (Function.Embedding.subtype _)
          let ν (K : NativePositionRetainedSubset (fun i => (tt i).f) β) :=
            stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o' K factor
          (∑' K, ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            (ν K).variation Set.univ) ≤
              (∏ i, (tt i).kernel.variation Set.univ) * (‖factor‖ₑ * ENNReal.ofReal
                ((Real.sqrt R)^(∑ k, (tt k).f) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*p) *
                  ((384 / Real.pi^2) / B)^(r-p))) *
              ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r * A^(∑ k, (tt k).f)) := by
  classical
  obtain ⟨B, hB, hPrice⟩ := stagedMixedRetainedCoefficient_variation_le_atPrescribedRatio P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16*G)
  have hΓUpper : Γ ≤ 16 * (768 / Real.pi ^ 2) := by
    have hπ : Real.pi ^ 2 ≤ 10 := by
      have := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    refine max_le ?_ ?_
    · rw [show (16 : ℝ) * (768 / Real.pi ^ 2) = 12288 / Real.pi ^ 2 by ring,
        le_div_iff₀ (by positivity : 0 < Real.pi ^ 2)]
      linarith
    · dsimp only [G]
      gcongr
      norm_num
  refine ⟨B, Γ, hB, le_max_left _ _, hΓUpper, ?_⟩
  intro i ζ j L hL N w R hz hs a A ha hReserve r p hr tt root o factor β dirs o' ν
  have hp : p ≤ r := by
    have h := Fintype.card_le_of_injective o o.injective
    have hc : Fintype.card {v : Fin (r+1) // v ≠ root} = r := by
      rw [Fintype.card_subtype_compl (fun v => v = root), Fintype.card_subtype_eq, Fintype.card_fin]
      omega
    simpa only [hc, Fintype.card_fin] using h
  let M := ∏ i, (tt i).kernel.variation Set.univ
  let E := ‖factor‖ₑ * ENNReal.ofReal
    ((Real.sqrt R)^(∑ k, (tt k).f) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*p) *
      (G / B)^(r-p))
  let price (K : NativePositionRetainedSubset (fun i => (tt i).f) β) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
      (ν K).variation Set.univ
  apply positionSubsetSum_le_of_treeBound hr (16*B) Γ a A (by positivity) (le_max_left _ _) ha hReserve
    price (M * E)
  intro K
  by_cases hq : r ≤ K.pairs
  · exact stagedMixedRetainedSubset_engineeringMass_le K hp hq dirs (fun i => (tt i).dirs_len)
      a B G R Γ ha hB (by dsimp [G]; positivity) (by dsimp [R]; positivity)
      (le_max_right _ _) M ((ν K).variation Set.univ) factor (hPrice i ζ j L hL N hz hs tt root o K factor)
  · let Hist := JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex
    letI : IsEmpty Hist := ⟨fun H => by
      have hLength : H.1.val.toList.length = r :=
        wickSpanningTrees_toList_length H.1.val H.1.property
      have hPairs := contractionHistory_le H.2.val
      omega⟩
    have hz' : ν K = 0 := by
      change (∑ h : Hist, stagedMixedRetainedHistoryRow_atPrescribedRatio w ζ j tt o' K h factor) = 0
      simp
    simp [price, hz']

/-- The prescribed-ratio variation bound specialized to the selected finite-window ratio. -/
theorem stagedMixedRetainedTuple_weightedMass_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ Γ ≤ 16 * (768 / Real.pi ^ 2) ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        let R := ((2 : ℝ)^j)⁻¹
        ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ R * L →
        ∀ (a A : ℝ), 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        ∀ {r p : ℕ}, 0 < r → ∀ (tt : Fin (r + 1) → StagedTerm w)
          (root : Fin (r + 1)) (o : Fin p ↪ {v : Fin (r + 1) // v ≠ root})
          (factor : ℂ),
          let β (k : Fin (r+1)) := (tt k).β
          let dirs (k : Fin (r+1)) := (tt k).dirs
          let o' := o.trans (Function.Embedding.subtype _)
          let ν (K : NativePositionRetainedSubset (fun i => (tt i).f) β) :=
            stagedMixedRetainedCoefficient w g j tt o' K factor
          (∑' K, ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            (ν K).variation Set.univ) ≤
              (∏ i, (tt i).kernel.variation Set.univ) * (‖factor‖ₑ * ENNReal.ofReal
                ((Real.sqrt R)^(∑ k, (tt k).f) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*p) *
                  ((384 / Real.pi^2) / B)^(r-p))) *
              ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r * A^(∑ k, (tt k).f)) := by
  obtain ⟨B, Γ, hB, hΓ, hΓmax, hPrescribed⟩ := stagedMixedRetainedTuple_weightedMass_le_atPrescribedRatio P
  refine ⟨B, Γ, hB, hΓ, hΓmax, ?_⟩
  intro i g j L hL N w R hz hs a A ha hReserve r p hr tt root o factor
  exact hPrescribed i (zAt w g j) j L hL N hz hs a A ha hReserve hr tt root o factor

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlacedMass
public import TiltedIsing.Impl.Reference.PositionTorusSubsetEngineering
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv

/-! # Retained-subset engineering budget at the finite window's ratio -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann TwoBlock

/-- The signed retained-subset coefficient at a supplied incoming ratio
satisfies the engineering budget for the actual torus shell. Both unary
and connected contractions use this estimate before trimming. -/
theorem selectedFiniteWindowSubset_engineeringMass_of_inputMass_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := (packet7InitialRadius D / 2) * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ k, Fin (f k) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) →
        ∀ (keep : Fin m → Σ k, Fin (src k))
          (U : ∀ k, VM (f k) (src k)) (factor : ℂ) (a : ℝ), 0 ≤ a →
        let M k := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(U k).variation
        let ν := K.coefficient (selectedTorusGeometryAtRatio D z j L)
          root dirs keep U (fun _ => 1) factor
        let C := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
            R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees
            (fun k => f k - (K.slots k).card)) : ℝ≥0∞) *
            ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))
        (∀ k, 0 < f k) → (∀ k, M k < ⊤) →
        IsFiniteMeasure ν.variation ∧
        ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂ν.variation) ≤
            (∏ k, M k) * C := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hPlaced⟩ := selectedPositionTorusPlacedHistory_weightedMass_atRatio P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16*G)
  refine ⟨16*B, Γ, κ₀, by positivity, le_max_left _ _, hκ₀, ?_⟩
  intro i z κ j L hL D R T hκ hc hz hside r m f src β K root dirs hDirs keep U factor a ha
    M ν C hf hFin
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let W (x : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) :=
    referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l)
  let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
  let d (l : Fin K.pairs) := dirs (K.pick (.inl l)).1 (K.pick (.inl l)).2
  let e (l : Fin K.pairs) := dirs (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2
  let F := factor * (r.factorial : ℂ)⁻¹
  let row (H : Hist) := nativePositionPlacedHistoryRow
    (selectedTorusGeometryAtRatio D z j L) A K.pick H root χ ψ dirs keep
    (.inl ⟨0,K.degree_pos⟩) U F
  let cost := ‖F‖ₑ * (ENNReal.ofReal (B/R)^r *
    ENNReal.ofReal ((G*R)^(K.pairs-r)) *
    ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)))
  letI (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin (src k)) := ⟨.inl ⟨0,hf k⟩⟩
  letI : Nonempty (Fin K.degree ⊕ Fin m) := ⟨.inl ⟨0,K.degree_pos⟩⟩
  letI (k : Fin (r+1)) : IsFiniteMeasure (U k).variation := by
    have hw (x : Pos (f k) (src k)) : 1 ≤
        referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) :=
      referenceUV_torusSteinerWeight_one_le (R*T) κ hκ _
    have hle : (∫⁻ _ : Pos (f k) (src k), (1 : ℝ≥0∞) ∂(U k).variation) ≤ M k :=
      lintegral_mono hw
    exact ⟨by simpa only [lintegral_const, one_mul] using hle.trans_lt (hFin k)⟩
  have hν : ν = ∑ H : Hist, row H := by
    unfold ν NativePositionRetainedSubset.coefficient
    simp only [one_pow, Finset.prod_const_one, mul_one, row, A, χ, ψ, F]
    rfl
  have hRow (H : Hist) :
      (∫⁻ x, W x ∂(row H).variation) ≤ (∏ k, M k) * cost := by
    simpa only [row, d, e, ordinaryJetOrder, G, F, cost, W, R, T, D, M] using
      hPlaced i z j hz hL hside κ hκ hc A K.pick rfl rfl H root χ ψ dirs
        hDirs keep (.inl ⟨0,K.degree_pos⟩) U F hFin
  have hn (k : Fin (r+1)) : M k ≠ ⊤ := (hFin k).ne
  have hCost : cost ≠ ⊤ := by unfold cost; finiteness
  have hRowFinite (H : Hist) : IsFiniteMeasure (row H).variation := ⟨by
    calc
      _ = ∫⁻ _ : Pos K.degree m, (1 : ℝ≥0∞) ∂(row H).variation := by simp
      _ ≤ ∫⁻ x, W x ∂(row H).variation := lintegral_mono fun x =>
        referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (fun l => R • x l)
      _ < ⊤ := (hRow H).trans_lt (lt_top_iff_ne_top.mpr
        (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun k _ => hn k) hCost))⟩
  refine ⟨?_, ?_⟩
  · rw [hν]
    letI (H : Hist) := hRowFinite H
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
  by_cases hq : r ≤ K.pairs
  · have hCapacity (k : Fin (r+1)) :
        Nat.card {v : Fin K.pairs ⊕ Fin K.pairs //
          Sum.elim A.blackVertex A.whiteVertex v = k} = f k - (K.slots k).card := by
      let p := Classical.choice (centeredProjected_placement_exists K.slots)
      rw [← p.property.2]
      exact referenceUV_torusPlaced_capacity β p.val K.balanced k
    have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
    rw [funext hCapacity] at hCard
    have hMass :
        (∫⁻ x, W x ∂ν.variation) ≤ (∏ k, M k) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees
            (fun k => f k - (K.slots k).card)) : ℝ≥0∞) *
            (‖F‖ₑ * ENNReal.ofReal (B/R)^r *
              ENNReal.ofReal ((G*R)^(K.pairs-r)) *
              ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)))) := by
      rw [hν]
      refine (referenceUV_weightedVariation_finsetSum_le Finset.univ row W).trans ?_
      calc
        _ ≤ ∑ H : Hist, (∏ k, M k) * cost := Finset.sum_le_sum fun H _ => hRow H
        _ = (∏ k, M k) * ((Fintype.card Hist : ℝ≥0∞) * cost) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          ac_rfl
        _ ≤ _ := by
          rw [← Nat.card_eq_fintype_card]
          unfold cost
          rw [show ‖F‖ₑ * (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(K.pairs-r)) *
              ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e))) =
            ‖F‖ₑ * ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(K.pairs-r)) *
              ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)) by ac_rfl]
          exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard) le_rfl)
    simpa only [W, C, F, mul_assoc] using K.engineeringMass_le_of_historyMass hq dirs hDirs a B G R Γ ha
      hB.le (by dsimp [G]; positivity) hR (le_max_right _ _) (∏ k, M k) _ F hMass
  · let : IsEmpty Hist := ⟨fun H => by
      have hLength : H.1.val.toList.length = r :=
        wickSpanningTrees_toList_length H.1.val H.1.property
      have hPairs : H.1.val.toList.length ≤ K.pairs := contractionHistory_le H.2.val
      omega⟩
    rw [hν]
    simp

/-- The signed retained-subset coefficient at the moving incoming ratio
satisfies the engineering budget for the actual torus shell. Both unary
and connected contractions use this estimate before trimming. -/
theorem selectedFiniteWindowSubset_engineeringMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := (packet7InitialRadius D / 2) * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ k, Fin (f k) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) →
        ∀ (keep : Fin m → Σ k, Fin (src k))
          (U : ∀ k, VM (f k) (src k)) (factor : ℂ) (a : ℝ), 0 ≤ a →
        let M k := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(U k).variation
        let ν := K.coefficient (selectedTorusGeometryAtRatio D (zAt w g j) j L)
          root dirs keep U (fun _ => 1) factor
        let C := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
            R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees
            (fun k => f k - (K.slots k).card)) : ℝ≥0∞) *
            ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))
        (∀ k, 0 < f k) → (∀ k, M k < ⊤) →
        IsFiniteMeasure ν.variation ∧
        ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂ν.variation) ≤
            (∏ k, M k) * C := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := selectedFiniteWindowSubset_engineeringMass_of_inputMass_atRatio P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i g κ j L hL N D w R T hκ hc hz hside
  exact H i (zAt w g j) κ j L hL hκ hc hz hside

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

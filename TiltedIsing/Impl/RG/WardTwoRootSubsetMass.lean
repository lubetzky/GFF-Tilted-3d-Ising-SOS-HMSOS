-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootHistoryMass
public import TiltedIsing.Impl.RG.WardTwoRootSubsetReadout
public import TiltedIsing.Impl.Reference.PositionTorusSubsetEngineering
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1 TwoBlock

/-- The mixed coefficient retains the cut-line gain after summing its
assigned Wick histories and charging the remaining exterior degree. -/
theorem selectedWardTwoRootSubset_engineeringMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 1000*B ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 1 ≤ R*L →
      let T := (packet7InitialRadius D / 2) * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {n m : ℕ} {f src : Fin (n+2) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (n+2) → ℂ) (a : ℝ), 0 ≤ a →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let factor := (n.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let row := wardTwoRootSubsetCoefficient D g j L K dirs keepSource U inputScale
        IsFiniteMeasure row.variation ∧
          ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l) ∂row.variation) ≤
          ((∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation) *
            ENNReal.ofReal (R^2)) *
            (‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
              R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*(n+1)))) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
              ENNReal.ofReal (a^K.degree * B^(n+1) * Γ^(K.pairs-(n+1)))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hHistory⟩ := selectedWardTwoRootAbsoluteHistory_weightedMass P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (max (16*G) (1000 * (16*B)))
  refine ⟨16*B, Γ, κ₀, by positivity, le_max_left _ _,
    (le_max_right _ _).trans (le_max_right _ _), hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap n m f src β K dirs hDirs
    keepSource inputScale a ha U _ factor row
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  have hR : 0 < R := by dsimp only [R]; positivity
  by_cases hPairs : n+1 ≤ K.pairs
  · let e (l : Fin K.degree) : GeneratorSpace K.degree := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u : Finset (Fin (2*K.degree)) := Finset.univ.image (@nativeCenteredRetainedGenerator K.degree)
    have hUnit : (monomialBasis K.degree).coord u (ExteriorAlgebra.ιMulti ℂ K.degree e) = 1 := by
      simpa only [u, e] using nativeCenteredRetainedWord_coord_eq_one K.degree
    let χ (h : Fin K.pairs) := (β (K.pick (.inl h)).1 (K.pick (.inl h)).2).1
    let ψ (h : Fin K.pairs) := (β (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2).1
    let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
    let e₁ (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
    let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
    let ν₀ (H : Hist) := wardTwoRootAbsoluteHistoryRow D g j L A e u K.pick χ ψ dirs keepSource H U
    let ν (H : Hist) := factor • ν₀ H
    let Wout (z : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) :=
      referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)
    let base := ∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
    let mass := base * ENNReal.ofReal (R^2)
    let cost := ‖factor‖ₑ * ENNReal.ofReal (B/R)^(n+1) * ENNReal.ofReal ((G*R)^(K.pairs-(n+1))) *
      ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e₁))
    have hEach (H : Hist) : IsFiniteMeasure (ν H).variation ∧
        (∫⁻ z, Wout z ∂(ν H).variation) ≤ mass * cost := by
      obtain ⟨hFin, hMass⟩ := hHistory i g j hz hrL κ hκ hcap A e u K.pick χ ψ dirs hDirs
        rfl rfl keepSource anchor H U
      have hLen := wickSpanningTrees_toList_length H.1.val H.1.property
      simp only [hUnit, enorm_one, one_mul, hLen] at hMass
      change IsFiniteMeasure ((factor • ν₀ H).variation) ∧ _
      rw [VectorMeasure.variation_smul]
      refine ⟨?_, ?_⟩
      · haveI : IsFiniteMeasure (ν₀ H).variation := hFin
        constructor
        rw [Measure.smul_apply, ENNReal.smul_def]
        exact ENNReal.mul_lt_top (enorm_lt_top (x := factor)) (measure_lt_top _ _)
      · rw [lintegral_smul_measure, ENNReal.smul_def]
        refine (mul_le_mul' le_rfl hMass).trans_eq ?_
        change ‖factor‖ₑ * (base * (ENNReal.ofReal (R^2) * ENNReal.ofReal (B/R)^(n+1) *
          ENNReal.ofReal ((G*R)^(K.pairs-(n+1))) *
          ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e₁)))) = mass * cost
        dsimp only [mass, cost]
        simp only [mul_assoc]
        rw [mul_left_comm ‖factor‖ₑ base, mul_left_comm ‖factor‖ₑ (ENNReal.ofReal (R^2))]
    have hCapacity (l : Fin (n+2)) :
        Nat.card {v : Fin K.pairs ⊕ Fin K.pairs //
          Sum.elim A.blackVertex A.whiteVertex v = l} = f l-(K.slots l).card := by
      let p := Classical.choice (centeredProjected_placement_exists K.slots)
      rw [← p.property.2]
      exact referenceUV_torusPlaced_capacity β p.val K.balanced l
    have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
    rw [funext hCapacity] at hCard
    have hVar (H : Hist) : IsFiniteMeasure (ν H).variation := (hEach H).1
    change IsFiniteMeasure (∑ H : Hist, ν H).variation ∧
      ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
        (∫⁻ z, Wout z ∂(∑ H : Hist, ν H).variation) ≤ _
    refine ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _), ?_⟩
    refine K.engineeringMass_le_of_historyMass hPairs dirs hDirs a B G R Γ ha hB.le
      (by dsimp only [G]; positivity) hR ((le_max_left _ _).trans (le_max_right _ _)) mass _ factor ?_
    refine (referenceUV_weightedVariation_finsetSum_le Finset.univ ν Wout).trans ?_
    calc
      _ ≤ ∑ _ : Hist, mass * cost := Finset.sum_le_sum fun H _ => (hEach H).2
      _ = mass * ((Fintype.card Hist : ℝ≥0∞) * cost) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ac_rfl
      _ ≤ _ := by
        unfold Hist
        rw [← Nat.card_eq_fintype_card]
        exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard) (by simpa only [cost, mul_assoc] using (le_rfl : cost ≤ cost)))
  · letI : IsEmpty Hist := ⟨fun H => by
      have hLength : H.1.val.toList.length = n+1 :=
        wickSpanningTrees_toList_length H.1.val H.1.property
      have hPairs' : H.1.val.toList.length ≤ K.pairs := contractionHistory_le H.2.val
      omega⟩
    have hZero : row = 0 := by
      unfold row wardTwoRootSubsetCoefficient
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
    simp only [hZero, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, zero_le, and_true]
    infer_instance

end TiltedIsing.Impl.RG.Weak51.WardMerger

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedFirstSuccessorNeutral
public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
import Mathlib.Tactic

/-! # Flavour neutrality of the untrimmed one-source rows of the first shell

The untrimmed one-source rows of the first shell step from the combined plane seed (the carried
sector-one rows and the Wick coefficients with the marked vertex at the root) are flavour neutral
or zero.  This is item (i) of `Packet7W4MarkedAnalyticData`.  The proof is that of
`selectedMarkedFirstSuccessor_rowsNeutral_uniform` (the neutrality invariant of
`planeRowsNeutral_shellCoefficients`) applied before the Taylor trim. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped BigOperators ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- A plane family of finite mass at `s = r = 1` has a finite Steiner integral on every row. -/
private theorem markedPlaneFamilyMass_integral_lt_top {I : Type*} {m : ℕ} (f : I → ℕ) (κ ρ : ℝ)
    (hρ : 0 < ρ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (h : nativeJetPlaneFamilyMass f κ ρ 1 1 dirs U < ⊤) (l : I) :
    (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ) ^ 0)⁻¹ • x) ∂(U l).variation) < ⊤ := by
  have hRow := (ENNReal.le_tsum (f := fun n =>
    ENNReal.ofReal (ρ ^ (f n) * (Real.sqrt 1) ^ (f n) *
      (1 : ℝ) ^ (ordinaryJetOrder (dirs n) + m) / (1 : ℝ) ^ 2) *
    ∫⁻ x, referencePlanar_steinerWeight κ ((1 : ℝ) • x) ∂(U n).variation) l).trans_lt h
  have hp : ENNReal.ofReal (ρ ^ (f l) * (Real.sqrt 1) ^ (f l) *
      (1 : ℝ) ^ (ordinaryJetOrder (dirs l) + m) / (1 : ℝ) ^ 2) ≠ 0 := by
    refine (ENNReal.ofReal_pos.mpr ?_).ne'
    simp only [Real.sqrt_one, one_pow, mul_one, div_one]
    positivity
  have hfin : (∫⁻ x, referencePlanar_steinerWeight κ ((1 : ℝ) • x) ∂(U l).variation) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop => by
      rw [htop, ENNReal.mul_top hp] at hRow
      exact lt_irrefl _ hRow
  simpa using hfin

/-- The derivative lists of the combined base have length at most two (they are empty). -/
private theorem combinedBase_directions_length (G : AdaptedInfraredCutoffData) (n : Fin 2)
    (l : (Packet7W1SelectedCombinedBase G 1).1 n)
    (k : Fin ((Packet7W1SelectedCombinedBase G 1).2.degree n l)) :
    ((Packet7W1SelectedCombinedBase G 1).2.directions n l k).length ≤ 2 := by
  revert l k
  refine Fin.cases ?_ (fun j => ?_) n
  · intro l k
    exact Nat.zero_le 2
  · have hj : j = 0 := Fin.eq_zero j
    subst hj
    intro l k
    exact Nat.zero_le 2

/-- **Flavour neutrality of the untrimmed one-source rows of the first shell.**  For every chart of
the member and every coupling in a disc common to all charts, each untrimmed one-source carry or
Wick row of the first shell step from the combined plane seed has flavour neutral colours or
vanishes. -/
theorem selectedMarkedUntrimmedRows_neutral_uniform
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ ℓ, PlaneFlavourNeutral (packet7C3SelectedChart P i)
          (nativePositionMarkedUntrimmedColors
            (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2 ℓ) ∨
        nativePositionMarkedUntrimmedRows
          (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2
          (packet7C3SelectedChart P i) g 0
          (packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g 1
            (packet7W4OrdinaryZeroWords P i g)) ℓ = 0 := by
  classical
  obtain ⟨d₀, C, κ₀, hd₀, hC, hκ₀, H⟩ :=
    selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits P 1 le_rfl
  obtain ⟨κ₁, hκ₁, Hint⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  obtain ⟨κM, dM, hκM, hdM, HM⟩ :=
    packet7W1SelectedCombinedPlaneSeed_sectorOne_planeMass_lt_top P 1 le_rfl
  obtain ⟨r, hr, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  have hκ : 0 < min (min κ₀ κ₁) κM := lt_min (lt_min hκ₀ hκ₁) hκM
  refine ⟨min (min d₀ r) dM, lt_min (lt_min hd₀ hr) hdM, fun i g hg => ?_⟩
  have hgd : ‖g‖ < d₀ := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgr : g ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hgM : ‖g‖ ≤ dM := (hg.trans_le (min_le_right _ _)).le
  have hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 2 := by
    rw [nativeStepRatio_zero_eq]
    exact (hratio i g hgr).trans (by norm_num)
  obtain ⟨U, V, hpin, _, _, hmassP, _⟩ :=
    H i g hgd (min (min κ₀ κ₁) κM) hκ
      ((min_le_left _ _).trans (min_le_left _ _))
  have hV0 : V 0 = selectedOrdinaryUVSeedWords P i g 0 := hpin.1
  have hOrdMass : nativeJetPlaneFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
      (min (min κ₀ κ₁) κM) 1 1 1 (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
      (selectedOrdinaryUVSeedWords P i g 0) < ⊤ := by
    rw [← hV0]
    exact hmassP.trans_lt ENNReal.ofReal_lt_top
  have hMarkMass := HM i g hgM (min (min κ₀ κ₁) κM) (min_le_right _ _)
    (packet7W4OrdinaryZeroWords P i g)
  let G := packet7C3SelectedChart P i
  let seed := packet7W1SelectedCombinedPlaneSeed G g 1 (packet7W4OrdinaryZeroWords P i g)
  have hfin : ∀ m (l : (Packet7W1SelectedCombinedBase G 1).1 m),
      IsFiniteMeasure (seed m l).variation := fun _ _ => complexMeasure_isFiniteMeasure_variation _
  have hU : PlaneRowsNeutral G (Packet7W1SelectedCombinedBase G 1).2 seed :=
    packet7W1SelectedCombinedPlaneSeed_planeRowsNeutral G g _
      (selectedOrdinaryUVSeedWords_planeRowsNeutral P i g)
  have hwin : ∀ n (l : (Packet7W1SelectedCombinedBase G 1).1 n),
      (∫⁻ y, referencePlanar_steinerWeight (min (min κ₀ κ₁) κM) (((2 : ℝ) ^ 0)⁻¹ • y)
        ∂(seed n l).variation) < ⊤ := by
    intro n
    refine Fin.cases ?_ (fun k => ?_) n
    · intro l
      exact markedPlaneFamilyMass_integral_lt_top
        (nativePositionOrdinaryTrackSeedLabels.2.degree 0) _ 1 one_pos
        (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0) hOrdMass l
    · have hk : k = 0 := Fin.eq_zero k
      subst hk
      intro l
      exact markedPlaneFamilyMass_integral_lt_top
        ((Packet7W1SelectedCombinedBase G 1).2.degree 1) _ 1 one_pos
        ((Packet7W1SelectedCombinedBase G 1).2.directions 1) (seed 1) hMarkMass l
  have hint : ∀ (m : Fin 2) (r : ℕ) (p : NativePositionShellTuple
      (Packet7W1SelectedCombinedBase G 1).1 m r)
      (K : NativePositionRetainedSubset
        (fun i => (Packet7W1SelectedCombinedBase G 1).2.degree _ (p i))
        (fun i => (Packet7W1SelectedCombinedBase G 1).2.colors _ (p i))),
      (∀ i, PlaneFlavourNeutral G ((Packet7W1SelectedCombinedBase G 1).2.colors _ (p i))) →
      ¬ PlaneFlavourNeutral G K.colors →
        PlaneHistoryMass G g 0 K 0
          (fun i => (Packet7W1SelectedCombinedBase G 1).2.directions _ (p i))
          (fun i => seed _ (p i))
          ((if m = 0 then ((r + 1 : ℕ) : ℂ)⁻¹ else 1) * (r.factorial : ℂ)⁻¹ *
            ∏ i, planeShellWickInputScale (nativeDivisor G g 0) m i ^
              ((Packet7W1SelectedCombinedBase G 1).2.degree _ (p i) / 2)) :=
    fun m r p K _ _ => by
      have : ∀ k, IsFiniteMeasure
          ((fun k => seed _ (p k)) k).variation := fun _ => hfin _ _
      exact Hint i g 0 hz (min (min κ₀ κ₁) κM) hκ.le
        ((min_le_left _ _).trans (min_le_right _ _)) K 0 _
        (fun v l => combinedBase_directions_length G _ (p v) l)
        (fun k => ⟨.inl ⟨0, (Packet7W1SelectedCombinedBase G 1).2.positive _ (p k)⟩⟩) _ _
        (fun k => hwin _ (p k))
  intro ℓ
  rcases ℓ with l | ⟨⟨r, p⟩, ⟨K, hK⟩⟩
  · rcases hU 1 l with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      exact smul_eq_zero_of_right
        ((nativeDivisor G g 0)⁻¹ ^ ((Packet7W1SelectedCombinedBase G 1).2.degree 1 l / 2)) h
  · by_cases hKn : PlaneFlavourNeutral G K.colors
    · exact Or.inl hKn
    · refine Or.inr ?_
      by_cases hall : ∀ i, PlaneFlavourNeutral G
          ((Packet7W1SelectedCombinedBase G 1).2.colors _ (p i))
      · exact K.coefficient_eq_zero_of_not_neutral G g 0 hz 0 _ _ _ _ _ hall hKn
          (hint 1 r p K hall hKn)
      · obtain ⟨k, hk⟩ := not_forall.mp hall
        exact K.coefficient_eq_zero_of_exists_zero G g 0 0 _ _ _ _ _ k
          ((hU _ (p k)).resolve_left hk)

end TiltedIsing.Impl.Reference.Packet7R1

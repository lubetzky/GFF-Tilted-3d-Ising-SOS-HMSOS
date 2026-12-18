-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4UniformFirstShell
public import TiltedIsing.Impl.Reference.W4MarkedFlavorNeutral
public import TiltedIsing.Impl.Reference.W4MarkedPlaneMassUniform
public import TiltedIsing.Impl.Reference.W4SectorZeroRows
import Mathlib.Tactic

/-! # Flavour neutrality of the rows of the first plane successor of the combined seed

The sector-one rows of the combined plane seed (the calibrated marked UV rows) are flavour neutral
or zero: the contact has the neutral pair colours and a positive-order word with nonzero chirality
charge has vanishing marked UV order (`markedUVOrders_succ_eq_zero_of_chirality`).  With the
neutrality of the ordinary seed words and the finite masses of both sectors, the plane shell step
with the contacts of the marked signed-sum identity preserves the invariant, by
`planeRowsNeutral_shellCoefficients`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped BigOperators ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- The calibrated marked UV rows of sector one are flavour neutral or zero. -/
theorem selectedMarkedUVPositionSeed_sectorOne_rowsNeutral
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (l : MarkedUVPositionIndex 1) :
    PlaneFlavourNeutral G ((markedUVPositionLabels G w).colors 1 l) ∨
      selectedMarkedUVPositionSeed G g w 1 l = 0 := by
  cases l with
  | inl u => exact Or.inl (planeFlavourNeutral_localPairColors G (decide (w = 1)))
  | inr q =>
    by_cases hβ : PlaneFlavourNeutral G q.2.2
    · exact Or.inl hβ
    · refine Or.inr ?_
      obtain ⟨ω, hω⟩ := exists_chirality_ne_zero_of_not_planeFlavourNeutral G q.2.2 hβ
      rw [selectedMarkedUVPositionSeed_word]
      unfold nativeUVMarkedMeasure
      dsimp only
      rw [markedUVOrders_succ_eq_zero_of_chirality G w q.1.val q.1.property q.2.2 q.2.1 ω hω,
        smul_zero]
      rfl

/-- The combined plane seed is flavour neutral or zero, from the neutrality of its ordinary rows. -/
theorem packet7W1SelectedCombinedPlaneSeed_planeRowsNeutral
    (G : AdaptedInfraredCutoffData) (g : ℂ)
    (seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hseed : PlaneRowsNeutral G nativePositionOrdinaryTrackSeedLabels.2 seedP) :
    PlaneRowsNeutral G (Packet7W1SelectedCombinedBase G 1).2
      (packet7W1SelectedCombinedPlaneSeed G g 1 seedP) := by
  intro m
  refine Fin.cases ?_ (fun k => ?_) m
  · intro l
    exact hseed 0 l
  · have hk : k = 0 := Fin.eq_zero k
    subst hk
    intro l
    exact selectedMarkedUVPositionSeed_sectorOne_rowsNeutral G g 1 l

/-- A plane family of finite mass at `s = r = 1` has a finite Steiner integral on every row. -/
private theorem planeFamilyMass_integral_lt_top {I : Type*} {m : ℕ} (f : I → ℕ) (κ ρ : ℝ)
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
private theorem combined_directions_length (G : AdaptedInfraredCutoffData) (n : Fin 2)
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

/-- **Flavour neutrality of the rows of the first plane successor of the combined seed.**  For
every chart of the member and every coupling in a disc common to all charts, the rows of one plane
shell step from the combined seed (the ordinary zero words and the calibrated marked rows), with
the contacts of the marked signed-sum identity, are flavour neutral or zero in both sectors. -/
theorem selectedMarkedFirstSuccessor_rowsNeutral_uniform
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      PlaneRowsNeutral (packet7C3SelectedChart P i)
        (nativePositionShellWordLabels
          (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2
          nativePositionLocalWordLabels)
        (nativePositionShellRowsP (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2
          nativePositionLocalWordLabels (packet7C3SelectedChart P i) g 0
          (packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g 1
            (packet7W4OrdinaryZeroWords P i g))
          (Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
            (nativePositionPrescribedContacts (packet7C3SelectedChart P i) g 1 1 0)
            (fun _ _ => 0))) := by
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
  -- the combined seed rows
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
      exact planeFamilyMass_integral_lt_top
        (nativePositionOrdinaryTrackSeedLabels.2.degree 0) _ 1 one_pos
        (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0) hOrdMass l
    · have hk : k = 0 := Fin.eq_zero k
      subst hk
      intro l
      exact planeFamilyMass_integral_lt_top
        ((Packet7W1SelectedCombinedBase G 1).2.degree 1) _ 1 one_pos
        ((Packet7W1SelectedCombinedBase G 1).2.directions 1) (seed 1) hMarkMass l
  have hloc : PlaneRowsNeutral G nativePositionLocalWordLabels
      (nativePositionContactAtoms nativePositionLocalWordLabels
        (Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
          (nativePositionPrescribedContacts G g 1 1 0) (fun _ _ => 0))) := by
    intro m
    refine Fin.cases ?_ (fun k => ?_) m
    · exact planeRowsNeutral_prescribedContacts G g 1 1 0
    · have hk : k = 0 := Fin.eq_zero k
      subst hk
      intro l
      refine Or.inr ?_
      exact VectorMeasure.dirac_zero
  exact planeRowsNeutral_shellCoefficients (Packet7W1SelectedCombinedBase G 1).2
    nativePositionLocalWordLabels G g 0 hz nativePositionTrimGeometryP
    (nativeDivisor G g 0) ((packet7C3NativeOrdinaryHistory G g).normalization 0) seed _
    (hfin := hfin) hU hloc
    (fun m r p K _ _ => by
      have : ∀ k, IsFiniteMeasure
          ((fun k => seed _ (p k)) k).variation := fun _ => hfin _ _
      exact Hint i g 0 hz (min (min κ₀ κ₁) κM) hκ.le
        ((min_le_left _ _).trans (min_le_right _ _)) K 0 _
        (fun v l => combined_directions_length G _ (p v) l)
        (fun k => ⟨.inl ⟨0, (Packet7W1SelectedCombinedBase G 1).2.positive _ (p k)⟩⟩) _ _
        (fun k => hwin _ (p k)))

end TiltedIsing.Impl.Reference.Packet7R1

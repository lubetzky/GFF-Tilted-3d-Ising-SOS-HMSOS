-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
public import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
public import TiltedIsing.Impl.Reference.PlaneContactsNeutral
public import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
public import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
import Mathlib.Tactic

/-! # Flavour neutrality of the rows of the first plane successor

The seed words of the physical depth-zero seed are flavour neutral or zero: the two kinetic words
have the colours `(c, true)` and `(c, false)`, and an ordinary word whose colours are not flavour
neutral has nonzero chirality charge at some chirality, so that the selected orders of positive order
vanish on it.  The plane shell step then preserves the invariant. -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3

/-- The flavour charge of a plane colour is, up to sign, the chirality charge of the colour at the
chirality that the chart orientation assigns to the flavour. -/
theorem planeColourCharge_eq_chirality (G : AdaptedInfraredCutoffData) (c : Bool × Bool)
    (w : Fin 2) :
    planeColourCharge G c w =
      -(if c.1 = (if 0 < (referenceLatticeAdaptedMatrix G).det then decide (w = 0)
          else !decide (w = 0)) then (if c.2 then (1 : ℤ) else -1) else 0) := by
  obtain ⟨a, b⟩ := c
  unfold planeColourCharge labelOfColour packet7C3SeedJetLabel referenceLatticeOrientedFlavor
    referenceLatticeFlavorSwap referenceFlavorCharge jetKernelOneStepFlavorCharge
    infraredLabelFlavor jetBlackLabel jetWhiteLabel
  by_cases h : 0 < (referenceLatticeAdaptedMatrix G).det <;>
    fin_cases w <;> cases a <;> cases b <;> simp [h]

/-- A colour word with vanishing chirality charge in both chiralities is flavour neutral. -/
theorem planeFlavourNeutral_of_chirality (G : AdaptedInfraredCutoffData) {f : ℕ}
    (β : Fin f → Bool × Bool)
    (h : ∀ ω : Bool, (∑ k, if (β k).1 = ω then (if (β k).2 then (1 : ℤ) else -1) else 0) = 0) :
    PlaneFlavourNeutral G β := by
  have hw : ∀ w : Fin 2, (∑ x, planeColourCharge G (β x)) w = 0 := fun w => by
    rw [Finset.sum_apply]
    simp_rw [planeColourCharge_eq_chirality G _ w]
    rw [Finset.sum_neg_distrib, h, neg_zero]
  exact funext hw

/-- A colour word that is not flavour neutral has nonzero chirality charge in some chirality. -/
theorem exists_chirality_ne_zero_of_not_planeFlavourNeutral (G : AdaptedInfraredCutoffData)
    {f : ℕ} (β : Fin f → Bool × Bool) (h : ¬ PlaneFlavourNeutral G β) :
    ∃ ω : Bool, (∑ k, if (β k).1 = ω then (if (β k).2 then (1 : ℤ) else -1) else 0) ≠ 0 := by
  by_contra hno
  push Not at hno
  exact h (planeFlavourNeutral_of_chirality G β hno)

/-- The two kinetic colours of the incoming words are flavour neutral. -/
theorem planeFlavourNeutral_kineticColors (G : AdaptedInfraredCutoffData) (w : ℤˣ) :
    PlaneFlavourNeutral G (nativeCenteredZeroColors (.inr w)) := by
  unfold PlaneFlavourNeutral
  change ∑ x : Fin 2, referenceFlavorCharge (labelOfColour G (decide (w = 1), decide (x = 0))) = 0
  rw [Fin.sum_univ_two]
  have h := planeColourCharge_true_add_false G (decide (w = 1))
  unfold planeColourCharge at h
  simpa using h

section Physical

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- The rows of the physical depth-zero seed are flavour neutral or zero. -/
theorem selectedOrdinaryUVSeedWords_planeRowsNeutral
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) :
    PlaneRowsNeutral (packet7C3SelectedChart P i) nativePositionOrdinaryTrackSeedLabels.2
      (selectedOrdinaryUVSeedWords P i g) := by
  intro m
  refine Fin.cases ?_ (fun k e => PEmpty.elim e) m
  intro l
  rcases l with ⟨⟨f, hf⟩, r, β⟩ | w
  · by_cases hβ : PlaneFlavourNeutral (packet7C3SelectedChart P i) β
    · exact Or.inl hβ
    · refine Or.inr ?_
      obtain ⟨ω, hω⟩ := exists_chirality_ne_zero_of_not_planeFlavourNeutral _ β hβ
      show _ • selectedOrdinaryUVOrders P i f hf.1 β (r + 1) = 0
      rw [selectedOrdinaryUVOrders_succ_eq_zero_of_chirality P i f hf.1 β r ω hω, smul_zero]
  · exact Or.inl (planeFlavourNeutral_kineticColors _ w)

/-- The selected zeroth native ratio is the zeroth step ratio. -/
theorem nativeStepRatio_zero_eq (G : AdaptedInfraredCutoffData) (g : ℂ) :
    nativeStepRatio G g 0 = packet7C3SelectedNativeRatios G g 0 := by
  rw [packet7C3SelectedNativeRatios_zero]
  unfold nativeStepRatio
  rw [gmt20NativePotential]

/-- The rows of the first plane successor of the physical seed are flavour neutral or zero (F2),
on a coupling disc depending on the chart (the disc is uniform over the charts of a member in
`selectedOrdinaryUVFirstSuccessor_rowsNeutral_uniform`).  The finite variation of the seed rows is automatic (every complex measure has
finite variation) and the finite mass of the placed history densities is
`selectedPositionPlaneRetainedSubset_historyMass_of_inputMass`, fed by the seed mass bound of
`selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits`. -/
theorem selectedOrdinaryUVFirstSuccessor_rowsNeutral
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    ∃ d : ℝ, 0 < d ∧ ∀ g : ℂ, ‖g‖ < d → ∀ l,
      PlaneFlavourNeutral (packet7C3SelectedChart P i)
        ((nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels 1).2.colors 0 l) ∨
      selectedOrdinaryUVFirstSuccessor P i g 0 l = 0 := by
  classical
  obtain ⟨d₀, C, κ₀, hd₀, hC, hκ₀, H⟩ := selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits P 1 le_rfl
  obtain ⟨κ₁, hκ₁, Hint⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  obtain ⟨r, hr, hratio⟩ := packet7W4_selectedInitialRatio_le_on_disc (packet7C3SelectedChart P i)
  refine ⟨min d₀ r, lt_min hd₀ hr, fun g hg => ?_⟩
  have hgd : ‖g‖ < d₀ := hg.trans_le (min_le_left _ _)
  have hgr : g ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hg.trans_le (min_le_right _ _)
  have hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 2 := by
    rw [nativeStepRatio_zero_eq]
    exact (hratio g hgr).trans (by norm_num)
  obtain ⟨U, V, hpin, _, _, hmassP, _⟩ :=
    H i g hgd (min κ₀ κ₁) (lt_min hκ₀ hκ₁) (min_le_left _ _)
  have hV0 : V 0 = selectedOrdinaryUVSeedWords P i g 0 := by
    exact hpin.1
  have hκ : 0 < min κ₀ κ₁ := lt_min hκ₀ hκ₁
  have hfin : ∀ m (l : nativePositionOrdinaryTrackSeedLabels.1 m),
      IsFiniteMeasure (selectedOrdinaryUVSeedWords P i g m l).variation :=
    fun _ _ => complexMeasure_isFiniteMeasure_variation _
  have hU := selectedOrdinaryUVSeedWords_planeRowsNeutral P i g
  have hmass : nativePositionPlaneIrrelevantMass nativePositionOrdinaryTrackSeedLabels.2
      (min κ₀ κ₁) 1 1 0 (selectedOrdinaryUVSeedWords P i g) +
      nativePositionPlaneRelevantMass nativePositionOrdinaryTrackSeedLabels.2
        (min κ₀ κ₁) 1 1 0 (selectedOrdinaryUVSeedWords P i g) < ⊤ := by
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    have h : nativeJetPlaneFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
        (min κ₀ κ₁) 1 1 1 (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0) < ⊤ := by
      rw [← hV0]
      exact hmassP.trans_lt ENNReal.ofReal_lt_top
    exact h
  have hwin : ∀ n (l : nativePositionOrdinaryTrackSeedLabels.1 n),
      (∫⁻ y, referencePlanar_steinerWeight (min κ₀ κ₁) (((2 : ℝ)^0)⁻¹ • y)
        ∂(selectedOrdinaryUVSeedWords P i g n l).variation) < ⊤ := by
    intro n
    refine Fin.cases ?_ (fun k e => PEmpty.elim e) n
    intro l
    have := nativePositionPlane_integral_lt_top_of_mass nativePositionOrdinaryTrackSeedLabels.2
      (min κ₀ κ₁) 1 1 one_pos one_pos 0 (selectedOrdinaryUVSeedWords P i g) hmass l
    simpa using this
  have hres := planeRowsNeutral_shellRowsP nativePositionOrdinaryTrackSeedLabels.2
    (packet7C3SelectedChart P i) g 1 0 hz (selectedOrdinaryUVSeedWords P i g) (hfin := hfin) hU
    (fun m r p K _ _ => by
      haveI : ∀ k, IsFiniteMeasure
          ((fun k => selectedOrdinaryUVSeedWords P i g _ (p k)) k).variation :=
        fun _ => complexMeasure_isFiniteMeasure_variation _
      exact Hint i g 0 hz (min κ₀ κ₁) hκ.le (min_le_right _ _) K 0 _
        (fun _ _ => by exact Nat.zero_le 2)
        (fun k => ⟨.inl ⟨0, nativePositionOrdinaryTrackSeedLabels.2.positive _ (p k)⟩⟩) _ _
        (fun k => hwin _ (p k)))
  intro l
  exact hres 0 l

end Physical

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryContactLocal
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryRowMass
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryLocalSum
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryColourGlueSectors
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.RouteBReferenceJointHistoryGuards
import TiltedIsing.Impl.RG.RouteBReferenceReceivingPlaneFourier
import TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact

/-! # The unary row-sum action

The alternated action of the one-mark plane successor equals the outgoing divisor to the power
`f/2` times the alternated action of the row-sum table of the occurrence rows. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

theorem receiverAlt_sub {f m : ℕ} (α : Fin f → Bool × Bool) (p : Slots f m → Plane)
    (X Y : ReceiverLegs f → (Slots f m → Plane) → ℂ) :
    receiverAlt α p (fun β q => X β q - Y β q) = receiverAlt α p X - receiverAlt α p Y := by
  unfold receiverAlt
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem receiverAlt_zero {f m : ℕ} (α : Fin f → Bool × Bool) (p : Slots f m → Plane) :
    receiverAlt α p (fun _ _ => 0) = 0 := by
  simp [receiverAlt]

/-- Preparing a table with one source mark only rescales the action. -/
theorem preparedUnaryAction_eq {f : ℕ} (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (V : SelectedPlaneWords) (col : Fin 1 → Fin 3) (α : Fin f → Bool × Bool)
    (μ : Slots f 1 → Plane) :
    receiverAction D (prepared D g j V) col α μ =
      (1 + nativeStepRatio D g j)⁻¹ ^ (f / 2) * receiverAction D V col α μ := by
  let a := (1 + nativeStepRatio D g j)⁻¹ ^ (f / 2)
  have hLeaf (β : ReceiverLegs f) (p : Slots f 1 → Plane) :
      receiverLeaf D (prepared D g j V f 1 β col) (selectedPlaneDirections ∘ β) p =
        a * receiverLeaf D (V f 1 β col) (selectedPlaneDirections ∘ β) p := by
    let : IsFiniteMeasure (V f 1 β col).variation :=
      complexMeasure_isFiniteMeasure_variation (V f 1 β col)
    have hK : selectedP180KineticSubtraction D g j f 1 β col = 0 := by
      rcases f with _ | _ | _ | f <;> simp [selectedP180KineticSubtraction, prepared]
    rw [packet9RouteBReference_preparedPlaneLeaf_eq, hK]
    simp [a, receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]
  unfold receiverAction receiverAlt
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_left_comm a]
  apply congrArg ((π.sign : ℂ) * ·)
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  dsimp only
  rw [hLeaf, mul_left_comm]

/-- The alternated action of the one-mark plane successor, in each receiving degree. -/
theorem routeB_unaryAction_core
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ ρ : ℝ) (M : ℕ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ → 1 ≤ M →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/2 →
      ∀ (U V Y' : SelectedPlaneWords) (Yu : ∀ q : SectorWord 1, VM q.1 1) (col : Fin 1 → Fin 3)
        {f : ℕ} (hf : 0 < f) (α : Fin f → Bool × Bool) (μ : Slots f 1 → Plane),
      (∑ a, μ a) = 0 →
      (∀ β : ReceiverLegs f, Y' f 1 β col = Yu ⟨f,β,col⟩) →
      finiteWindowUnarySuccessorPlaneSigned D g j U col Yu →
      RouteBKeptRawCutPriceOne D g j M U →
      RouteBKeptWeightedRawCutMass D g j U 1 →
      RouteBKeptInputActivity κ ρ j M U →
      (∀ β : ReceiverLegs f, (∑' d : SelectedPlaneShape (m := 1) β,
        (selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)).variation univ) < ⊤) →
      (∀ (β : ReceiverLegs f) E, MeasurableSet E →
        HasSum (fun d : SelectedPlaneShape (m := 1) β =>
          selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) E) (V f 1 β col E)) →
      receiverAction D Y' col α μ =
        (1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) * receiverAction D V col α μ := by
  obtain ⟨κC, hκC, HC⟩ := routeB_generatedMarked_hasSum_conservedCuts_of_inputMass P
  obtain ⟨κL, hκL, HL⟩ := routeB_generatedMarked_local_hasSum_conservedCuts_of_inputMass P
  refine ⟨min κC κL, lt_min hκC hκL, ?_⟩
  intro i g j κ ρ M hκ0 hκ hρ hM D hz hz1 U V Y' Yu col f hf α μ hμ hY' hSigned hPrice hW hAct
    hOut hSet
  have hκC' : κ ≤ κC := hκ.trans (min_le_left _ _)
  have hκL' : κ ≤ κL := hκ.trans (min_le_right _ _)
  let G := nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)
  let ζ : ℂ := 1 + nativeStepRatio D g (j+1)
  obtain ⟨κ₁, a, hκ₁, ha, hmass⟩ := hW
  have hW' : RouteBKeptWeightedRawCutMass D g j U 1 := ⟨κ₁, a, hκ₁, ha, hmass⟩
  have hFam := markedRaw_familyMass_lt_top D g j U col κ₁ a (hmass col)
  have hFib := unaryRows_fibreMass D g j U col hz1 hW'
  have hF := unaryRows_hasSum D g j U col f Yu Y' hY' hSigned hFib α μ
  have hF' : HasSum (unaryRowRead D G ζ U col f α μ) (receiverAction D Y' col α μ) := hF
  obtain ⟨a₁, ha₁, hv⟩ := unaryRows_split _ hF'
  have hIn : ∀ n l (β : ReceiverLegs n) (c : Fin l → Fin 3), 0 < n → Even n → l ≤ 0 + 1 →
      (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(U n l β c).variation) < ⊤ :=
    fun n l β c hn he hl => packet9RouteB_jointDegreeSum_spatial_lt_top U κ ρ hρ j M n l hn he
      (hl.trans hM) (hAct l (hl.trans hM)) β c
  -- the leaf-minus-local part
  have hC := HC i g j κ hκ0 hκC' hz (m := 0) hf U V col α μ hμ hIn hOut hSet
  have hC' : HasSum (fun p : {p : MarkedSuccessor.Cut // (MarkedSuccessor.cut p).degree = f} =>
      routeB_allocatedCutRemainder D g j U (markedCutEquiv p.1) col
        (cast (congrArg (fun n => Fin n → Bool × Bool) p.2.symm) α)
        (cast (congrArg (fun n => Slots n 1 → Plane) p.2.symm) μ))
      (receiverAlt α μ (fun β q => receiverLeaf D (V f 1 β col) (selectedPlaneDirections ∘ β) q -
        receiverLocal D (selectedPlaneDirections ∘ β) (V f 1 β col) q)) :=
    ((markedCutEquiv.subtypeEquiv (fun p => Iff.rfl)).hasSum_iff).mpr hC
  have hCut : ∀ p : {p : MarkedSuccessor.Cut // (MarkedSuccessor.cut p).degree = f},
      ∑ b : (MarkedSuccessor.trim p.1).Branch, unaryRowRead D G ζ U col f α μ ⟨.inl ⟨p.1,b⟩, p.2⟩ =
      ζ⁻¹ ^ (f / 2) * routeB_allocatedCutRemainder D g j U (markedCutEquiv p.1) col
        (cast (congrArg (fun n => Fin n → Bool × Bool) p.2.symm) α)
        (cast (congrArg (fun n => Slots n 1 → Plane) p.2.symm) μ) := by
    intro p
    have := marked_rawCut_isFinite D g j U col κ₁ a hκ₁ ha hFam p.1
    exact unaryRows_cut_branches D g j U col p.1 p.2
      (marked_rawCut_secondMoments D g j U col κ₁ a hκ₁ ha hFam p.1) α μ hμ
  have ha₂ : a₁ = ζ⁻¹ ^ (f / 2) * receiverAlt α μ (fun β q =>
      receiverLeaf D (V f 1 β col) (selectedPlaneDirections ∘ β) q -
        receiverLocal D (selectedPlaneDirections ∘ β) (V f 1 β col) q) :=
    ha₁.unique ((hC'.mul_left (ζ⁻¹ ^ (f / 2))).congr_fun fun p => hCut p)
  rw [receiverAlt_sub] at ha₂
  have hA : receiverAction D V col α μ =
      receiverAlt α μ (fun β q => receiverLeaf D (V f 1 β col) (selectedPlaneDirections ∘ β) q) := rfl
  rw [hv, ha₂, hA]
  rcases eq_or_ne f 2 with rfl | hf2
  · have hLoc := HL i g j κ hκ0 hκL' hz (m := 0) hf U V col α μ hμ hIn hSet
    rw [unaryDirac_eq_local D g j M U col hM hPrice α μ hLoc]
    have h22 : (2 : ℕ) / 2 = 1 := rfl
    rw [h22, pow_one]
    ring
  · have hb0 : ∑' l : {l : NativePositionLocalLabel 1 // nativePositionLocalWordLabels.degree 1 l = f},
        unaryRowRead D G ζ U col f α μ ⟨.inr l.1, l.2⟩ = 0 := by
      haveI : IsEmpty {l : NativePositionLocalLabel 1 // nativePositionLocalWordLabels.degree 1 l = f} :=
        ⟨fun l => hf2 (l.2.symm.trans rfl)⟩
      exact tsum_empty
    have hL0 : receiverAlt α μ (fun β q =>
        receiverLocal D (selectedPlaneDirections ∘ β) (V f 1 β col) q) = 0 := by
      have : ∀ (β : ReceiverLegs f) (q : Slots f 1 → Plane),
          receiverLocal D (selectedPlaneDirections ∘ β) (V f 1 β col) q = 0 := by
        intro β q
        simp [receiverLocal, hf2]
      simp only [this]
      exact receiverAlt_zero α μ
    rw [hb0, hL0]
    ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

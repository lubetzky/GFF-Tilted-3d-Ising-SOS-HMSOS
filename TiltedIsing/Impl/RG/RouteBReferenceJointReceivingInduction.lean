-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceJointReceivingStep

/-! # Joint receiving induction from the pinned all-order seed -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- Starting at the actual UV seed, splice the matched ordinary track
into the all-order generated recurrence at one common pair of prices.
The result includes the setwise recurrence, measure-level neutrality
and the ordinary receiver equality through the same source bound. -/
theorem packet9RouteB_jointReceivingState_of_matchedOrdinaryTrack
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ θ > 0, ∃ Γ ≥ 1, ∃ κ₀ > 0,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ ρ C₀ : ℝ) (M : ℕ),
        let D := packet7C3SelectedChart P i
        let act (j n : ℕ) (V : SelectedPlaneWords) := ∑' f,
          ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
            boundedSourceInputActivity M κ ρ 1 j V ⟨f,n,p⟩
        0 ≤ κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ → 0 ≤ C₀ → θ * C₀ < 1/2 →
        (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/9) →
        ∀ (F : RouteBReferenceOrders) (hfin) (c : Fin 3 → Fin 2 → ℂ) (U : State),
        F.PinnedViaUV D →
        (∀ n, 0 < n → n ≤ M → act 0 n (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin)) < ⊤) →
        (∀ f, 2 ≤ f → Even f → ∀ β col,
          prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin) f 0 β col = U 0 f 0 β col) →
        (∀ j, act j 0 (U j) ≤ ENNReal.ofReal C₀) →
        (∀ j (q : SectorWord 0), ¬ PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) → U j q.1 0 q.2.1 q.2.2 = 0) →
        (∀ j, ∃ W₀ : SelectedPlaneWords,
          (∀ f (hf : 0 < f) (β : ReceiverLegs f) col E, MeasurableSet E →
            HasSum (fun d : SelectedPlaneShape (m := 0) β =>
              selectedPlaneOccurrenceRow d D g j (U j) col (.inl ⟨0,hf⟩) E) (W₀ f 0 β col E)) ∧
          ∀ f, 2 ≤ f → Even f → ∀ col (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane), ∑ k, μ k = 0 →
            receiverAction D (U (j+1)) col α μ = receiverAction D (prepared D g (j+1) W₀) col α μ) →
        ∃ T : State, T 0 = packet9RouteBReferencePlaneSeed D g c F hfin ∧
          ∀ j,
            let B := prepared D g j (T j)
            act j 0 B ≤ ENNReal.ofReal C₀ ∧
            (∀ n ≤ M, act j n B < ⊤) ∧
            (∀ f n, 2 ≤ f → Even f → n ≤ M → ∀ β col,
              ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → B f n β col = 0) ∧
            (∀ f, 2 ≤ f → Even f → ∀ β col, B f 0 β col = U j f 0 β col) ∧
            ∃ W : SelectedPlaneWords,
              (∀ n ≤ M, ∀ f (hf : 0 < f) (β : ReceiverLegs f) col,
                (∑' d : SelectedPlaneShape (m := n) β,
                  (selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,hf⟩)).variation Set.univ) < ⊤) ∧
              (∀ n ≤ M, ∀ f (hf : 0 < f) (β : ReceiverLegs f) col E, MeasurableSet E →
                HasSum (fun d : SelectedPlaneShape (m := n) β =>
                  selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,hf⟩) E) (W f n β col E)) ∧
              (∀ f n, 0 < n → ∀ β col, T (j+1) f n β col = W f n β col) ∧
              ∀ f, 2 ≤ f → Even f → ∀ col (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane), ∑ k, μ k = 0 →
                receiverAction D (prepared D g (j+1) (T (j+1))) col α μ =
                  receiverAction D (prepared D g (j+1) W) col α μ := by
  obtain ⟨θ,hθ,Γ,hΓ,κ₀,hκ₀,H⟩ := packet9RouteB_jointReceivingStep_of_degreeSums P
  refine ⟨θ,hθ,Γ,hΓ,κ₀,hκ₀,?_⟩
  intro i g κ ρ C₀ M D act hκ hcap hρ hρΓ hC₀ hsmall hz F hfin c U hPin
    hSeedPos hSeedOrd hUcap hUN hUS
  let seed := packet9RouteBReferencePlaneSeed D g c F hfin
  let prep (j : ℕ) := prepared D g j
  let Ordinary (j : ℕ) (T : SelectedPlaneWords) :=
    ∀ f, 2 ≤ f → Even f → ∀ β col, prep j T f 0 β col = U j f 0 β col
  let Neutral (j : ℕ) (T : SelectedPlaneWords) :=
    ∀ f n, 2 ≤ f → Even f → n ≤ M → ∀ β col,
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → prep j T f n β col = 0
  let Good (j : ℕ) (T : SelectedPlaneWords) :=
    Ordinary j T ∧ (∀ n ≤ M, act j n (prep j T) < ⊤) ∧ Neutral j T
  have hOrdPrice (j : ℕ) (T : SelectedPlaneWords) (hOrd : Ordinary j T) :
      act j 0 (prep j T) = act j 0 (U j) := by
    unfold act
    refine tsum_congr fun f => tsum_congr fun p => ?_
    unfold boundedSourceInputActivity
    dsimp only
    split
    · rename_i hf
      have h₂ : 2 ≤ f := by
        obtain ⟨k,hk⟩ := hf.1
        have := hf.2.1
        omega
      rw [hOrd f h₂ hf.1 p.1 p.2]
    · rfl
  have hInit : Good 0 seed := by
    refine ⟨hSeedOrd,?_,?_⟩
    · intro n hn
      cases n with
      | zero =>
        rw [hOrdPrice 0 seed hSeedOrd]
        exact (hUcap 0).trans_lt ENNReal.ofReal_lt_top
      | succ n => exact hSeedPos (n+1) (by omega) hn
    · intro f n hf he hn β col hb
      exact packet9RouteBReference_prepared_eq_zero_of_not_neutral D g 0 seed β col hb
        (packet9RouteBReferencePlaneSeed_eq_zero_of_not_neutral D g c F hfin hPin hf he β col hb)
  let Step (j : ℕ) (T T' W : SelectedPlaneWords) :=
    (∀ n ≤ M, ∀ f (hf : 0 < f) (β : ReceiverLegs f) col,
      (∑' d : SelectedPlaneShape (m := n) β,
        (selectedPlaneOccurrenceRow d D g j (prep j T) col (.inl ⟨0,hf⟩)).variation Set.univ) < ⊤) ∧
    (∀ n ≤ M, ∀ f (hf : 0 < f) (β : ReceiverLegs f) col E, MeasurableSet E →
      HasSum (fun d : SelectedPlaneShape (m := n) β =>
        selectedPlaneOccurrenceRow d D g j (prep j T) col (.inl ⟨0,hf⟩) E) (W f n β col E)) ∧
    (∀ f n, 0 < n → ∀ β col, T' f n β col = W f n β col) ∧
    ∀ f, 2 ≤ f → Even f → ∀ col (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane), ∑ k, μ k = 0 →
      receiverAction D (prep (j+1) T') col α μ = receiverAction D (prep (j+1) W) col α μ
  have hStep (j : ℕ) (T : SelectedPlaneWords) (hT : Good j T) :
      ∃ T', Good (j+1) T' ∧ ∃ W, Step j T T' W := by
    obtain ⟨W₀,hW₀,hMatch⟩ := hUS j
    have hPrevCap : act j 0 (prep j T) ≤ ENNReal.ofReal C₀ := (hOrdPrice j T hT.1).trans_le (hUcap j)
    obtain ⟨T',W,hOrdW,hT₀,hTPos,hTmass,hTN,hRowMass,hW⟩ := H i g κ ρ C₀ j M hκ hcap hρ hρΓ
      (hz j) (hz (j+1)) hC₀ hsmall (prep j T) (U j) (U (j+1)) W₀ hT.1 hT.2.2 hT.2.1
      hPrevCap ((hUcap (j+1)).trans_lt ENNReal.ofReal_lt_top) (hUN (j+1)) hW₀
    refine ⟨T',⟨fun f _ _ β col => hT₀ f β col,hTmass,hTN⟩,W,hRowMass,hW,hTPos,?_⟩
    intro f hf he col α μ hμ
    have hLeft : receiverAction D (prep (j+1) T') col α μ =
        receiverAction D (U (j+1)) col α μ := by
      have hNorm (β : ReceiverLegs f) : prep (j+1) T' f 0 β col = U (j+1) f 0 β col :=
        hT₀ f β col
      unfold receiverAction
      simp_rw [hNorm]
    have hRight : receiverAction D (prep (j+1) W) col α μ =
        receiverAction D (prep (j+1) W₀) col α μ := by
      have hNorm (β : ReceiverLegs f) : prep (j+1) W f 0 β col = prep (j+1) W₀ f 0 β col := by
        simp only [prep, prepared, hOrdW f hf he]
      unfold receiverAction
      simp_rw [hNorm]
    rw [hLeft, hRight]
    exact hMatch f hf he col α μ hμ
  classical
  let run : ∀ j, {T : SelectedPlaneWords // Good j T} :=
    Nat.rec ⟨seed,hInit⟩ fun j T =>
      ⟨Classical.choose (hStep j T.val T.property), (Classical.choose_spec (hStep j T.val T.property)).1⟩
  refine ⟨fun j => (run j).val,rfl,?_⟩
  intro j
  refine ⟨(hOrdPrice j (run j).val (run j).property.1).trans_le (hUcap j),
    (run j).property.2.1,(run j).property.2.2,(run j).property.1,?_⟩
  exact (Classical.choose_spec (hStep j (run j).val (run j).property)).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

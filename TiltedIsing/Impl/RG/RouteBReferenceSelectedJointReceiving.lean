-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeMatchedTrack
public import TiltedIsing.Impl.RG.RouteBReferenceJointReceivingInduction
import TiltedIsing.Impl.RG.RouteBReferenceSelectedPositiveSeed

/-! # The joint receiving induction on the selected derivative track -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- On the selected chart the compact positive-order seed and the
ordinary track share one pair of prices for the joint plane recurrence.
The coupling radius precedes the source bound and the source coefficients. -/
theorem packet9RouteB_selectedJointReceivingState_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (cap G : ℝ), 0 < cap → ∃ κ > 0, κ ≤ cap ∧ ∃ ρ ≥ (1 : ℝ), 20 * Real.sqrt G ≤ ρ ∧
      ∃ C > 0, ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        ∀ M : ℕ, ∃ T U : State, T 0 = packet9RouteBReferencePlaneSeed D g c F hfin ∧
        ∀ j : ℕ,
          let B := prepared D g j (T j)
          ‖nativeStepRatio D g j‖ ≤ 1/9 ∧
          (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
            boundedSourceInputActivity M κ ρ 1 j B ⟨f,0,p⟩) ≤ ENNReal.ofReal (C*‖g‖) ∧
          (∀ n ≤ M, (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
            boundedSourceInputActivity M κ ρ 1 j B ⟨f,n,p⟩) < ⊤) ∧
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
  obtain ⟨S,hS,H⟩ := packet9RouteB_selectedDerivativeMatchedTrack_of_proposition10 support hsupport hPrinted
  refine ⟨S,hS,?_⟩
  intro W b s P hs cap G hcap
  obtain ⟨θ,hθ,Γ,hΓ,kJ,hkJ,hJoint⟩ := packet9RouteB_jointReceivingState_of_matchedOrdinaryTrack P
  obtain ⟨kUV,hkUV,hUV⟩ := packet9RouteB_selectedPositiveSeed_finiteActivity P
  obtain ⟨κ,hκ,hκcap,ρ,hρ,hρΓ,dOrd,C,hdOrd,hC,hOrd⟩ :=
    H P hs (min cap (min kJ kUV)) (max G Γ) (lt_min hcap (lt_min hkJ hkUV))
  obtain ⟨dUV,hdUV,hPositive⟩ := hUV ρ (zero_lt_one.trans_le hρ)
  let d := min (min dOrd dUV) ((1/2)/(θ*C))
  have hd : 0 < d := lt_min (lt_min hdOrd hdUV) (div_pos (by norm_num) (mul_pos hθ hC))
  have hField (x : ℝ) (hx : x ≤ max G Γ) : 20 * Real.sqrt x ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (by norm_num)).trans hρΓ
  refine ⟨κ,hκ,hκcap.trans (min_le_left ..),ρ,hρ,hField G (le_max_left ..),C,hC,d,hd,?_⟩
  as_aux_lemma =>
    intro i g hg D F hfin c hPin M
    have hgOrd : ‖g‖ < dOrd := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hgUV : ‖g‖ < dUV := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hSmall : θ * (C*‖g‖) < 1/2 := by
      have h := (lt_div_iff₀ (mul_pos hθ hC)).mp (hg.trans_le (min_le_right ..))
      simpa only [mul_assoc, mul_comm ‖g‖ (θ*C)] using h
    have hFieldJ : 16 * Real.sqrt Γ ≤ ρ := by
      have := hField Γ (le_max_right G Γ)
      linarith [Real.sqrt_nonneg Γ]
    obtain ⟨U,hSeedOrd,hSteps⟩ := hOrd i g hgOrd F hPin
    have hz j := (hSteps j M).1
    have hz₀ : ‖nativeStepRatio D g 0‖ ≤ 1/2 := (hz 0).trans (by norm_num)
    have hSeed (f : ℕ) (hf : 2 ≤ f) (he : Even f) (β : ReceiverLegs f) (col : Fin 0 → Fin 3) :
        prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin) f 0 β col = U 0 f 0 β col :=
      (hSeedOrd c hfin ⟨⟨f,he,zero_lt_two.trans_le hf⟩,β⟩ col).symm
    have hUN j (q : SectorWord 0) (hq : ¬ PlaneFlavourNeutral D (Prod.fst ∘ q.2.1)) :=
      ((hSteps j M).2.1 q).resolve_left hq
    have hUS (j : ℕ) : ∃ W : SelectedPlaneWords,
        (∀ f (hf : 0 < f) (β : ReceiverLegs f) col E, MeasurableSet E →
          HasSum (fun d : SelectedPlaneShape (m := 0) β =>
            selectedPlaneOccurrenceRow d D g j (U j) col (.inl ⟨0,hf⟩) E) (W f 0 β col E)) ∧
        ∀ f, 2 ≤ f → Even f → ∀ col (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane), ∑ k, μ k = 0 →
          receiverAction D (U (j+1)) col α μ = receiverAction D (prepared D g (j+1) W) col α μ := by
      obtain ⟨W,hW,hRead⟩ := (hSteps j M).2.2.2
      exact ⟨W,hW,fun f hf he col => (hRead f hf he col).2⟩
    obtain ⟨T,hT,hTstep⟩ := hJoint i g κ ρ (C*‖g‖) M hκ.le
      (hκcap.trans ((min_le_right ..).trans (min_le_left ..))) (zero_lt_one.trans_le hρ)
      hFieldJ (by positivity) hSmall hz F hfin c U hPin
      (fun n hn _ => hPositive κ (hκcap.trans ((min_le_right ..).trans (min_le_right ..))) i g hgUV
        hz₀ F hfin c hPin M n hn) hSeed (fun j => (hSteps j M).2.2.1) hUN hUS
    exact ⟨T,U,hT,fun j => ⟨hz j,hTstep j⟩⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

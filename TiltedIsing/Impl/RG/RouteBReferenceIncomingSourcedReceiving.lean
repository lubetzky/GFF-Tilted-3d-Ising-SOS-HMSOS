-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOutgoingReceiverFourier
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingPlaneFourier
import all TiltedIsing.Impl.RG.RouteBReferenceSelectedSourcedReciprocal
import Mathlib.Tactic.Ring

/-! # The positive-source successor in the incoming Fourier induction -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The raw Fourier read gives the sourced incoming read on the selected
successor. The exceptional singleton uses the normalized sum after
restoring its contact. -/
theorem packet9RouteB_sourcedIncoming_hasSum_of_outgoing
    {A : AdaptedInfraredCutoffData} (Q : Item5PrimitivePrefix (physicalKernelChart A false))
    (g : ℝ) (j : ℕ) {f m : ℕ} (hm : 0 < m)
    (V T : SelectedPlaneWords) (col : Fin m → Fin 3)
    (γ : Fin f → Bool × Bool) (μ : Slots f m → Plane)
    {I : Type*} (e : I → SourceWord) (hLen : ∀ i, (e i).length = m)
    (a : I → Fin f → JetLeg) (x : I → Fin f → Pt) (test : I → ℂ) :
    let D := physicalNativeShellChart A
    let p := (packet7C3SeedPhysicalFactor D f : ℂ) / (m.factorial : ℂ)
    let w := ((1 + (Q.history (j+1)).2)⁻¹) ^ (f/2)
    let raw (i : I) := orderedField (Q.paired j) (Q.sourcePrepared j) (e i) f (a i) (x i) * test i
    let next (i : I) := Q.sourcePrepared (j+1) (e i) f (a i) (x i) * test i
    (Q.history (j+1)).2 = nativeStepRatio D g (j+1) →
    (∀ β : ReceiverLegs f, T f m β col = V f m β col) →
    HasSum raw (p * receiverAction D V col γ μ) →
    (f = 2 → m = 1 → ∃ z, HasSum raw z ∧ HasSum next (w * z)) →
    HasSum next (p * receiverAction D (prepared D g (j+1) T) col γ μ) := by
  classical
  intro D p w raw next hRatio hMatch hRaw hSingleton
  have hSum : HasSum next (w * (p * receiverAction D V col γ μ)) := by
    by_cases h : f = 2 ∧ m = 1
    · obtain ⟨z, hz, hNext⟩ := hSingleton h.1 h.2
      rwa [hz.unique hRaw] at hNext
    · exact sourcedReceiving_hasSum_of_nonexceptional Q j e hLen hm
        (not_and_or.mp h) a x test hRaw
  have hLeaf (β : ReceiverLegs f) (q : Slots f m → Plane) :
      receiverLeaf D (prepared D g (j+1) T f m β col) (selectedPlaneDirections ∘ β) q =
        w * receiverLeaf D (V f m β col) (selectedPlaneDirections ∘ β) q := by
    let : IsFiniteMeasure (T f m β col).variation := complexMeasure_isFiniteMeasure_variation _
    let F (_ : Fin 1) := receiverLeaf D (T f m β col) (selectedPlaneDirections ∘ β) q
    have hOne : HasSum F (F 0) := by
      simpa only [Fin.sum_univ_one] using hasSum_fintype F
    have h := (packet9RouteBReference_preparedSourced_hasSum D g (j+1) T hm β col q F hOne).tsum_eq
    rw [tsum_fintype, Fin.sum_univ_one] at h
    rw [← h]
    dsimp only [F]
    rw [hMatch β]
    simp only [w, hRatio]
  have hAction : receiverAction D (prepared D g (j+1) T) col γ μ =
      w * receiverAction D V col γ μ := by
    unfold receiverAction receiverAlt
    simp only [hLeaf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    exact Finset.sum_congr rfl fun β _ => by ring
  rw [hAction, mul_left_comm]
  exact hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

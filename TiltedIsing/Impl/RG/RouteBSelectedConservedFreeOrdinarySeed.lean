-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedConservedPhysicalMarkedSeed
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
import all TiltedIsing.Impl.RG.RouteBReferenceFreePreparedSupport
import TiltedIsing.Impl.Reference.FreeRun

/-! # Free ordinary leaves of the selected and L4 seeds -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- In the free ordinary branch of the seed, both jet-summed leaves
vanish. The L4 word uses the same pinned UV seed as the marked comparison. -/
theorem routeB_conservedFreeOrdinarySeed_eq_of_pinnedUV
    (D : AdaptedInfraredCutoffData) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((0 : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (Y : SelectedPlaneWords) (hY : (fun q : SectorWord 0 => Y q.1 0 q.2.1 q.2.2) = 0)
    {f : ℕ} (hf : 2 ≤ f) (he : Even f)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → ReferenceSamplingPlane) :
    let B := prepared D 0 0 (packet9RouteBReferencePlaneSeed D 0 c V hfin)
    let X := routeBScalarCoupledWords Y (packet9ChiralityTransport D c)
    let P := packet7C3Parameters D
    let β (δ : Fin f → JetMultiIndex) (l : Fin f) : SelectedPlaneLeg := (α l, δ l)
    (∑ δ, planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0)
      P (planeHalf_pos D) (X f 0 (β δ) Fin.elim0) (selectedPlaneDirections ∘ β δ) μ) =
    ∑ δ, planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0)
      P (planeHalf_pos D) (routeB_projectedReceivingWord B (β δ) Fin.elim0)
      (selectedPlaneDirections ∘ β δ) μ := by
  classical
  intro B X P β
  have hPhysical (γ : ReceiverLegs f) (col : Fin 0 → Fin 3) : X f 0 γ col = 0 := by
    unfold X routeBScalarCoupledWords
    apply Finset.sum_eq_zero
    intro ω _
    have h := congrFun hY ⟨f, γ, packet9MarkedChiralityColour ∘ ω⟩
    change Y f 0 γ (packet9MarkedChiralityColour ∘ ω) = 0 at h
    rw [h, smul_zero]
  have hSeed (γ : ReceiverLegs f) :
      packet9RouteBReferencePlaneSeed D 0 c V hfin f 0 γ Fin.elim0 = 0 := by
    rw [packet9RouteBReferencePlaneSeed_apply D 0 c V hfin hf he]
    split
    · apply Finset.sum_eq_zero
      intro χ _
      have hχ : χ = Fin.elim0 := Subsingleton.elim _ _
      subst χ
      rw [routeBReferenceUVMeasure_zero_of_bare_zero _ _ _ _ hf _ _ _
        (hV.ordinary_zero f hf (fun l => (γ l).1)), smul_zero]
    · rfl
  have hRatio : nativeStepRatio D (0 : ℂ) 0 = 0 := by
    exact add_left_cancel (show 1 + nativeStepRatio D (0 : ℂ) 0 = 1 + 0 by
      rw [← show nativeDivisor D (0 : ℂ) 0 = 1 + nativeStepRatio D (0 : ℂ) 0 from rfl,
        nativeDivisor_zero_coupling, add_zero])
  have hPrepared (γ : ReceiverLegs f) : B f 0 γ Fin.elim0 = 0 := by
    have hContact (χ : Bool) (a : Fin 2) :
        nativePositionKineticContacts D 0 0 0 (nativePositionKineticLabel χ a) = 0 := by
      simp [nativePositionKineticContacts, nativePositionKineticLabel, hRatio]
    by_cases h : f = 2
    · subst f
      simp [B, prepared, hSeed, hContact]
    · obtain ⟨k, rfl⟩ : ∃ k, f = k + 3 := ⟨f - 3, by omega⟩
      simp [B, prepared, hSeed]
  have hProjected (γ : ReceiverLegs f) : routeB_projectedReceivingWord B γ Fin.elim0 = 0 := by
    simp [routeB_projectedReceivingWord, hPrepared]
  simp [planeLeafSymbolTerm, planeLeafReadout, hPhysical, hProjected,
    VectorMeasure.integral_zero_vectorMeasure]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

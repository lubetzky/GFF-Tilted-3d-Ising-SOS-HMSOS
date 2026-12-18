-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryConservedAction
import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationAlternated
import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationCoupling
import TiltedIsing.Impl.RG.RouteBSelectedScalarSeedAveragedLeaves
import TiltedIsing.Impl.RG.RouteBSelectedConservedPhysicalMarkedSeed
import TiltedIsing.Impl.RG.RouteBSelectedConservedFreeOrdinarySeed
import TiltedIsing.Impl.RG.RouteBSelectedConservedHighOrdinarySeed
import TiltedIsing.Impl.RG.RouteBSelectedQuadraticAveragedAction
import all TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The strong conserved exterior action

`RouteBStrongConservedExteriorAction` restricts to the neutral band only the source-free
quadratic degree. It implies
`RouteBConservedExteriorAction` and holds at depth zero on the pinned seed. -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal SchwartzMap Topology
open TiltedIsing.Impl.Reference Packet7R1 TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The strong conserved exterior-action identity at depth `j`: the band is required only for
the source-free quadratic degree. -/
@[expose] noncomputable def RouteBStrongConservedExteriorAction
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (c : Fin 3 → Fin 2 → ℂ)
    (Y R : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ}, Even f → 2 ≤ f → n ≤ M →
    ∀ (co : Fin n → Fin 3) (α : Fin f → Bool × Bool) (μ : Slots f n → Plane),
      ∑ l, μ l = 0 →
      (n = 0 → f = 2 → RouteBLeafBandAdmissible D j α (fun i => μ (.inl i))) →
      routeBOrderedSeedLeaf D (routeBConservedLeafWords D c Y) co α μ =
        (-1 : ℂ)^n * routeBOrderedSeedLeaf D
          (fun _ _ β co => routeB_projectedReceivingWord R β co) co α μ

/-- The strong predicate implies the predicate of `RouteBConservedExteriorAction`. -/
theorem routeBConservedExteriorAction_of_strong
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (c : Fin 3 → Fin 2 → ℂ)
    (Y R : SelectedPlaneWords) (h : RouteBStrongConservedExteriorAction D g j M c Y R) :
    RouteBConservedExteriorAction D g j M c Y R :=
  fun he hf hn co α μ hμ hband => h he hf hn co α μ hμ (fun h0 _ => hband h0)

/-- At depth zero, the strong predicate holds on the pinned seed. -/
theorem routeB_strongConservedExteriorAction_zero_of_pinnedSeed
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (Y : SelectedPlaneWords) (T : State) (hT : T 0 = packet9RouteBReferencePlaneSeed D g c V hfin)
    {m : ℕ}
    (hOrd : (g = 0 ∧ (fun q : SectorWord 0 => Y q.1 0 q.2.1 q.2.2) = 0) ∨
      finiteWindowCompensatedPlaneSeedRead D g (fun q => Y q.1 0 q.2.1 q.2.2))
    (hPinned : ∀ f n, Even f → 0 < f → 0 < n → n ≤ m+1 → ∀ c' : Fin 3 → Fin 2 → ℂ,
      (fun r χ => if r = packet9MarkedChiralityColour χ then (1 : ℂ) else 0) =
        packet9ChiralityTransport D c' →
      ∀ β col, Y f n β col =
        prepared D g 0 (packet9RouteBReferencePlaneSeed D g c' V hfin) f n β col) :
    RouteBStrongConservedExteriorAction D g 0 (m+1) c Y (prepared D g 0 (T 0)) := by
  classical
  intro f n he hf hn co α μ hμ hband
  rw [hT]
  let R := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
  let coupling := packet9ChiralityTransport D c
  let X := routeBScalarCoupledWords Y coupling
  let flip (W : SelectedPlaneWords) : SelectedPlaneWords := fun f n β co =>
    W f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co
  let U : SelectedPlaneWords := fun _ _ β co => routeB_projectedReceivingWord R β co
  have hFlip : flip X = routeBScalarCoupledWords (flip Y) coupling := rfl
  have hCoupled : routeBReceiverAlternated (flip X) =
      routeBScalarCoupledWords (routeBReceiverAlternated (flip Y)) coupling :=
    (congrArg routeBReceiverAlternated hFlip).trans
      (routeB_receiverAlternated_coupledWords (flip Y) coupling)
  change routeBOrderedSeedLeaf D
    (routeBScalarCoupledWords (routeBReceiverAlternated (flip Y)) coupling) co α μ =
      (-1 : ℂ)^n * routeBOrderedSeedLeaf D U co α μ
  rw [← hCoupled]
  by_cases hn0 : 0 < n
  · exact routeB_averagedSeedLeaf_eq_of_ordered D X R co α μ hμ _ fun γ q hq =>
      routeB_conservedPhysicalMarkedSeed_eq_of_pinnedPlane D g c V hV hfin Y hf he hn0
        (hPinned _ _ he (by omega) hn0 hn) γ co q hq
  · have hn₀ : n = 0 := by omega
    subst hn₀
    have hcol : co = Fin.elim0 := Subsingleton.elim _ _
    subst hcol
    simp only [pow_zero, one_mul]
    rcases hOrd with ⟨rfl, hFree⟩ | hComp
    · have h := routeB_averagedSeedLeaf_eq_of_ordered D X R Fin.elim0 α μ hμ 1
        (fun a w hw => by
          simpa only [one_mul, routeBOrderedSeedLeaf, X, coupling, R, U, receiverLeaf] using
            routeB_conservedFreeOrdinarySeed_eq_of_pinnedUV D c V hV hfin Y hFree hf he a w)
      change routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord (flip X) β co)
          Fin.elim0 α μ = routeBOrderedSeedLeaf D U Fin.elim0 α μ
      simpa only [one_mul] using h
    · by_cases hHigh : 2 < f
      · have h := routeB_averagedSeedLeaf_eq_of_ordered D X R Fin.elim0 α μ hμ 1
          (fun a w hw => by simpa only [one_mul, routeBOrderedSeedLeaf, X, coupling, R] using
            routeB_conservedHighOrdinarySeed_eq_of_pinnedUV D g c V hV hfin Y hComp he hHigh a w hw)
        change routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord (flip X) β co)
            Fin.elim0 α μ = routeBOrderedSeedLeaf D U Fin.elim0 α μ
        simpa only [one_mul] using h
      · have hTwo : f = 2 := by omega
        subst hTwo
        have hBand := hband rfl rfl
        let O := finiteWindowOrdinaryAsPlaneWords (fun q : SectorWord 0 => Y q.1 0 q.2.1 q.2.2)
        have hX (β : ReceiverLegs 2) : X 2 0 β Fin.elim0 = O 2 0 β Fin.elim0 := by
          let ω₀ : Fin 0 → Bool := Fin.elim0
          unfold X routeBScalarCoupledWords
          rw [Finset.sum_eq_single ω₀]
          · simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
            have hcol : packet9MarkedChiralityColour ∘ ω₀ = (Fin.elim0 : Fin 0 → Fin 3) :=
              Subsingleton.elim _ _
            rw [hcol] <;> rfl
          · intro ω _ hω
            exact (hω (Subsingleton.elim _ _)).elim
          · exact fun h => (h (Finset.mem_univ _)).elim
        have hAction : receiverAction D X Fin.elim0 α μ = receiverAction D R Fin.elim0 α μ := by
          have hXO : receiverAction D X Fin.elim0 α μ = receiverAction D O Fin.elim0 α μ := by
            rw [routeB_receiverAction_quadratic_eq_ordered_sub_swap,
              routeB_receiverAction_quadratic_eq_ordered_sub_swap]
            simp only [routeBOrderedQuadraticLeaf, hX]
          refine hXO.trans (routeB_p267QuadraticAction_eq_of_neutralRead D g c V hV hfin _ hComp α μ ?_)
          intro hγ
          obtain ⟨b,u,hb,hp,hu,ha⟩ := hBand hγ
          refine ⟨b,u,hb,funext ?_,hu,ha⟩
          rintro (i | i)
          · exact hp i
          · exact i.elim0
        change routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord (flip X) β co)
            Fin.elim0 α μ = _
        rw [routeB_averagedSeedLeaf_eq_action, hAction]
        have h := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D R Fin.elim0
          (fun i => (α i).1) (fun i => (α i).2) μ (fun _ => complexMeasure_isFiniteMeasure_variation _)
        have hRev := routeB_quadraticPreparedAction_reverseCharge_of_pinnedUV D g c V hV hfin α μ hμ
        exact (h.trans (congrArg (((Nat.factorial 2 : ℕ) : ℂ)⁻¹ * ·) hRev)).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

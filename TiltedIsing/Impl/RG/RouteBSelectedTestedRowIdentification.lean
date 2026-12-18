-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocation
import TiltedIsing.Impl.RG.SelectedReceivingTestedSum
import TiltedIsing.Impl.RG.MarkedBudgetFullReadout

/-! # The tested identification in the Route B scalar exit -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The signed physical limiting rows give the two-profile read of the
supplied restored state, for each ordered pair of exterior colours. -/
@[expose] def RouteBTestedRowIdentification (D : AdaptedInfraredCutoffData)
    (g ρ : ℝ) (Y : ℕ → SelectedPlaneWords) (V : State) : Prop :=
  ∀ (a : Profiles 2), (∀ h, Packet9SourceBandTest ρ (a h)) → ∀ j (col : Colour),
    let G (x : Pos 0 2) := ∫ z : ReferenceSamplingPlane,
      a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
    HasSum (fun o : SelectedP180ShapeHistory => ∫ᵛ x, G x
      ∂[Bmul; selectedP180PlaneOccurrenceTerm D g j (Y j) col (.inr 1) o])
      (∫ᵛ x, G x ∂[Bmul; V j 0 2 Fin.elim0 col])

/-- Equality of the signed tests in each ordered allocation fibre yields
the tested identification on the same state used in the receiver sums. -/
theorem routeB_testedRowIdentification_of_allocationSums
    (D : AdaptedInfraredCutoffData) (g ρ : ℝ) (c : Fin 3 → Bool → ℂ)
    (Y : ℕ → SelectedPlaneWords) (V : State) :
    let R j := receiverWords D g c j (V j)
    let row (A : SelectedPlaneWords) j col o :=
      selectedP180PlaneOccurrenceTerm D g j A col (.inr 1) o
    (∀ j col, (∑' o : SelectedP180ShapeHistory, (row (Y j) j col o).variation univ) ≠ ⊤) →
    (∀ j col, (∑' o : SelectedP180ShapeHistory, (row (R j) j col o).variation univ) ≠ ⊤) →
    (∀ j col E, MeasurableSet E → HasSum (fun o => row (R j) j col o E)
      (V j 0 2 Fin.elim0 col E)) →
    (∀ (a : Profiles 2), (∀ h, Packet9SourceBandTest ρ (a h)) → ∀ j (col : Colour),
      let G (x : Pos 0 2) := ∫ z : ReferenceSamplingPlane,
        a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
      let read A (o : SelectedP180ShapeHistory) := ∫ᵛ x, G x ∂[Bmul; row A j col o]
      ∀ k, (∑' o : {o // routeB_scalarAllocationKey o = k}, read (Y j) o.val) =
        ∑' o : {o // routeB_scalarAllocationKey o = k}, read (R j) o.val) →
    RouteBTestedRowIdentification D g ρ Y V := by
  intro R row hPhys hRec hSet hFibre a ha j col
  let F (x : ReferenceSamplingPlane) := ∫ z : ReferenceSamplingPlane,
    a 0 (col 0) (z + x) * a 1 (col 1) z
  obtain ⟨hF, C, hC⟩ := pairKernel_bdd (a 0 (col 0)) (a 1 (col 1))
  let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  have hRead := receivingWord_hasSum_integral_of_setwise (row (R j) j col)
    (V j 0 2 Fin.elim0 col) (hRec j col) (hSet j col) (F ∘ displacement D)
    (hF.measurable.comp (measurable_displacement D)) (fun x => hC (displacement D x))
  exact routeB_groupedTestedRows_hasSum_of_allocationSums D g j col (Y j) (R j)
    F hF.measurable C hC _ (hPhys j col) hRead (hFibre a ha j col)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

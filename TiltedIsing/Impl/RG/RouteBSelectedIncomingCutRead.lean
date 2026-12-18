-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.SelectedReceivingTestedSum

/-! # Fourier reads of the signed incoming cut fibres -/

public section

open MeasureTheory Set
open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem receiverLeaf_hasSum_of_setwise {I : Type*} [Countable I] {f m : ℕ}
    (D : AdaptedInfraredCutoffData) (row : I → VM f m) (v : VM f m)
    (hMass : (∑' i, (row i).variation univ) ≠ ⊤)
    (hSet : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E))
    (d : Fin f → List (Fin 2)) (p : Slots f m → Plane) :
    HasSum (fun i => receiverLeaf D (row i) d p) (receiverLeaf D v d p) := by
  let P := packet7C3Parameters D
  let hs := packet7C3PositionScale_pos D
  let F := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0) P hs p
  have hF : Measurable F :=
    measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0) P hs p
  have hBound (x : Pos f m) : ‖F x‖ ≤ 1 :=
    (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0) P hs p x).le
  let w : ℂ := ∏ l : Fin f, planeDerivFactor P hs (p (.inl l)) (d l)
  exact (receivingWord_hasSum_integral_of_setwise row v hMass hSet F hF hBound).mul_left w

/-- Read signed incoming cut fibres as a single alternated action. Each cut
contributes at its retained field label, and the permutations fix all
ordered source slots. The rows include any outgoing normalization. -/
theorem routeB_receiverAction_hasSum_of_signedCutFibres {I : Type*} [Countable I] {f m : ℕ}
    (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (tag : I → ReceiverLegs f) (row : I → VM f m)
    (hMass : ∀ β, (∑' i : {i // tag i = β}, (row i.val).variation univ) ≠ ⊤)
    (hSet : ∀ β E, MeasurableSet E →
      HasSum (fun i : {i // tag i = β} => row i.val E) (U f m β col E))
    (α : Fin f → Bool × Bool) (p : Slots f m → Plane) :
    HasSum (fun i => receiverAlt α p fun β q =>
      if β = tag i then receiverLeaf D (row i) (selectedPlaneDirections ∘ tag i) q else 0)
      (receiverAction D U col α p) := by
  classical
  unfold receiverAction receiverAlt
  refine hasSum_sum fun π _ => ?_
  let q : Slots f m → Plane := p ∘ Equiv.sumCongr π (Equiv.refl (Fin m))
  let a (β : ReceiverLegs f) := if (fun k => (β k).1) = α ∘ π then (1 : ℂ) else 0
  let term (β : ReceiverLegs f) (i : I) :=
    if tag i = β then a β * receiverLeaf D (row i) (selectedPlaneDirections ∘ β) q else 0
  have hFibre (β : ReceiverLegs f) :
      HasSum (term β) (a β * receiverLeaf D (U f m β col) (selectedPlaneDirections ∘ β) q) := by
    let S : Set I := {i | tag i = β}
    let read (i : I) := a β * receiverLeaf D (row i) (selectedPlaneDirections ∘ β) q
    let value := a β * receiverLeaf D (U f m β col) (selectedPlaneDirections ∘ β) q
    have h : HasSum (read ∘ (↑) : S → ℂ) value :=
      (receiverLeaf_hasSum_of_setwise D (fun i : S => row i.val) (U f m β col)
        (hMass β) (hSet β) (selectedPlaneDirections ∘ β) q).mul_left (a β)
    have hIndicator : HasSum (S.indicator read) value :=
      (hasSum_subtype_iff_indicator (s := S)).mp h
    refine hIndicator.congr_fun fun i => ?_
    by_cases hi : tag i = β
    · rw [Set.indicator_of_mem (show i ∈ S from hi) read]
      exact ite_eq_left hi
    · rw [Set.indicator_of_notMem (show i ∉ S from hi) read]
      exact ite_eq_right hi
  have hSum : HasSum (fun i => (π.sign : ℂ) * ∑ β : ReceiverLegs f, term β i)
      ((π.sign : ℂ) * ∑ β : ReceiverLegs f,
        a β * receiverLeaf D (U f m β col) (selectedPlaneDirections ∘ β) q) :=
    (hasSum_sum (s := (Finset.univ : Finset (ReceiverLegs f))) (fun β _ => hFibre β)).mul_left _
  refine hSum.congr_fun fun i => ?_
  apply congrArg ((π.sign : ℂ) * ·)
  refine Finset.sum_congr rfl fun β _ => ?_
  change a β * (if β = tag i then receiverLeaf D (row i) (selectedPlaneDirections ∘ tag i) q else 0) =
    term β i
  by_cases hβ : β = tag i
  · subst β
    simp [term]
  · simp [term, hβ, Ne.symm hβ]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

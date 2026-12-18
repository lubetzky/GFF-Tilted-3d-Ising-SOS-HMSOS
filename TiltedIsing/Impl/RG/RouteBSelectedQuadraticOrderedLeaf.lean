-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.RouteBReferenceSeedProjection

/-! # Ordered and alternating quadratic seed reads -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The quadratic leaf at fixed ordered colours, summed over its incoming jets. -/
@[expose] noncomputable def routeBOrderedQuadraticLeaf
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → ReferenceSamplingPlane) : ℂ :=
  ∑ δ : Fin 2 → JetMultiIndex,
    let β : ReceiverLegs 2 := fun l => (α l, δ l)
    receiverLeaf D (B 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p

/-- At quadratic degree the exterior action is the difference of the two
ordered reads, with momenta transported with the fields. -/
theorem routeB_receiverAction_quadratic_eq_ordered_sub_swap
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → ReferenceSamplingPlane) :
    let τ := Equiv.swap (0 : Fin 2) 1
    receiverAction D B Fin.elim0 α p =
      routeBOrderedQuadraticLeaf D B α p -
      routeBOrderedQuadraticLeaf D B (α ∘ τ) (p ∘ τ.sumCongr (Equiv.refl (Fin 0))) := by
  classical
  intro τ
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    dsimp [τ]
    decide
  have hnot : (1 : Equiv.Perm (Fin 2)) ∉ ({τ} : Finset _) := by
    dsimp [τ]
    decide
  have hsign : τ.sign = -1 := Equiv.Perm.sign_swap (by decide)
  unfold receiverAction
  rw [receiverAlt_selectedJets, hperm, Finset.sum_insert hnot, Finset.sum_singleton]
  simp [routeBOrderedQuadraticLeaf, hsign, sub_eq_add_neg, Function.comp_def]
  let E : (Fin 2 → JetMultiIndex) ≃ (Fin 2 → JetMultiIndex) :=
    { toFun := fun δ => δ ∘ τ
      invFun := fun δ => δ ∘ τ.symm
      left_inv := by intro δ; funext i; simp [Function.comp_def]
      right_inv := by intro δ; funext i; simp [Function.comp_def] }
  exact Equiv.sum_comp E (fun δ =>
    let β : ReceiverLegs 2 := fun l => (α (τ l), δ l)
    receiverLeaf D (B 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β)
      (p ∘ τ.sumCongr (Equiv.refl (Fin 0))))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedMatchingRead
import all TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import all TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Averaging a conserving ordered seed comparison -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The jet-summed ordered leaf, with its colour tuple and incoming momenta fixed. -/
@[expose] noncomputable def routeBOrderedSeedLeaf
    (D : AdaptedInfraredCutoffData) (X : SelectedPlaneWords) {f n : ℕ}
    (col : Fin n → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f n → Plane) : ℂ :=
  ∑ δ : Fin f → JetMultiIndex,
    let β : ReceiverLegs f := fun l => (α l, δ l)
    receiverLeaf D (X f n β col) (selectedPlaneDirections ∘ β) p

private theorem scalarSeed_action_eq_signedOrdered
    (D : AdaptedInfraredCutoffData) (X : SelectedPlaneWords) {f n : ℕ}
    (col : Fin n → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f n → Plane) :
    receiverAction D X col α p =
      ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
        routeBOrderedSeedLeaf D X col (α ∘ π) (p ∘ π.sumCongr (Equiv.refl (Fin n))) := by
  classical
  unfold receiverAction
  rw [receiverAlt_selectedJets]
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  let e : (Fin f → JetMultiIndex) ≃ (Fin f → JetMultiIndex) :=
    { toFun := fun δ => δ ∘ π
      invFun := fun δ => δ ∘ π.symm
      left_inv := fun δ => funext fun i => by simp
      right_inv := fun δ => funext fun i => by simp }
  exact e.sum_comp (fun δ =>
    let β : ReceiverLegs f := fun l => (α (π l), δ l)
    receiverLeaf D (X f n β col) (selectedPlaneDirections ∘ β)
      (p ∘ π.sumCongr (Equiv.refl (Fin n))))

private theorem scalarSeed_action_fieldPerm
    (D : AdaptedInfraredCutoffData) (R : SelectedPlaneWords) {f n : ℕ}
    (col : Fin n → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f n → Plane)
    (π : Equiv.Perm (Fin f)) :
    receiverAction D R col (α ∘ π) (p ∘ π.sumCongr (Equiv.refl (Fin n))) =
      (π.sign : ℂ) * receiverAction D R col α p := by
  classical
  simp only [scalarSeed_action_eq_signedOrdered, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ => ?_
  have hπ : (π.sign : ℂ) * (π.sign : ℂ) = 1 := by
    simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using
      congrArg (fun x : ℤˣ => (x : ℂ)) (Int.units_mul_self π.sign)
  change _ = (π.sign : ℂ) * (((π * τ).sign : ℂ) *
    routeBOrderedSeedLeaf D R col (α ∘ (π * τ))
      (p ∘ (π * τ).sumCongr (Equiv.refl (Fin n))))
  have hsign : (π.sign : ℂ) * ((π * τ).sign : ℂ) = (τ.sign : ℂ) := by
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, hπ, one_mul]
  rw [← mul_assoc, hsign]
  have hp : ((p ∘ π.sumCongr (Equiv.refl (Fin n))) ∘ τ.sumCongr (Equiv.refl (Fin n))) =
      p ∘ (π * τ).sumCongr (Equiv.refl (Fin n)) := by
    funext a
    cases a <;> rfl
  rw [hp] <;> simp only [Function.comp_def, Equiv.Perm.mul_apply]

private theorem scalarSeed_action_flipWords
    (D : AdaptedInfraredCutoffData) (X : SelectedPlaneWords) {f n : ℕ}
    (col : Fin n → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f n → Plane) :
    let Xflip : SelectedPlaneWords := fun f n β co =>
      X f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co
    receiverAction D Xflip col (fun i => ((α i).1, !(α i).2)) p =
      receiverAction D X col α p := by
  intro Xflip
  rw [scalarSeed_action_eq_signedOrdered, scalarSeed_action_eq_signedOrdered]
  apply Finset.sum_congr rfl
  intro π _
  simp only [routeBOrderedSeedLeaf, Xflip, Function.comp_def, Bool.not_not, Prod.eta,
    selectedPlaneDirections]

/-- The ordered jet sum of the unflipped exterior average is the
factorial-normalized exterior action. -/
theorem routeB_averagedSeedLeaf_eq_action
    (D : AdaptedInfraredCutoffData) (X : SelectedPlaneWords) {f n : ℕ}
    (col : Fin n → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f n → Plane) :
    let Xflip : SelectedPlaneWords := fun f n β co =>
      X f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co
    routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord Xflip β co) col α p =
      (f.factorial : ℂ)⁻¹ * receiverAction D X col α p := by
  intro Xflip
  unfold routeBOrderedSeedLeaf
  have h := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D Xflip col
      (fun i => (α i).1) (fun i => (α i).2) p (fun _ => complexMeasure_isFiniteMeasure_variation _)
  rw [scalarSeed_action_flipWords D X col α p] at h
  simpa only [Prod.eta, routeB_projectedReceivingWord] using h

/-- A signed ordered-leaf comparison on every conserving field ordering
passes to the normalized exterior read. Both sides retain the same ordered
source colours and source momenta. -/
theorem routeB_averagedSeedLeaf_eq_of_ordered
    (D : AdaptedInfraredCutoffData) (X R : SelectedPlaneWords) {f n : ℕ}
    (col : Fin n → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f n → Plane)
    (hp : ∑ a, p a = 0) (sign : ℂ)
    (hLeaf : ∀ (γ : Fin f → Bool × Bool) (q : Slots f n → Plane), ∑ a, q a = 0 →
      routeBOrderedSeedLeaf D X col γ q = sign *
        routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord R β co) col γ q) :
    let Xflip : SelectedPlaneWords := fun f n β co =>
      X f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co
    routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord Xflip β co) col α p =
      sign * routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord R β co) col α p := by
  classical
  intro Xflip
  let flip (a : Bool × Bool) := (a.1, !a.2)
  let U : SelectedPlaneWords := fun _ _ β co => routeB_projectedReceivingWord R β co
  have hProjection (A : SelectedPlaneWords) (γ : Fin f → Bool × Bool) (q : Slots f n → Plane) :
      routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord A β co) col γ q =
        (f.factorial : ℂ)⁻¹ * receiverAction D A col (flip ∘ γ) q :=
    packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D A col
      (fun i => (γ i).1) (fun i => (γ i).2) q (fun _ => complexMeasure_isFiniteMeasure_variation _)
  rw [routeB_averagedSeedLeaf_eq_action, scalarSeed_action_eq_signedOrdered]
  calc
    _ = (f.factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin f), sign * routeBOrderedSeedLeaf D U col α p := by
      apply congrArg ((f.factorial : ℂ)⁻¹ * ·)
      refine Finset.sum_congr rfl fun π _ => ?_
      let e := π.sumCongr (Equiv.refl (Fin n))
      have hperm : (∑ a, (p ∘ e) a) = 0 := (Equiv.sum_comp e p).trans hp
      rw [hLeaf _ _ hperm]
      simp only [U, hProjection, show flip ∘ (α ∘ π) = (flip ∘ α) ∘ π from rfl,
        e]
      rw [scalarSeed_action_fieldPerm]
      rcases Int.units_eq_one_or π.sign with hs | hs <;> simp [hs] <;> ring
    _ = _ := by
      have hf : (f.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← mul_assoc, inv_mul_cancel₀ hf, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

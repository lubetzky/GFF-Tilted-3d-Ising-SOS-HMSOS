-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTaylorFibre
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.RouteBReferenceGeneratedCarrySeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The local exterior action through the outgoing word fibres -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The local exterior action is the signed sum of the Taylor reads of
the constituent rows. The degree is fixed before the spatial
interchange, and the finite exterior signs enter after the first
moments have been summed on each ordered word fibre. -/
theorem packet9RouteB_ordinaryExteriorLocal_hasSum_of_setwise
    {f : ℕ} {I : ReceiverLegs f → Type*} [∀ β, Countable (I β)]
    (D : AdaptedInfraredCutoffData) (V : SelectedPlaneWords)
    (col : Fin 0 → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (x : ∀ β, I β → VM f 0)
    (hMass : ∀ β, (∑' i, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x β i).variation) < ⊤)
    (hSet : ∀ β E, MeasurableSet E → HasSum (fun i => x β i E) (V f 0 β col E)) :
    HasSum (fun z : Σ β, I β => receiverAlt α p (fun γ q =>
      if γ = z.1 then receiverLocal D (selectedPlaneDirections ∘ z.1) (x z.1 z.2) q else 0))
      (receiverLocalAction D V col α p) := by
  classical
  let read (β : ReceiverLegs f) (A : VM f 0) := receiverLocal D (selectedPlaneDirections ∘ β) A
  let F (z : Σ β, I β) := receiverAlt α p fun γ q =>
    if γ = z.1 then read z.1 (x z.1 z.2) q else 0
  let H (β : ReceiverLegs f) := receiverAlt α p fun γ q =>
    if γ = β then read β (V f 0 β col) q else 0
  have hF (β : ReceiverLegs f) : HasSum (fun i => F ⟨β,i⟩) (H β) := by
    simp only [F, H, receiverAlt]
    refine hasSum_sum (fun π _ => HasSum.mul_left _ (hasSum_sum (fun γ _ => ?_)))
    by_cases hγ : γ = β
    · simp only [ite_eq_left hγ]
      exact (packet9RouteB_ordinaryTaylor_hasSum_of_setwise (packet7C3Parameters D)
        (packet7C3PositionScale_pos D) R κ hR hκ (selectedPlaneDirections ∘ β)
        (x β) (V f 0 β col) (hMass β) (hSet β) _).mul_left _
    · simp only [ite_eq_right hγ, mul_zero]
      exact hasSum_zero
  have hNorm : Summable (fun z : Σ β, I β => ‖F z‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun β => (hF β).summable.norm, (hasSum_fintype _).summable⟩
  have hFinal := hNorm.of_norm.hasSum
  have hValue := (hFinal.sigma hF).tsum_eq
  rw [tsum_fintype, receiverAlt_sum_singleton] at hValue
  rw [← hValue] at hFinal
  exact hFinal

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

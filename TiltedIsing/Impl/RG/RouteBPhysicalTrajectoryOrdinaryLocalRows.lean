-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryRowSum
public import TiltedIsing.Impl.RG.RouteBReferenceQuadraticReceiverMatch
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.RouteBReferenceExteriorLocalAtom
import all TiltedIsing.Impl.RG.RouteBReferenceQuarticContactRead
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryCutBranches

/-! # The restored Dirac rows of the ordinary successor in the alternated action

The Dirac rows of receiving degree two are tested by the quadratic contact tests, and those of
receiving degree four by the orientation of the tested colour word. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The alternated read of a Dirac row at its receiving label. -/
theorem receiverAlt_dirac_tag (D : AdaptedInfraredCutoffData) {f : ℕ} (α : Fin f → Bool × Bool)
    (μ : Slots f 0 → Plane) (tag : ReceiverLegs f) (d : Fin f → List (Fin 2))
    (hd : ∀ k, (selectedPlaneDirections (tag k)).Perm (d k)) (c : ℂ) :
    receiverAlt α μ (fun γ q => if γ = tag then
      receiverLeaf D (VectorMeasure.dirac 0 c) (selectedPlaneDirections ∘ tag) q else 0) =
    c * ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
      ((if (fun k => (tag k).1) = α ∘ π then (1 : ℂ) else 0) *
        ∏ k : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
          (μ (.inl (π k))) (d k)) := by
  unfold receiverAlt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_eq_single tag]
  · beta_reduce
    rw [if_pos rfl, receiverLeaf_directionPerm D _ (selectedPlaneDirections ∘ tag) d hd, receiverLeaf_dirac_mul]
    have hprod : (∏ i : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        ((μ ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) (.inl i)) (d i)) =
        ∏ k : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
          (μ (.inl (π k))) (d k) := rfl
    rw [hprod]
    ring
  · intro γ _ hγ
    simp [hγ]
  · simp

/-- The local labels of degree two are the quadratic contact labels. -/
@[expose] def localDegTwoEquiv :
    ((Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) ≃
      {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = 2} where
  toFun q := ⟨.inl q, rfl⟩
  invFun l := match l with
    | ⟨.inl q, _⟩ => q
    | ⟨.inr _, h⟩ => absurd (show (4 : ℕ) = 2 from h) (by decide)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨l | l, h⟩
    · rfl
    · exact absurd (show (4 : ℕ) = 2 from h) (by decide)

/-- The local labels of degree four are the quartic contact labels. -/
@[expose] def localDegFourEquiv :
    (Fin 4 → Bool × Bool) ≃
      {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = 4} where
  toFun q := ⟨.inr q, rfl⟩
  invFun l := match l with
    | ⟨.inr q, _⟩ => q
    | ⟨.inl _, h⟩ => absurd (show (2 : ℕ) = 4 from h) (by decide)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨l | l, h⟩
    · exact absurd (show (2 : ℕ) = 4 from h) (by decide)
    · rfl

/-- The Dirac rows of degree two sum to the quadratic contacts tested against the colour
alternation. -/
theorem ordRows_local_two (D : AdaptedInfraredCutoffData) (G : NativePositionShellGeometry) (ζ : ℂ)
    (U : SelectedPlaneWords) (a : NativePositionLocalLabel 0 → ℂ) (α : Fin 2 → Bool × Bool)
    (μ : Slots 2 0 → Plane) :
    ∑' l : {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = 2},
      ordRowRead D G ζ U a 2 α μ ⟨.inr l.1, l.2⟩ =
    ∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
      a (.inl q) * packet9RouteB_quadraticContactTest D α μ q := by
  rw [← localDegTwoEquiv.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := receiverAlt_dirac_tag D α μ (rowsTag ordLab 2 ⟨.inr (.inl q), rfl⟩)
    (nativePositionQuadraticContactDirs q.2)
    (fun k => selectedPlaneDirections_receiverJet_perm _ _ _) (a (.inl q))
  exact h

/-- The Dirac rows of degree four. -/
theorem ordRows_local_four (D : AdaptedInfraredCutoffData) (G : NativePositionShellGeometry) (ζ : ℂ)
    (U : SelectedPlaneWords) (a : NativePositionLocalLabel 0 → ℂ) (α : Fin 4 → Bool × Bool)
    (μ : Slots 4 0 → Plane) :
    ∑' l : {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = 4},
      ordRowRead D G ζ U a 4 α μ ⟨.inr l.1, l.2⟩ =
    ∑ β : Fin 4 → Bool × Bool, a (.inr β) *
      ∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
        ((if β = α ∘ π then (1 : ℂ) else 0) *
          ∏ k : Fin 4, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
            (μ (.inl (π k))) []) := by
  rw [← localDegFourEquiv.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := receiverAlt_dirac_tag D α μ (rowsTag ordLab 4 ⟨.inr (.inr q), rfl⟩)
    (fun _ => []) (fun k => selectedPlaneDirections_receiverJet_perm _ _ _) (a (.inr q))
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

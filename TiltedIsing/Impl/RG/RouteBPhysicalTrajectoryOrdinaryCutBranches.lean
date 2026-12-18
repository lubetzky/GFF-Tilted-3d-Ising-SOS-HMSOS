-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryIndex
public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedConservedCuts
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryPreparedKinetic

/-! # The Taylor branches of one ordinary cut in the alternated action

For a cut of finite variation and finite second moments, the signed sum over its Taylor branches
of the alternated reads, each at the receiving label of its branch, is the outgoing divisor to the
power `f/2` times the alternated remainder of the cut at its retained legs.  This is the ordinary
analogue of `unaryCut_branches_alt`. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Classical in
/-- Taylor branches of a degree-`f` ordinary row, with the receiving labels `tag`. -/
theorem trimBranches_alt (D : AdaptedInfraredCutoffData) (ζ : ℂ) {f : ℕ}
    {d : Fin f → List (Fin 2)} (t : NativePositionTrim f 0 d) (A : VM f 0)
    [IsFiniteMeasure A.variation]
    (h₂ : ∀ a b, Integrable (fun x : Pos f 0 => ‖x a - x b‖ ^ 2) A.variation)
    (β : ReceiverLegs f) (hβ : ∀ k, (selectedPlaneDirections (β k)).Perm (d k))
    (tag : t.Branch → ReceiverLegs f) (hcol : ∀ b k, (tag b k).1 = (β k).1)
    (hdir : ∀ b k, (selectedPlaneDirections (tag b k)).Perm (t.directions b k))
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) (hμ : ∑ a, μ a = 0) :
    (∑ b : t.Branch, receiverAlt α μ (fun γ q =>
      if γ = tag b then
        receiverLeaf D (ζ⁻¹ ^ (f / 2) • t.measure nativePositionTrimGeometryP A b)
          (selectedPlaneDirections ∘ tag b) q else 0)) =
    ζ⁻¹ ^ (f / 2) * receiverAlt α μ (fun γ q =>
      if γ = β then
        receiverLeaf D A (selectedPlaneDirections ∘ γ) q -
          receiverLocal D (selectedPlaneDirections ∘ γ) A q
      else 0) := by
  unfold receiverAlt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hq : ∑ a, (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) a = 0 :=
    (Equiv.sum_comp (Equiv.sumCongr π (Equiv.refl (Fin 0))) μ).trans hμ
  generalize μ ∘ Equiv.sumCongr π (Equiv.refl (Fin 0)) = q at hq ⊢
  beta_reduce
  simp only [sum_indicator_mul_single]
  have hcol' (b : t.Branch) :
      (if (fun k => (tag b k).1) = α ∘ π then (1 : ℂ) else 0) =
        if (fun k => (β k).1) = α ∘ π then (1 : ℂ) else 0 := by
    rw [show (fun k => (tag b k).1) = fun k => (β k).1 from funext (hcol b)]
  have hTrim := receiverTrim_leaf D t A h₂ q hq
  have hBranch (b : t.Branch) :
      receiverLeaf D (ζ⁻¹ ^ (f / 2) • t.measure nativePositionTrimGeometryP A b)
        (selectedPlaneDirections ∘ tag b) q =
      ζ⁻¹ ^ (f / 2) * receiverLeaf D (t.measure nativePositionTrimGeometryP A b)
        (t.directions b) q :=
    (receiverLeaf_smul' D _ _ _ q).trans
      (congrArg _ (receiverLeaf_directionPerm D _ _ _ (fun l => hdir b l) q))
  have hRet : receiverLeaf D A (selectedPlaneDirections ∘ β) q -
        receiverLocal D (selectedPlaneDirections ∘ β) A q =
      receiverLeaf D A d q - receiverLocal D d A q :=
    congrArg₂ (· - ·) (receiverLeaf_directionPerm D A _ _ hβ q)
      (receiverLocal_directionPerm D A _ _ hβ q)
  simp only [hcol', hBranch, hRet, ← hTrim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The ordinary cut coefficient in the form used by the conserved cut remainder. -/
theorem ordCutAt_eq (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (p : OrdCutIndex) :
    finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
      U p.2 =
    (finiteWindowGroupedCut p.2.1 p.2.2).coefficient (nativePositionShellGeometryP D g j) 0
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (noSource p.1)
      (fun i => U (p.2.1 i).1.val 0 (p.2.1 i).2 Fin.elim0) (fun _ => 1)
      (((p.1+1 : ℕ) : ℂ)⁻¹) := by
  have hSrc : (Fin.elim0 : Fin 0 → Σ _ : Fin (p.1+1), Fin 0) = noSource p.1 :=
    Subsingleton.elim _ _
  unfold finiteWindowGroupedOrdinaryCutAt
  rw [hSrc, Nat.cast_add, Nat.cast_one]
  rfl

theorem receiverAlt_ite_dirs {f : ℕ} (α : Fin f → Bool × Bool)
    (μ : Slots f 0 → Plane) (β : ReceiverLegs f) (X : (Fin f → List (Fin 2)) → (Slots f 0 → Plane) → ℂ) :
    receiverAlt α μ (fun γ q => if γ = β then X (selectedPlaneDirections ∘ γ) q else 0) =
    receiverAlt α μ (fun γ q => if γ = β then X (selectedPlaneDirections ∘ β) q else 0) := by
  classical
  refine congrArg (receiverAlt α μ) (funext fun γ => funext fun q => ?_)
  split_ifs with h
  · subst h
    rfl
  · rfl

theorem selectedPlaneDirections_receiverJet_perm (c : Bool × Bool) (d : List (Fin 2))
    (h : d.length ≤ 2) : (selectedPlaneDirections (c, receiverJet d h)).Perm d :=
  List.perm_iff_count.mpr fun i => receiverJet_counts c d h i

open Classical in
/-- The Taylor branches of an ordinary cut give the outgoing divisor power times the cut
remainder. -/
theorem ordCut_branches (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (a : NativePositionLocalLabel 0 → ℂ) (ζ : ℂ) (p : OrdCutIndex)
    [IsFiniteMeasure (finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U p.2).variation]
    (h₂ : ∀ x y, Integrable (fun z : Pos (ordCut p).degree 0 => ‖z x - z y‖ ^ 2)
      (finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U p.2).variation)
    (α : Fin (ordCut p).degree → Bool × Bool) (μ : Slots (ordCut p).degree 0 → Plane)
    (hμ : ∑ x, μ x = 0) :
    ∑ t : (ordTrim p).Branch, receiverAlt α μ (fun γ q =>
      if γ = rowsTag ordLab (ordCut p).degree ⟨.inl ⟨p, t⟩, rfl⟩ then
        receiverLeaf D (rowsRow ordLab (ordRow (nativePositionShellGeometryPAtRatio D j
          (nativeStepRatio D g j)) ζ U a) (ordCut p).degree ⟨.inl ⟨p, t⟩, rfl⟩)
          (selectedPlaneDirections ∘ rowsTag ordLab (ordCut p).degree ⟨.inl ⟨p, t⟩, rfl⟩) q
      else 0) =
    ζ⁻¹ ^ ((ordCut p).degree / 2) * packet9RouteB_ordinaryCutRemainder D g j U p α μ := by
  let K := ordCut p
  let β : ReceiverLegs K.degree := fun l =>
    let b := K.pick (.inr (.inr l)); (p.2.1 b.1).2 b.2
  have hβ : ∀ k, (selectedPlaneDirections (β k)).Perm
      (K.directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) k) := fun k => List.Perm.refl _
  have hcol : ∀ (t : (ordTrim p).Branch) k,
      ((rowsTag ordLab K.degree ⟨.inl ⟨p, t⟩, rfl⟩) k).1 = (β k).1 := fun t k => rfl
  have hdir : ∀ (t : (ordTrim p).Branch) k,
      (selectedPlaneDirections ((rowsTag ordLab K.degree ⟨.inl ⟨p, t⟩, rfl⟩) k)).Perm
        ((ordTrim p).directions t k) := fun t k =>
    selectedPlaneDirections_receiverJet_perm _ _ _
  have h := trimBranches_alt D ζ (ordTrim p)
    (finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U p.2) h₂ β hβ
    (fun t => rowsTag ordLab K.degree ⟨.inl ⟨p, t⟩, rfl⟩) hcol hdir α μ hμ
  refine h.trans (congrArg (ζ⁻¹ ^ (K.degree / 2) * ·) ?_)
  unfold packet9RouteB_ordinaryCutRemainder
  dsimp only
  rw [ordCutAt_eq D g j U p]
  exact receiverAlt_ite_dirs α μ β (fun d q => receiverLeaf D _ d q - receiverLocal D d _ q)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

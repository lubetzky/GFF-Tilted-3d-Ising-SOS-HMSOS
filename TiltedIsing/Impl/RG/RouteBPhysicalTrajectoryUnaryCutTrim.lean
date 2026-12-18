-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryCutIndex
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryPreparedKinetic

/-! # The Taylor branches of one cut in the alternated action

For a one-mark cut `p` of finite variation and finite second moments, the signed sum over its
Taylor branches of the alternated reads, each at the receiving label of its branch, is the outgoing
divisor to the power `f/2` times the alternated remainder of the cut at its retained legs. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The retained legs of a cut have the derivative counts of its directions. -/
theorem markedCut_retainedLegs_directionPerm (col : Fin 1 → Fin 3) (p : MarkedSuccessor.Cut)
    (k : Fin (MarkedSuccessor.cut p).degree) :
    (selectedPlaneDirections
      ((routeBPhysicalCutLabel col (markedCutEquiv p)).2.1 k)).Perm
      ((MarkedSuccessor.cut p).directions (MarkedSuccessor.inputDirs p) k) := by
  refine List.perm_iff_count.mpr fun i => ?_
  exact receiverJet_counts _ _ _ i

/-- The receiving label of a Taylor branch of a cut. -/
@[expose] noncomputable def markedBranchTag (p : MarkedSuccessor.Cut) (b : (MarkedSuccessor.trim p).Branch) :
    ReceiverLegs (MarkedSuccessor.cut p).degree :=
  (MarkedSuccessor.word (.inl ⟨p,b⟩)).2

/-- The Taylor-branch row of a cut, with the degree of the cut. -/
@[expose] noncomputable def markedBranchRow (G : NativePositionShellGeometry) (ζ : ℂ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (p : MarkedSuccessor.Cut)
    (b : (MarkedSuccessor.trim p).Branch) : VM (MarkedSuccessor.cut p).degree 1 :=
  MarkedSuccessor.row G nativePositionTrimGeometryP ζ U col (.inl ⟨p,b⟩)

/-- Evaluation of a signed single-label alternation. -/
theorem sum_indicator_mul_single {ι : Type*} {_ : Fintype ι} (c : ι → ℂ) (t : ι)
    {dec : ∀ γ : ι, Decidable (γ = t)} (v : ι → ℂ) :
    ∑ γ, c γ * (@ite _ (γ = t) (dec γ) (v γ) 0) = c t * v t := by
  rw [Finset.sum_eq_single t]
  · rw [@ite_eq_left_of_eq_true _ _ (dec t) _ _ (eq_self _)]
  · intro γ _ hγ
    rw [@ite_eq_right_of_eq_false _ _ (dec γ) _ _ (eq_false hγ), mul_zero]
  · simp

open Classical in
/-- The signed Taylor branches of a cut of finite variation and finite second moments give, in the
alternated action at conserved momenta, the outgoing divisor power times the remainder of the cut
at its retained legs. -/
theorem unaryCut_branches_alt (D : AdaptedInfraredCutoffData)
    (G : NativePositionShellGeometry) (ζ : ℂ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (p : MarkedSuccessor.Cut)
    [IsFiniteMeasure (MarkedSuccessor.raw G U col p).variation]
    (h₂ : ∀ a b, Integrable (fun x : Pos (MarkedSuccessor.cut p).degree 1 => ‖x a - x b‖ ^ 2)
      (MarkedSuccessor.raw G U col p).variation)
    (α : Fin (MarkedSuccessor.cut p).degree → Bool × Bool)
    (μ : Slots (MarkedSuccessor.cut p).degree 1 → Plane) (hμ : ∑ a, μ a = 0) :
    (∑ b : (MarkedSuccessor.trim p).Branch, receiverAlt α μ (fun γ q =>
      if γ = markedBranchTag p b then
        receiverLeaf D (markedBranchRow G ζ U col p b)
          (selectedPlaneDirections ∘ γ) q else 0)) =
    ζ⁻¹ ^ ((MarkedSuccessor.cut p).degree / 2) * receiverAlt α μ (fun γ q =>
      if γ = (routeBPhysicalCutLabel col (markedCutEquiv p)).2.1 then
        receiverLeaf D (MarkedSuccessor.raw G U col p) (selectedPlaneDirections ∘ γ) q -
          receiverLocal D (selectedPlaneDirections ∘ γ) (MarkedSuccessor.raw G U col p) q
      else 0) := by
  set A := MarkedSuccessor.raw G U col p with hA
  set β : ReceiverLegs (MarkedSuccessor.cut p).degree :=
    (routeBPhysicalCutLabel col (markedCutEquiv p)).2.1 with hβ
  unfold receiverAlt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hq : ∑ a, (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin 1))) a = 0 :=
    (Equiv.sum_comp (Equiv.sumCongr π (Equiv.refl (Fin 1))) μ).trans hμ
  generalize μ ∘ Equiv.sumCongr π (Equiv.refl (Fin 1)) = q at hq ⊢
  beta_reduce
  simp only [sum_indicator_mul_single]
  have hcol (b : (MarkedSuccessor.trim p).Branch) :
      (if (fun k => (markedBranchTag p b k).1) = α ∘ π then (1 : ℂ) else 0) =
        if (fun k => (β k).1) = α ∘ π then (1 : ℂ) else 0 := rfl
  have hTrim := receiverTrim_leaf D (MarkedSuccessor.trim p) A h₂ q hq
  have hBranch (b : (MarkedSuccessor.trim p).Branch) :
      receiverLeaf D (markedBranchRow G ζ U col p b)
        (selectedPlaneDirections ∘ markedBranchTag p b) q =
      ζ⁻¹ ^ ((MarkedSuccessor.cut p).degree / 2) *
        receiverLeaf D ((MarkedSuccessor.trim p).measure nativePositionTrimGeometryP A b)
          ((MarkedSuccessor.trim p).directions b) q :=
    (receiverLeaf_smul' D (ζ⁻¹ ^ ((MarkedSuccessor.cut p).degree / 2))
      ((MarkedSuccessor.trim p).measure nativePositionTrimGeometryP A b)
      (selectedPlaneDirections ∘ markedBranchTag p b) q).trans
      (congrArg _ (receiverLeaf_directionPerm D _ _ _ (fun l =>
        MarkedSuccessor.directionPerm (.inl ⟨p,b⟩) l) q))
  have hRet : receiverLeaf D A (selectedPlaneDirections ∘ β) q -
        receiverLocal D (selectedPlaneDirections ∘ β) A q =
      receiverLeaf D A ((MarkedSuccessor.cut p).directions (MarkedSuccessor.inputDirs p)) q -
        receiverLocal D ((MarkedSuccessor.cut p).directions (MarkedSuccessor.inputDirs p)) A q :=
    congrArg₂ (· - ·)
      (receiverLeaf_directionPerm D A _ _ (markedCut_retainedLegs_directionPerm col p) q)
      (receiverLocal_directionPerm D A _ _ (markedCut_retainedLegs_directionPerm col p) q)
  conv_rhs => rw [Finset.sum_eq_single β (fun γ _ hγ => by simp [hγ]) (by simp)]
  simp only [ite_true]
  simp only [hcol, hBranch, hRet, ← hTrim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryLocalRows
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryOccurrence
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryAction
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Decomposition of the ordinary successor action

The alternated action of the ordinary successor is the outgoing divisor power times the
conserved exterior remainder of the cut table, plus the alternated read of the restored Dirac
rows. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

theorem ordRows_actionDecomp (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (X Y' V : SelectedPlaneWords) (a' : NativePositionLocalLabel 0 → ℂ)
    (hz1 : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2)
    (hW : RouteBKeptWeightedOrdinaryCutMass D g j X)
    (hstep : StagedOrdinaryGroupedPlaneStep D (nativeStepRatio D (g : ℂ) j)
      (1 + nativeStepRatio D (g : ℂ) (j+1)) j X a' (fun q => Y' q.1 0 q.2.1 q.2.2))
    {f : ℕ} (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0)
    (hCut : HasSum (fun q : {q : OrdCutIndex // (ordCut q).degree = f} =>
        packet9RouteB_ordinaryCutRemainder D g j X q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
      (receiverAlt α μ (fun β q => receiverLeaf D (V f 0 β Fin.elim0) (selectedPlaneDirections ∘ β) q -
        receiverLocal D (selectedPlaneDirections ∘ β) (V f 0 β Fin.elim0) q))) :
    receiverAction D Y' Fin.elim0 α μ =
      (1 + nativeStepRatio D (g : ℂ) (j+1))⁻¹ ^ (f / 2) *
        (receiverAction D V Fin.elim0 α μ - receiverLocalAction D V Fin.elim0 α μ) +
      ∑' l : {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = f},
        ordRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D (g : ℂ) j))
          (1 + nativeStepRatio D (g : ℂ) (j+1)) X a' f α μ ⟨.inr l.1, l.2⟩ := by
  have hS := (stagedOrdinaryStep_iff D _ _ j X a' _).mp hstep
  obtain ⟨κ₁, a₁, hκ₁, ha₁, hmass⟩ := hW
  have hF := rows_hasSum D ordLab (ordRow (nativePositionShellGeometryPAtRatio D j
    (nativeStepRatio D (g : ℂ) j)) (1 + nativeStepRatio D (g : ℂ) (j+1)) X a') Y' f
    (ordRows_fibreMass D g j X hz1 ⟨κ₁, a₁, hκ₁, ha₁, hmass⟩ a') hS α μ
  have hF' : HasSum (ordRowRead D (nativePositionShellGeometryPAtRatio D j
      (nativeStepRatio D (g : ℂ) j)) (1 + nativeStepRatio D (g : ℂ) (j+1)) X a' f α μ)
      (receiverAction D Y' Fin.elim0 α μ) := hF
  obtain ⟨a₂, ha₂, hv⟩ := ordRows_split _ hF'
  have hCutEq : ∀ p : {p : OrdCutIndex // (ordCut p).degree = f},
      ∑ t : (ordTrim p.1).Branch, ordRowRead D (nativePositionShellGeometryPAtRatio D j
        (nativeStepRatio D (g : ℂ) j)) (1 + nativeStepRatio D (g : ℂ) (j+1)) X a' f α μ
          ⟨.inl ⟨p.1, t⟩, p.2⟩ =
      (1 + nativeStepRatio D (g : ℂ) (j+1))⁻¹ ^ (f / 2) *
        packet9RouteB_ordinaryCutRemainder D g j X p.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) p.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) p.property.symm) μ) := by
    intro p
    obtain ⟨hfin, hsq⟩ := ordCut_finite_secondMoments D g j X κ₁ a₁ hκ₁ ha₁ hmass p.1
    haveI := hfin
    exact ordRows_cut_branches D g j X a' (1 + nativeStepRatio D (g : ℂ) (j+1)) p.1 p.2 hsq α μ hμ
  have ha₂' := ha₂.unique ((hCut.mul_left ((1 + nativeStepRatio D (g : ℂ) (j+1))⁻¹ ^ (f / 2))).congr_fun
    fun p => hCutEq p)
  have hCutVal : receiverAlt α μ (fun β q => receiverLeaf D (V f 0 β Fin.elim0)
      (selectedPlaneDirections ∘ β) q - receiverLocal D (selectedPlaneDirections ∘ β)
        (V f 0 β Fin.elim0) q) = receiverAction D V Fin.elim0 α μ -
          receiverLocalAction D V Fin.elim0 α μ := by
    simp only [receiverAlt, receiverAction, receiverLocalAction, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hv, ha₂', hCutVal]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

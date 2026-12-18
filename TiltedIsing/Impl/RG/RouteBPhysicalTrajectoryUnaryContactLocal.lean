-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryMarkedLocalCuts
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryRowSum
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryMarkedContactLocal
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The restored contact of a one-mark cut is its divided local part

The signed colour alternation of the restored contacts of a one-mark cut equals the outgoing
divisor times the alternated local part of the cut at its retained legs (and vanishes unless the
cut has two fields). -/

public section

open MeasureTheory Set
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Classical in
/-- The local part of a cut with `n = 2` fields at the retained legs, alternated over `n`-colourings,
is its restored contact amplitude summed over the alternation. -/
theorem contactAlt_eq_local (D : AdaptedInfraredCutoffData) {n : ℕ} (hn : n = 2)
    {dirs : Fin n → List (Fin 2)} (t : NativePositionTrim n 1 dirs) (c : Fin n → Bool × Bool)
    (ζ : ℂ) (U : VectorMeasure ((Fin n ⊕ Fin 1) → ℝ × ℝ) ℂ) (β : ReceiverLegs n)
    (hβ : (fun k => (β k).1) = c)
    (hdir : ordinaryJetOrder (selectedPlaneDirections ∘ β) = ordinaryJetOrder dirs)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 1 → Plane) :
    ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) *
      nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP c ζ U (α ∘ σ) =
    ζ⁻¹ * receiverAlt (cast (congrArg (fun n => Fin n → Bool × Bool) hn.symm) α)
      (cast (congrArg (fun n => Slots n 1 → Plane) hn.symm) μ)
      (fun γ k => if γ = β then receiverLocal D (selectedPlaneDirections ∘ β) U k else 0) := by
  subst hn
  subst hβ
  simp only [cast_eq]
  rw [marked_contactAmplitude_alternation_eq_local, receiverAlt_localMarked, hdir]

open Classical in
/-- The restored contacts of a one-mark cut, alternated over the colourings of the two local
fields, are the outgoing divisor times the alternated local part of the cut. -/
theorem marked_cutContact_alternation (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (p : MarkedSuccessor.Cut)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 1 → Plane) :
    ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) * finiteWindowMarkedContactAt
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) nativePositionTrimGeometryP
      (1 + nativeStepRatio D g (j+1)) U col (α ∘ σ) p =
    if h : (MarkedSuccessor.cut p).degree = 2 then
      (1 + nativeStepRatio D g (j+1))⁻¹ * routeB_allocatedCutLocal D g j U (markedCutEquiv p) col
        (cast (congrArg (fun n => Fin n → Bool × Bool) h.symm) α)
        (cast (congrArg (fun n => Slots n 1 → Plane) h.symm) μ)
    else 0 := by
  by_cases h : (MarkedSuccessor.cut p).degree = 2
  · rw [dif_pos h]
    have hβ := routeB_physicalCutLabel_eq_retainedLegs col (markedCutEquiv p)
    have hc : (fun k => (((routeBPhysicalCutLabel col (markedCutEquiv p)).2.1) k).1) =
        (MarkedSuccessor.cut p).colors := rfl
    have hdir : ordinaryJetOrder (selectedPlaneDirections ∘
        (routeBPhysicalCutLabel col (markedCutEquiv p)).2.1) =
        ordinaryJetOrder ((MarkedSuccessor.cut p).directions (MarkedSuccessor.inputDirs p)) :=
      Finset.sum_congr rfl fun k _ => (markedCut_retainedLegs_directionPerm col p k).length_eq
    have key := contactAlt_eq_local D h
      ((MarkedSuccessor.cut p).trim (MarkedSuccessor.inputDirs p) (nativePositionSourceDegree_le 1))
      (MarkedSuccessor.cut p).colors (1 + nativeStepRatio D g (j+1))
      (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U col p)
      (routeBPhysicalCutLabel col (markedCutEquiv p)).2.1 hc hdir α μ
    unfold finiteWindowMarkedContactAt routeB_allocatedCutLocal
    dsimp only
    convert key using 3
    all_goals first | rfl | skip
    apply heq_of_eq
    funext γ k
    split_ifs with h1 h2 h2
    · subst h1
      rw [hβ, markedRaw_eq_physicalRaw]
      rfl
    · exact absurd (h1.trans hβ.symm) h2
    · exact absurd (h2.trans hβ) h1
    · rfl
  · rw [dif_neg h]
    unfold finiteWindowMarkedContactAt
    dsimp only
    exact (marked_contactAmplitude_alternation_degree _ _ _ _ α).trans (dif_neg h)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

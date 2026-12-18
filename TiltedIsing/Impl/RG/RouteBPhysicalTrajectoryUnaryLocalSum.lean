-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryContactLocal
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryContactSummable
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The Dirac rows of the unary successor are the divided local part -/

public section

open MeasureTheory Set
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The local-label rows of the one-mark successor, summed, equal the outgoing divisor times the
signed setwise sum of the local parts of the original cuts. -/
theorem unaryDirac_eq_local (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (hM : 1 ≤ M)
    (hPrice : RouteBKeptRawCutPriceOne D g j M U)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 1 → Plane) {v : ℂ}
    (hLoc : HasSum (fun q : {q : RouteBAllocatedCut (0 + 1) //
          (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree = 2} =>
        routeB_allocatedCutLocal D g j U q.val col
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n (0 + 1) → Plane) q.property.symm) μ)) v) :
    ∑' l : {l : NativePositionLocalLabel 1 // nativePositionLocalWordLabels.degree 1 l = 2},
        unaryRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
          (1 + nativeStepRatio D g (j+1)) U col 2 α μ ⟨.inr l.1, l.2⟩ =
      (1 + nativeStepRatio D g (j+1))⁻¹ * v := by
  set G := nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j) with hG
  set ζ : ℂ := 1 + nativeStepRatio D g (j+1) with hζ
  have hb : ∑' l : {l : NativePositionLocalLabel 1 // nativePositionLocalWordLabels.degree 1 l = 2},
      unaryRowRead D G ζ U col 2 α μ ⟨.inr l.1, l.2⟩ = ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) *
        ∑' p, finiteWindowMarkedContactAt G nativePositionTrimGeometryP ζ U col (α ∘ σ) p := by
    rw [← unaryRows_local_sum D G ζ U col α μ]
    refine Eq.trans ((Equiv.subtypeUnivEquiv (p := fun l : NativePositionLocalLabel 1 =>
      nativePositionLocalWordLabels.degree 1 l = 2) (fun l => rfl)).tsum_eq
      (fun l : NativePositionLocalLabel 1 => unaryRowRead D G ζ U col 2 α μ ⟨.inr l, rfl⟩)) ?_
    exact tsum_fintype _
  rw [hb]
  have hLoc' := ((markedCutEquiv.subtypeEquiv (fun p => Iff.rfl)).hasSum_iff).mpr hLoc
  have hpos : ∀ p : {p : MarkedSuccessor.Cut // (MarkedSuccessor.cut p).degree = 2},
      ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) *
        finiteWindowMarkedContactAt G nativePositionTrimGeometryP ζ U col (α ∘ σ) p.1 =
      ζ⁻¹ * routeB_allocatedCutLocal D g j U (markedCutEquiv p.1) col
        (cast (congrArg (fun n => Fin n → Bool × Bool) p.2.symm) α)
        (cast (congrArg (fun n => Slots n 1 → Plane) p.2.symm) μ) := by
    intro p
    have := marked_cutContact_alternation D g j U col p.1 α μ
    rwa [dif_pos p.2] at this
  have h1 : HasSum (fun p : {p : MarkedSuccessor.Cut // (MarkedSuccessor.cut p).degree = 2} =>
      ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) *
        finiteWindowMarkedContactAt G nativePositionTrimGeometryP ζ U col (α ∘ σ) p.1)
      (ζ⁻¹ * v) := by
    refine HasSum.congr_fun (hLoc'.mul_left ζ⁻¹) fun p => ?_
    exact hpos p
  have hsupp : Function.support (fun p : MarkedSuccessor.Cut => ∑ σ : Equiv.Perm (Fin 2),
      (σ.sign : ℂ) * finiteWindowMarkedContactAt G nativePositionTrimGeometryP ζ U col (α ∘ σ) p)
      ⊆ {p | (MarkedSuccessor.cut p).degree = 2} := by
    intro p hp
    by_contra hne
    apply hp
    have := marked_cutContact_alternation D g j U col p α μ
    rw [dif_neg (show ¬ (MarkedSuccessor.cut p).degree = 2 from hne)] at this
    exact this
  have h2 := (hasSum_subtype_iff_of_support_subset hsupp).mp h1
  exact diracWeights_alternated_eq_of_hasSum
    (fun (p : MarkedSuccessor.Cut) l => finiteWindowMarkedContactAt G nativePositionTrimGeometryP
      ζ U col l p) (fun l => markedContacts_summable_of_priceOne D g j M U col hM hPrice l) α h2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

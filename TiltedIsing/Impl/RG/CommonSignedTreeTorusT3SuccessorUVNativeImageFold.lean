-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongReceiving
import Mathlib.Tactic

/-! # The signed mode sum at the original image window -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- At a fixed native history, the admissible Fourier assignments leave
one signed contribution per outgoing-colour-compatible image tuple. -/
theorem uvJointOutgoingModeFibre_eq_nativeRows
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d n : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
    (p : Fin n → Fin (Fintype.card X[T]) × Fin 2)
    (α : Fin n → Fin 4) (x : Fin n → Q[T])
    (W : Finset (Fin n → UVOutgoingImageAddress images)) (B : ℂ) :
    let I := {u : Fin n → Fin (2*G.modes) // ∀ i, physicalT3AssignedSlotLabel G (u i) = α i}
    (∑ u : I, (B * ∏ i, physicalT3AssignedSlotSiteCoefficient G (u.val i) (x i)) *
      uvJointOutgoingTest G S O cut r out 0 o p u.val W) =
      B * ∑ z ∈ W.filter (fun z => ∀ i, (out (z i).1).2 = decide ((p i).2 = 0)),
        (∏ i, physicalT3UVReceivingCoefficient G S O 0 (p i).2 (out (z i).1).1 (α i) (x i)) *
        (∏ i, physicalT3OuterSiteLine cut G.twist r (p i).2
          (o (rgBerezinCoordinateIndex T (p i).1)) (o (out (z i).1).1) (z i).2.val) := by
  intro I
  let row (u : Fin n → Fin (2*G.modes)) :=
    (B * ∏ i, physicalT3AssignedSlotSiteCoefficient G (u i) (x i)) *
      uvJointOutgoingTest G S O cut r out 0 o p u W
  have hfilter : (∑ u : I, row u.val) =
      ∑ u, if ∀ i, physicalT3AssignedSlotLabel G (u i) = α i then row u else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun u => Finset.mem_filter_univ u) row).symm
  change (∑ u : I, row u.val) = _
  rw [hfilter]
  refine (uvJointOutgoingTest_sum_modes_eq_siteReadout G S O cut r out 0 o p α x W B).trans ?_
  apply congrArg (B * ·)
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  simp only [uvRetainedImageEntry_siteReadout_eq_receivingCoefficient]
  by_cases hz : ∀ i, (out (z i).1).2 = decide ((p i).2 = 0)
  · rw [ite_eq_left hz, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [ite_eq_left (hz i)]
    exact mul_comm _ _
  · rw [ite_eq_right hz]
    obtain ⟨i, hi⟩ := not_forall.mp hz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalReceiverMass
import Mathlib.Tactic

/-! # Exact transport between ordered principal pins and quotient vertices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge PhysicalT3Successor
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The ordered exterior labels use tag zero for the black vertex. -/
@[expose] noncomputable def uvPrincipalEmitterEquiv (T : RGTorusShape) :
    (Fin (Fintype.card X[T]) × Fin 2) ≃ QuotientHexVertex (rgPeriodLattice T.basis) :=
  (rgBerezinCoordinateIndex T).prodCongr ((Equiv.swap 0 1).trans finTwoEquiv)

@[simp] theorem uvPrincipalEmitterEquiv_apply (T : RGTorusShape)
    (p : Fin (Fintype.card X[T]) × Fin 2) :
    uvPrincipalEmitterEquiv T p = (rgBerezinCoordinateIndex T p.1, decide (p.2 = 0)) := by
  rcases p with ⟨q, c⟩
  refine Prod.ext rfl ?_
  change ((Equiv.swap (0 : Fin 2) 1).trans finTwoEquiv) c = decide (c = 0)
  fin_cases c <;> decide

/-- The pinned slot is transported without pooling the two colours. -/
theorem uvSmallTuple_emitter_eq_principalEmitter
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape} {k : ℕ}
    (j : UVSmallTupleCarrier D T k) (r : Fin j.2.val.degree) :
    (j.2.val.emitter r).2 =
      uvPrincipalEmitterEquiv T (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val r) := by
  rw [uvPrincipalEmitterEquiv_apply]
  exact uvTupleEmitter_eq_label j.2.val r (fun _ => 0)

/-- At receiver zero the row weight measures the same distance as the rooted activity. -/
theorem uvPrincipalEmitterEquiv_distance (T : RGTorusShape)
    (p : Fin (Fintype.card X[T]) × Fin 2) :
    uvSectionEmitterDistance T 0 (uvPrincipalEmitterEquiv T p) =
      uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p 0 := by
  rw [uvFieldPrincipalOutgoingLength_zero, uvPrincipalEmitterEquiv_apply]
  simp [uvSectionEmitterDistance, firstIntegrationLatticeLength, rgIntegerDisplacement]

/-- The summable receiver-zero pin budget reindexes to the coloured quotient
vertices required by the rooted BBF bound. -/
theorem uvPrincipalEmitter_tsum_pin (T : RGTorusShape)
    (pin : (Fin (Fintype.card X[T]) × Fin 2) → ℝ) (hp : ∀ p, 0 ≤ pin p)
    (a s : ℝ) :
    (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      ENNReal.ofReal (Real.exp (a * Real.sqrt (s * (uvSectionEmitterDistance T 0 x + 1)))) *
        ENNReal.ofReal (pin ((uvPrincipalEmitterEquiv T).symm x))) =
      ENNReal.ofReal (∑ p, pin p * Real.exp (a * Real.sqrt (s *
        (uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p 0 + 1)))) := by
  rw [← (uvPrincipalEmitterEquiv T).tsum_eq, tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Equiv.symm_apply_apply, uvPrincipalEmitterEquiv_distance,
      mul_comm, ENNReal.ofReal_mul (hp p)]
  · intro p _
    exact mul_nonneg (hp p) (Real.exp_nonneg _)

end TiltedIsing.Impl.RG.Packet3

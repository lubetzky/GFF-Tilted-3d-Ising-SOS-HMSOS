-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularWords
import Mathlib.Tactic

/-! # The physical lift of the quotient-ordered vacuum occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- The permutation from quotient slots to the original paired slots
provides the lift used in the planar cutoff evaluator. It preserves the
colour test and the actual endpoint membership at each original slot. -/
theorem vacuumPlanar_regularProjection_originalPositions
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (q v).map id Subtype.val = (P v).project T (hi v)) :
    let A := vacuumBarePlanarWords P
    let Q := physicalTorusOuterWords q
    ∃ E : Fin (Fintype.card (FirstTreeInputSlot Q)) ≃ Fin (Fintype.card (FirstTreeInputSlot A)),
      ∀ j,
        let v := (firstTreeInputWordFamily Q).owner j
        let x := firstTreeInputSlotLabel A (E j)
        let label := firstTreeInputSlotLabel Q j
        (firstTreeInputWordFamily A).owner (E j) = v ∧
        (x.1 : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T label.1 ∧
        x.2 = decide (label.2 = 0) ∧
        x ∈ (P v).support := by
  intro A Q
  obtain ⟨E,hE⟩ := vacuumPlanar_regularProjection_occurrenceEquiv q P hi hp
  refine ⟨E,?_⟩
  intro j v x label
  obtain ⟨ho,hl⟩ := hE j
  refine ⟨ho,?_,?_,?_⟩
  · have h := congrArg Prod.fst hl
    change (rgBerezinCoordinateIndex T).symm (x.1 : HexCoord ⧸ rgPeriodLattice T.basis) = label.1 at h
    exact ((rgBerezinCoordinateIndex T).symm_apply_eq).mp h
  · have h := congrArg Prod.snd hl
    change (if x.2 then (0 : Fin 2) else 1) = label.2 at h
    rw [← h]
    cases hx : x.2 <;> simp [hx]
  · have hx : x ∈ A ((firstTreeInputWordFamily A).owner (E j)) := List.get_mem _ _
    rw [ho] at hx
    exact (vacuumPlanar_bareWords_mem_iff_support P _ x).mp hx

end TiltedIsing.Impl.RG.Packet3


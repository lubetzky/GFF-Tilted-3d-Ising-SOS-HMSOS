-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocationWord
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation

/-! # The ordered source-position fibres of a complete allocation -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Split the global labelled source positions into the original ordered slots
of each child. Both the profile product and the native allocated word read
through the same choice of positions. -/
theorem routeB_allocationPositions_transport
    {m r : ℕ} (owner : Fin m → Fin r) (A : Fin m → Pt → ℂ)
    (c : Fin m → Fin 3) :
    let e (i : Fin r) := item5AllocationSlotsEquiv owner i
    let split : (Fin m → Pt) ≃ ((i : Fin r) → Fin (item5AllocationSlots owner i).length → Pt) :=
      Equiv.piCongrFiberwise (fun i => Equiv.arrowCongr (e i).symm (Equiv.refl Pt))
    ∀ x : Fin m → Pt,
      (∏ i, ∏ j, A ((e i j).val) (split x i j)) = ∏ j, A j (x j) ∧
      ∀ i, sourceAllocatedDirections owner (fun j => ((x j, c j) : CoefficientRgEdge)) i =
        List.ofFn (fun j => ((split x i j, c ((e i j).val)) : CoefficientRgEdge)) := by
  classical
  intro e split x
  have hx (i : Fin r) (j : Fin (item5AllocationSlots owner i).length) :
      split x i j = x (e i j).val := rfl
  refine ⟨?_, fun i => ?_⟩
  · simp only [hx]
    calc
      _ = ∏ i, ∏ j : {j : Fin m // owner j = i}, A j.val (x j.val) := by
        apply Finset.prod_congr rfl
        intro i _
        exact Fintype.prod_equiv (e i) _ _ (fun _ => rfl)
      _ = _ := Fintype.prod_fiberwise owner (fun j => A j (x j))
  · let v (j : Fin m) : CoefficientRgEdge := (x j, c j)
    have hSlots : sourceAllocatedDirections owner v i =
        (item5AllocationSlots owner i).map (fun j => v j.val) := by
      rw [sourceAllocatedDirections, List.ofFn_eq_map, List.filterMap_map,
        item5AllocationSlots, List.map_filterMap]
      congr 1
      funext j
      by_cases h : owner j = i <;> simp [h]
    rw [hSlots, ← List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext j
    rw [hx]
    rfl

end TiltedIsing.Impl.RG.Packet3
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! # The allocation fibres inherit the original source order -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Enumerate one owner's labelled source slots in the original word
order. Equal edge values keep their separate slots in this list. -/
def item5AllocationSlots {m r : ℕ} (owner : Fin m → Fin r) (i : Fin r) :
    List {j : Fin m // owner j = i} :=
  (List.finRange m).filterMap fun j =>
    if h : owner j = i then some ⟨j, h⟩ else none

theorem item5AllocationSlots_nodup {m r : ℕ} (owner : Fin m → Fin r) (i : Fin r) :
    (item5AllocationSlots owner i).Nodup := by
  unfold item5AllocationSlots
  apply List.Nodup.filterMap _ (List.nodup_finRange m)
  intro a b s ha hb
  by_cases hₐ : owner a = i <;> by_cases hᵦ : owner b = i <;> simp [hₐ, hᵦ] at ha hb
  exact congrArg Subtype.val (ha.trans hb.symm)

theorem item5AllocationSlots_mem {m r : ℕ} (owner : Fin m → Fin r) (i : Fin r)
    (j : {l : Fin m // owner l = i}) :
    j ∈ item5AllocationSlots owner i := by
  exact List.mem_filterMap.mpr ⟨j.val, List.mem_finRange j.val, by simp [j.property]⟩

/-- The exact list passed to the signed child coefficient is obtained
by projecting the allocation fibre in occurrence order. -/
theorem item5_subword_eq_allocationSlots {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin r) (i : Fin r) :
    subword e owner i = (item5AllocationSlots owner i).map (fun j => e.get j.val) := by
  rw [subword, List.ofFn_eq_map, List.filterMap_map, item5AllocationSlots, List.map_filterMap]
  congr 1
  funext j
  by_cases h : owner j = i <;> simp [h]

/-- The local ordered source slots correspond bijectively to the
global occurrences allocated to this child. -/
def item5AllocationSlotsEquiv {m r : ℕ} (owner : Fin m → Fin r) (i : Fin r) :
    Fin (item5AllocationSlots owner i).length ≃ {j : Fin m // owner j = i} :=
  List.Nodup.getEquivOfForallMemList _ (item5AllocationSlots_nodup owner i)
    (item5AllocationSlots_mem owner i)

end TiltedIsing.Impl.RG.Packet3

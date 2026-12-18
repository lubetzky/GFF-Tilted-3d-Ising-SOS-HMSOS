-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessConnected

/-! # Translation of exceptional orientation counts -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A tile shift preserves the number of tiles in each orientation class. -/
theorem interfaceWitness_orientation_count_shift {n a b : ℕ+}
    (z : HexCoord) (W : Finset (PeriodicTile n a b)) (i : Fin 3) :
    (({q ∈ (periodicTileFinsetShift n a b z W : Set (PeriodicTile n a b)) |
      q.2 = i}.encard : ENNReal)) =
    (({q ∈ (W : Set (PeriodicTile n a b)) | q.2 = i}.encard : ENNReal)) := by
  have heq : {q ∈ (periodicTileFinsetShift n a b z W : Set (PeriodicTile n a b)) |
      q.2 = i} = (periodicTileShift n a b z) '' {q ∈ (W : Set (PeriodicTile n a b)) |
      q.2 = i} := by
    ext q
    constructor
    · rintro ⟨hq, hi⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact ⟨p, ⟨hp, hi⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hi⟩, rfl⟩
      exact ⟨Finset.mem_map.mpr ⟨p, hp, rfl⟩, hi⟩
  rw [heq, (periodicTileShift n a b z).injective.encard_image]

end
end TiltedIsing.Impl.Transfer

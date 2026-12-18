-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateThirdPieces

/-! # Translation of third-stage cover indices -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The quotient class of a neighbouring column depends only on the column class. -/
theorem interfaceThird_neighbor_class {n a b : ℕ+} (x : Square) (j : Fin 2) :
    (QuotientAddGroup.mk (verticalNeighbor x j) : VSlot n a b) =
      QuotientAddGroup.mk x + QuotientAddGroup.mk (verticalNeighbor 0 j) := by
  rw [← QuotientAddGroup.mk_add]
  congr 1
  fin_cases j <;> simp [verticalNeighbor, Prod.ext_iff]

/-- Slot translation preserves validity of all three cover indices, including empty walls. -/
theorem interfaceThirdValid_translate {n a b : ℕ+} (S : Finset (VSlot n a b))
    (u : Square) (i : VSlot n a b × Fin 3) :
    ThirdValid (S.image (fun q => q + QuotientAddGroup.mk u))
      (i.1 + QuotientAddGroup.mk u, i.2) ↔ ThirdValid S i := by
  have himage (q : VSlot n a b) :
      q + QuotientAddGroup.mk u ∈ S.image (fun q => q + QuotientAddGroup.mk u) ↔ q ∈ S := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, he⟩
      have : p = q := add_right_cancel he
      simpa [this] using hp
    · intro hq
      exact ⟨q, hq, rfl⟩
  unfold ThirdValid
  simp only [himage, Prod.fst, Prod.snd]
  rw [interfaceThird_neighbor_class (slotRep (i.1 + QuotientAddGroup.mk u)),
    interfaceThird_neighbor_class (slotRep i.1), mk_slotRep, mk_slotRep]
  rw [show i.1 + QuotientAddGroup.mk u + QuotientAddGroup.mk (verticalNeighbor 0 (kindWall i.2)) =
    (i.1 + QuotientAddGroup.mk (verticalNeighbor 0 (kindWall i.2))) + QuotientAddGroup.mk u by
      abel]
  rw [himage]

/-- The chosen representative of a translated slot differs from the translated old
representative by a physical period. -/
theorem interfaceThird_representative_period {n a b : ℕ+}
    (u : Square) (s : VSlot n a b) :
    ∃ γ ∈ physicalLattice n a b,
      axisPlanePoint 2 γ = slotRep (s + QuotientAddGroup.mk u) - (slotRep s + u) := by
  have hq : (QuotientAddGroup.mk (slotRep (s + QuotientAddGroup.mk u)) : VSlot n a b) =
      QuotientAddGroup.mk (slotRep s + u) := by
    rw [mk_slotRep, QuotientAddGroup.mk_add, mk_slotRep]
  exact exists_physicalPeriod_of_mem_range (QuotientAddGroup.eq_iff_sub_mem.mp hq)

end
end TiltedIsing.Impl.Transfer

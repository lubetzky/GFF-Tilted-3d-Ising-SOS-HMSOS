-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessGeometry

/-! # Connectivity of translated periodic witnesses -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The quotient honeycomb graph is invariant under translation. -/
theorem interfaceWitness_shift_adj (L : AddSubgroup HexCoord) (z : HexCoord)
    (v w : QuotientHexVertex L) :
    (quotientHoneycomb L).Adj (quotientHexShift L z v) (quotientHexShift L z w) ↔
      (quotientHoneycomb L).Adj v w := by
  change (∃ i, quotientHexShift L z w = quotientNeighbor L (quotientHexShift L z v) i) ↔
    (∃ i, w = quotientNeighbor L v i)
  simp only [quotientNeighbor_shift, (quotientHexShift L z).injective.eq_iff]

/-- The translated support carries an isomorphic induced honeycomb graph. -/
def interfaceWitnessSupportIso {n a b : ℕ+} (z : HexCoord)
    (W : Finset (PeriodicTile n a b)) :
    ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)) ≃g
    ((honeycombTorus n a b).induce
      (periodicPatternSupport n a b (periodicTileFinsetShift n a b z W) : Set _)) where
  toFun x := ⟨quotientHexShift (diagonalLattice n a b) z x.1, by
    rw [interfaceWitnessSupport_finsetShift]
    exact Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun x := ⟨(quotientHexShift (diagonalLattice n a b) z).symm x.1, by
    have hmem (q : QuotientHexVertex (diagonalLattice n a b))
        (hq : q ∈ periodicPatternSupport n a b (periodicTileFinsetShift n a b z W)) :
        q ∈ (periodicPatternSupport n a b W).map
          (quotientHexShift (diagonalLattice n a b) z).toEmbedding := by
      rw [← interfaceWitnessSupport_finsetShift]
      exact hq
    have hx := hmem x.1 x.2
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
    simpa [← he] using hy⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  map_rel_iff' := by
    intro x y
    exact interfaceWitness_shift_adj _ z x.1 y.1

/-- Connectivity of the witness support is invariant under translation. -/
theorem interfaceWitnessConnected_shift {n a b : ℕ+} (z : HexCoord)
    (W : Finset (PeriodicTile n a b)) :
    ((honeycombTorus n a b).induce
      (periodicPatternSupport n a b (periodicTileFinsetShift n a b z W) : Set _)).Connected ↔
    ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)).Connected :=
  (interfaceWitnessSupportIso z W).connected_iff.symm

end
end TiltedIsing.Impl.Transfer

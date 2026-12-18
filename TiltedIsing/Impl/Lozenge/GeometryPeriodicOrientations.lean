-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClasses

/-!
# Exceptional orientations of actual quotient lozenges

The orientation budget of the proof of Proposition 3.10 [`prop:periodic-witness`] must count the unordered
lozenges used by periodic enumeration. The source small-radius regime
excludes identification of the three neighbors. This fact follows
from the actual systole, without adding a bound on the integer period.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

noncomputable section

local instance geometryPeriodicOrientationsQuotientDecidableEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) :=
  Classical.decEq _

/-- Systole greater than two makes the orientation neighbors distinct. -/
theorem quotientNeighbor_injective_of_systole (n Θ₁ Θ₂ : ℕ+)
    (hsys : 2 < flatTorusSystole n Θ₁ Θ₂)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    Function.Injective (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) v) := by
  intro i j hij
  have h := congrArg Prod.fst hij
  simp only [quotientNeighbor, add_right_inj] at h
  have heq : (QuotientAddGroup.mk (honeycombOffset i) : DiagonalTorus n Θ₁ Θ₂) =
      QuotientAddGroup.mk (honeycombOffset j) := by
    cases hv : v.2 <;> simpa [hv] using h
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp heq
  by_cases hz : honeycombOffset i - honeycombOffset j = 0
  · fin_cases i <;> fin_cases j <;> simp_all [honeycombOffset]
  · have hs := flatTorusSystole_le_period n Θ₁ Θ₂ hm hz
    have hb : coordinateLength (realHex (honeycombOffset i - honeycombOffset j)) ≤ 2 := by
      fin_cases i <;> fin_cases j <;> norm_num [honeycombOffset, coordinateLength, realHex]
    have hd := (periodDistance_comparison true (realHex (honeycombOffset i - honeycombOffset j)) 0).2
    simp only [sub_zero] at hd
    linarith

/-- In the embedded local regime, the graph-theoretic orientation
selection is exactly the selection on black-triangle/orientation codes. -/
theorem periodicOrientedTiles_tilePattern (n Θ₁ Θ₂ : ℕ+)
    (hsys : 2 < flatTorusSystole n Θ₁ Θ₂)
    (o : Fin 3) (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicOrientedTiles o (periodicTilePattern n Θ₁ Θ₂ T) =
      periodicTilePattern n Θ₁ Θ₂ (T.filter fun q => q.2 = o) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨heT, heo⟩ := Finset.mem_filter.mp he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp heT
    have hn : quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1 q.2 =
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1 o := heo
    have hqo := quotientNeighbor_injective_of_systole n Θ₁ Θ₂ hsys q.1 hn
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqo⟩, rfl⟩
  · intro he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hqT, hqo⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hqT, rfl⟩, ?_⟩
    change quotientNeighbor _ q.1 q.2 = quotientNeighbor _ q.1 o
    rw [hqo]

/-- Decoding cannot increase the exceptional selection count. -/
theorem periodicOrientedTiles_tilePattern_card_le (n Θ₁ Θ₂ : ℕ+)
    (hsys : 2 < flatTorusSystole n Θ₁ Θ₂)
    (o : Fin 3) (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (periodicOrientedTiles o (periodicTilePattern n Θ₁ Θ₂ T)).card ≤
      (T.filter fun q => q.2 = o).card := by
  rw [periodicOrientedTiles_tilePattern n Θ₁ Θ₂ hsys]
  exact Finset.card_image_le

end

end TiltedIsing.Impl.Lozenge

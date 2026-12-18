-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicDiameter
public import TiltedIsing.Impl.Probability.ConnectingUnionQuotient

/-! # The flat-metric connecting-union diameter
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The normalized integer diameter
is bounded by the number of triangles and retains a fixed fraction of
the source flat distance. This permits the labelled budget to use the
same flat metric as the geometric witness theorem, on the whole quotient.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge Metric
open scoped Classical
noncomputable section

/-- A normalized integer diameter for nonempty connected triangle unions.
The value at least one keeps the short-distance case in the budget. -/
def sosConnectionDiameter (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) : ℕ :=
  max 1 ⌊periodicCoveredDiameter n Θ₁ Θ₂ U / 4⌋₊

/-- The exact covered flat diameter of a connected triangle union is at
most its number of triangles plus three lattice units. -/
theorem sosCoveredDiameter_le_card_add_three {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hU : ((honeycombTorus n Θ₁ Θ₂).induce (U : Set _)).Connected) :
    periodicCoveredDiameter n Θ₁ Θ₂ U ≤ U.card + 3 := by
  unfold periodicCoveredDiameter
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact quotientAnchorRegion_pair_dist_le U hU
    (periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂ U hx)
    (periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂ U hy)

/-- The normalized diameter meets the exact size hypothesis of the
labelled connecting-union budget, including winding unions. -/
theorem sosConnectionDiameter_le_card {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hU : ((honeycombTorus n Θ₁ Θ₂).induce (U : Set _)).Connected) :
    sosConnectionDiameter n Θ₁ Θ₂ U ≤ U.card := by
  obtain ⟨v⟩ := hU.nonempty
  have hcard : 1 ≤ U.card := Finset.card_pos.mpr ⟨v.1,v.2⟩
  have hb := sosCoveredDiameter_le_card_add_three U hU
  have hp : 0 ≤ periodicCoveredDiameter n Θ₁ Θ₂ U / 4 := div_nonneg Metric.diam_nonneg (by norm_num)
  have hf := Nat.floor_le hp
  have hc : (1:ℝ) ≤ U.card := by exact_mod_cast hcard
  have hfloor : ⌊periodicCoveredDiameter n Θ₁ Θ₂ U / 4⌋₊ ≤ U.card := by
    have hh : (⌊periodicCoveredDiameter n Θ₁ Θ₂ U / 4⌋₊ : ℝ) ≤ U.card := by linarith
    exact_mod_cast hh
  exact max_le hcard hfloor

/-- A union joining the two source windows has normalized diameter at
least ceil(r/16), with no additive loss at short distances. -/
theorem sosConnectionDiameter_ge_radius {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ)
    (hr : r/2 ≤ periodicCoveredDiameter n Θ₁ Θ₂ U) :
    ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ U := by
  apply Nat.ceil_le.mpr
  by_cases hs : r ≤ 16
  · have hd : (1:ℝ) ≤ sosConnectionDiameter n Θ₁ Θ₂ U := by
      exact_mod_cast (le_max_left 1 ⌊periodicCoveredDiameter n Θ₁ Θ₂ U / 4⌋₊)
    linarith
  · have hf := Nat.lt_floor_add_one (periodicCoveredDiameter n Θ₁ Θ₂ U / 4)
    have hd : (⌊periodicCoveredDiameter n Θ₁ Θ₂ U / 4⌋₊ : ℝ) ≤
        sosConnectionDiameter n Θ₁ Θ₂ U := by
      exact_mod_cast (le_max_right 1 ⌊periodicCoveredDiameter n Θ₁ Θ₂ U / 4⌋₊)
    linarith

/-- Outside the bounded short-distance regime, normalized diameter
at least ceil(r/16) forces flat diameter at least r/4. -/
theorem sosCoveredDiameter_ge_of_connectionDiameter {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ)
    (hr : 16 < r) (hd : ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ U) :
    r/4 ≤ periodicCoveredDiameter n Θ₁ Θ₂ U := by
  have hceil : r/16 ≤ (⌈r/16⌉₊ : ℝ) := Nat.le_ceil _
  have hceil2 : 2 ≤ ⌈r/16⌉₊ := by
    have hh : (1:ℝ) < (⌈r/16⌉₊ : ℝ) := by linarith
    exact_mod_cast hh
  have hfloor : ⌈r/16⌉₊ ≤ ⌊periodicCoveredDiameter n Θ₁ Θ₂ U / 4⌋₊ := by
    unfold sosConnectionDiameter at hd
    omega
  have hp : 0 ≤ periodicCoveredDiameter n Θ₁ Θ₂ U / 4 := div_nonneg Metric.diam_nonneg (by norm_num)
  have hf := Nat.floor_le hp
  have hh : (⌈r/16⌉₊ : ℝ) ≤ ⌊periodicCoveredDiameter n Θ₁ Θ₂ U / 4⌋₊ := by exact_mod_cast hfloor
  linarith

end
end TiltedIsing.Impl.Sos
end

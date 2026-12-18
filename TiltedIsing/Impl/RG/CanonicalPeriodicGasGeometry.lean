-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicComponents

/-! # The separation implication used by periodic gas regrouping

§4.1.1 [`sec:canonical-extension`] invokes the same geometric grouping as Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]:
incompatible supports have a common footprint dot and hence a common
actual enlarged tile. All tests use full periodic lifts.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+}
local instance CanonicalPeriodicGasGeometrySiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance CanonicalPeriodicGasGeometryTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The actual reference dot above every footprint-neighborhood square
belongs to the quotient footprint, including across period cuts. -/
theorem dot_mem_footprint (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (x : Square)
    (hx : QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈
      periodicFootprintPattern φ D := by
  rw [← Finset.mem_coe,periodicFootprintPattern_coe]
  exact ⟨φ.dot x,⟨hx, trivial⟩,rfl⟩

/-- Every support square contributes a genuine enlarged tile. -/
theorem enlargement_nonempty (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : D.Nonempty) : (enlargement φ β hR D).Nonempty := by
  obtain ⟨q,hq⟩ := hD
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
  have hx := mem_periodicFootprintNeighborhood_of_near D x x hq (by simp) (by simp)
  exact ⟨_,periodicFootprintPattern_subset_enlarged φ D _ _ _ hR
    (dot_mem_footprint φ D x hx)⟩

/-- Disjoint actual enlargements force the full lifted support separation
required by the constrained gas, Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]; §4.1.1 [`sec:canonical-extension`]. -/
theorem disjoint_enlargements_compatible (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (D E : Finset (TransverseTorus n Θ₁ Θ₂))
    (hd : Disjoint (enlargement φ β hR D) (enlargement φ β hR E)) :
    periodicMixedCompatible D E := by
  intro x hx y hy hxy
  have hxD := mem_periodicFootprintNeighborhood_of_near D x x hx (by simp) (by simp)
  have hb : |x.1-y.1| ≤ (2 : ℤ) ∧ |x.2-y.2| ≤ (2 : ℤ) := by
    rcases hxy with h | h
    · subst y; simp
    · have hh := h.2
      have h₁ := (le_max_left _ _).trans hh.le
      have h₂ := (le_max_right _ _).trans hh.le
      have hh₁ : |x.1-y.1| ≤ (1 : ℤ) := by
        have hh : ((x.1-y.1).natAbs : ℤ) ≤ (1 : ℤ) := Int.ofNat_le.mpr h₁
        simpa only [Int.natCast_natAbs] using hh
      have hh₂ : |x.2-y.2| ≤ (1 : ℤ) := by
        have hh : ((x.2-y.2).natAbs : ℤ) ≤ (1 : ℤ) := Int.ofNat_le.mpr h₂
        simpa only [Int.natCast_natAbs] using hh
      exact ⟨hh₁.trans (by norm_num),hh₂.trans (by norm_num)⟩
  have hxE := mem_periodicFootprintNeighborhood_of_near E y x hy hb.1 hb.2
  exact Finset.disjoint_left.mp hd
    (periodicFootprintPattern_subset_enlarged φ D _ _ _ hR (dot_mem_footprint φ D x hxD))
    (periodicFootprintPattern_subset_enlarged φ E _ _ _ hR (dot_mem_footprint φ E x hxE))

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas

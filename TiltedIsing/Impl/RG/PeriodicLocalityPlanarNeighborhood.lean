-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityChartSupports

/-! # Radius-two footprint neighborhoods commute with projection

See the proof of Lemma 4.10 [`lem:periodic-locality`]: the neighborhood of a lifted support is the actual
covering neighborhood. The projection identity below holds on every
positive-period torus, including wrapping neighborhoods.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance planarNeighborhoodTransverseEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Every radius-two covering square is a translate by an actual footprint
offset, and conversely. -/
theorem mem_footprintStackNeighborhood_iff_offset (S : Finset Square) (x : Square) :
    x ∈ footprintStackNeighborhood S ↔
      ∃ y ∈ S, ∃ t ∈ footprintOffsets, y+t = x := by
  classical
  simp only [footprintStackNeighborhood, Finset.mem_biUnion]
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, hy, x-y, ?_, by abel⟩
    simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def] at hxy
    simp only [footprintOffsets, Finset.mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub]
    omega
  · rintro ⟨y, hy, t, ht, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp only [footprintOffsets, Finset.mem_Icc, Prod.le_def] at ht
    simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def, Prod.fst_add, Prod.snd_add]
    omega

/-- The finite planar and torus radius-two neighborhoods are exactly related
by the original transverse projection, without an embedding hypothesis. -/
theorem periodicFootprintNeighborhood_image {n Θ₁ Θ₂ : ℕ+} (S : Finset Square) :
    periodicFootprintNeighborhood n Θ₁ Θ₂
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) =
    (footprintStackNeighborhood S).image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) := by
  classical
  ext v
  simp only [periodicFootprintNeighborhood, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, t, ht, rfl⟩
    refine ⟨x+t, (mem_footprintStackNeighborhood_iff_offset S _).mpr
      ⟨x, hx, t, ht, rfl⟩, ?_⟩
    exact QuotientAddGroup.mk_add (transverseLattice n Θ₁ Θ₂) x t
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, t, ht, rfl⟩ :=
      (mem_footprintStackNeighborhood_iff_offset S x).mp hx
    exact ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩, t, ht,
      (QuotientAddGroup.mk_add (transverseLattice n Θ₁ Θ₂) y t).symm⟩

/-- On any common chart containing the whole radius-two neighborhood,
footprint-neighborhood membership is equivalent before and after projection. -/
theorem periodicFootprintNeighborhood_mem_iff_of_chart {n Θ₁ Θ₂ : ℕ+}
    (U S : Finset Square)
    (hU : Set.InjOn (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))
      (U : Set Square))
    (hS : footprintStackNeighborhood S ⊆ U) {x : Square} (hx : x ∈ U) :
    QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) ↔
      x ∈ footprintStackNeighborhood S := by
  rw [periodicFootprintNeighborhood_image]
  constructor
  · intro hm
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
    exact (hU (hS hy) hx he) ▸ hy
  · intro hm
    exact Finset.mem_image.mpr ⟨x, hm, rfl⟩

end
end TiltedIsing.Impl.RG


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityChartEnlargements

/-! # Recovering the full footprint neighborhood in one chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]. If every quotient footprint column belongs to the
projected pattern chart, its radius-two planar neighborhood cannot jump
to a different period translate. Two unit steps recover it in the chart.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance footprintChartRecoverySiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

private def halfway (a b : ℤ) : ℤ := a + if a < b then 1 else if b < a then -1 else 0

private theorem halfway_bounds (a b : ℤ) (h : |b-a| ≤ 2) :
    |halfway a b-a| ≤ 1 ∧ |b-halfway a b| ≤ 1 := by
  dsimp [halfway]
  rw [abs_le] at h
  split_ifs <;> constructor <;> apply abs_le.mpr <;> omega

/-- Recovering all footprint columns requires only the common chart's
one-step injectivity, even though the footprint radius is two. -/
theorem footprintStackNeighborhood_subset_of_projectedChart {n Θ₁ Θ₂ : ℕ+}
    (U S : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (hS : S ⊆ U)
    (hN : (footprintStackNeighborhood S).image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂)) ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) :
    footprintStackNeighborhood S ⊆ U := by
  classical
  have step (a b : Square) (ha : a ∈ U) (hb : b ∈ footprintStackNeighborhood S)
      (h₁ : |b.1-a.1| ≤ 1) (h₂ : |b.2-a.2| ≤ 1) : b ∈ U := by
    have hb' : b ∈ nbhd1 (U : Set Square) := by
      change sInf ((fun x => (sqStarDist b x : WithTop ℕ)) '' (U : Set Square)) ≤ 1
      apply (sInf_le (Set.mem_image_of_mem _ ha)).trans
      have hd : sqStarDist b a ≤ 1 := by
        rw [sqStarDist_eq_supDist]
        have hh₁ := abs_le.mp h₁
        have hh₂ := abs_le.mp h₂
        omega
      exact_mod_cast hd
    obtain ⟨c,hc,he⟩ := Finset.mem_image.mp (hN (Finset.mem_image.mpr ⟨b,hb,rfl⟩))
    exact hU (support_mem_nbhd1 U hc) hb' he ▸ hc
  intro y hy
  obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp hy
  have hbounds : |y.1-x.1| ≤ 2 ∧ |y.2-x.2| ≤ 2 := by
    simp only [footprintSquareBlock,Finset.mem_Icc,Prod.le_def] at hxy
    constructor <;> apply abs_le.mpr <;> omega
  let z : Square := (halfway x.1 y.1,halfway x.2 y.2)
  have hz₁ := halfway_bounds x.1 y.1 hbounds.1
  have hz₂ := halfway_bounds x.2 y.2 hbounds.2
  have hz₁b := abs_le.mp hz₁.1
  have hz₂b := abs_le.mp hz₂.1
  have hzN : z ∈ footprintStackNeighborhood S := by
    apply Finset.mem_biUnion.mpr
    refine ⟨x,hx,?_⟩
    simp only [footprintSquareBlock,Finset.mem_Icc,Prod.le_def]
    dsimp [z]
    constructor <;> constructor <;> omega
  have hzU : z ∈ U := step x z (hS hx) hzN hz₁.1 hz₂.1
  exact step z y hzU hy hz₁.2 hz₂.2

/-- Every candidate whose quotient footprint columns lie in the pattern
chart has the embedded complete-neighborhood chart needed by the actual
cover and enlargement transport. -/
theorem footprintChart_of_projectedContainment {n Θ₁ Θ₂ : ℕ+}
    (U S : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (hS : S ⊆ U)
    (hN : (footprintStackNeighborhood S).image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂)) ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) :
    EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S) :=
  hU.mono (footprintStackNeighborhood_subset_of_projectedChart U S hU hS hN)

end
end TiltedIsing.Impl.RG


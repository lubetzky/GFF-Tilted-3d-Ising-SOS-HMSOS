-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelPointwisePeriodicity
public import TiltedIsing.Impl.Ising.PlanarContourPathRadius

import Mathlib.Tactic

/-! # The local quotient graph embedding

“Embeds” is read as a graph embedding of the planar local contour graph into the
periodic quotient graph. Injectivity on the retained radius neighborhood supplies the vertex
injection; the unit neighborhood retained by the contour carrier supplies reflection of
adjacency. -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder

namespace TiltedIsing.Impl.Ising

private theorem contourKernel_planarDistance_triangle {x y z : Cube} {r s : ℕ}
    (hxy : planarDistanceWithin x y r) (hyz : planarDistanceWithin y z s) :
    planarDistanceWithin x z (r + s) := by
  rcases hxy with ⟨hxy₁, hxy₂, hxy₃⟩
  rcases hyz with ⟨hyz₁, hyz₂, hyz₃⟩
  refine ⟨?_, ?_, ?_⟩
  · have heq : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
    rw [heq]
    calc
      |x.1 - y.1 + (y.1 - z.1)| ≤ |x.1 - y.1| + |y.1 - z.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₁ hyz₁
      _ = ((r + s : ℕ) : ℤ) := by simp
  · have heq : x.2.1 - z.2.1 = (x.2.1 - y.2.1) + (y.2.1 - z.2.1) := by ring
    rw [heq]
    calc
      |x.2.1 - y.2.1 + (y.2.1 - z.2.1)| ≤
          |x.2.1 - y.2.1| + |y.2.1 - z.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₂ hyz₂
      _ = ((r + s : ℕ) : ℤ) := by simp
  · have heq : x.2.2 - z.2.2 = (x.2.2 - y.2.2) + (y.2.2 - z.2.2) := by ring
    rw [heq]
    calc
      |x.2.2 - y.2.2 + (y.2.2 - z.2.2)| ≤
          |x.2.2 - y.2.2| + |y.2.2 - z.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₃ hyz₃
      _ = ((r + s : ℕ) : ℤ) := by simp

/-- Bonds based in `S`, viewed as the planar local contour graph's vertices. -/
def contourKernelLocalBonds (S : Set Cube) : Set Bond := {b | b.1 ∈ S}

/-- The quotient map is a graph embedding on the local contour graph when it is injective on
its bonds and both preserves and reflects the shared-edge adjacency relation. This is the
graph-embedding reading of “embeds” in Proposition 6.25 [`prop:ising-contour-kernel`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
def IsContourKernelLocalGraphEmbedding (L : AddSubgroup Cube) (S : Set Cube) : Prop :=
  Set.InjOn (MatchingCylinder.project L) (contourKernelLocalBonds S) ∧
    ∀ b b', b ∈ contourKernelLocalBonds S → b' ∈ contourKernelLocalBonds S →
      (MatchingCylinder.Adjacent L (MatchingCylinder.project L b)
        (MatchingCylinder.project L b') ↔ TiltedIsing.PlaquetteAdj b b')

/-- Injectivity on a retained cube set containing the unit neighborhood of `S` makes the
quotient map a graph embedding on the local contour graph. Adjacency is proved pointwise on
plaquettes; the proof checks the possible period translate of a shared-edge witness inside the
retained neighborhood before applying local injectivity. -/
theorem contourKernel_localGraphEmbedding_of_retainedNeighborhood
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+)
    (hΓ : ∀ δ : Cube, δ ∈ L ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ)
    (S D : Set Cube)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L)) D)
    (hS : S ⊆ D)
    (hretained : ∀ x ∈ S, ∀ y, planarDistanceWithin x y 1 → y ∈ D) :
    IsContourKernelLocalGraphEmbedding L S := by
  constructor
  · intro b hb b' hb' hproject
    have hbS : b.1 ∈ S := hb
    have hb'S : b'.1 ∈ S := hb'
    have hbase : (QuotientAddGroup.mk b.1 : MatchingCylinder.CubeClass L) =
        QuotientAddGroup.mk b'.1 := congrArg Prod.fst hproject
    have hbaseD : b.1 ∈ D := hS hbS
    have hb'D : b'.1 ∈ D := hS hb'S
    have hbaseEq : b.1 = b'.1 := hinj hbaseD hb'D hbase
    have hdir : b.2 = b'.2 := by
      simpa [MatchingCylinder.project] using congrArg Prod.snd hproject
    exact Prod.ext hbaseEq hdir
  · intro b b' hb hb'
    have hbD : b.1 ∈ D := hS hb
    have hb'D : b'.1 ∈ D := hS hb'
    have hclosed : ∀ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ →
        TiltedIsing.PlaquetteAdj b (translateBond δ b') →
          (translateBond δ b').1 ∈ D := by
      intro δ hδ hadj
      have hdist := plaquetteAdj_base_distanceWithin_one hadj
      exact hretained b.1 hb (translateBond δ b').1 hdist
    rw [matchingCylinderAdjacent_iff_periodicLift n Θ₁ Θ₂ hΓ]
    exact (cylinderPlaquetteAdj_iff_planar_of_local_injective n Θ₁ Θ₂ D
      (fun δ hδ x => by
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        simpa using (hΓ δ).mpr hδ)
      hinj b b' hbD hb'D hclosed)

/-- A quotient map injective on the radius-`r+1` cube neighborhood is a graph embedding on
the radius-`r` contour graph. The extra unit layer is the retained neighborhood needed to
transport every shared-edge test. -/
theorem contourKernel_localGraphEmbedding_of_radiusSuccessor
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+)
    (hΓ : ∀ δ : Cube, δ ∈ L ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ)
    (A : Finset Cube) (r : ℕ)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L))
      (planarCubeNeighborhood A (r + 1))) :
    IsContourKernelLocalGraphEmbedding L (planarCubeNeighborhood A r) := by
  apply contourKernel_localGraphEmbedding_of_retainedNeighborhood
    n Θ₁ Θ₂ hΓ (planarCubeNeighborhood A r) (planarCubeNeighborhood A (r + 1))
    hinj
  · intro x hx
    obtain ⟨a, ha, hax⟩ := hx
    have hxx : planarDistanceWithin x x 1 := by simp [planarDistanceWithin]
    exact ⟨a, ha, planarDistanceWithin_mono
      (contourKernel_planarDistance_triangle hax hxx) (by omega)⟩
  · intro x hx y hxy
    obtain ⟨a, ha, hax⟩ := hx
    exact ⟨a, ha, planarDistanceWithin_mono
      (contourKernel_planarDistance_triangle hax hxy) (by omega)⟩

end TiltedIsing.Impl.Ising
end


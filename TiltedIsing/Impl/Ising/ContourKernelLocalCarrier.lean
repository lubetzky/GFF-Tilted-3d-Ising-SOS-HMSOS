-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelRestrictedGasTV
public import TiltedIsing.Impl.Ising.MatchingCylinderFillingRoots
import Mathlib.Tactic

/-! # Finite carrier for the local contour gas

The radius-`r` window neighborhood contains only finitely many quotient cubes. A contour whose
enlarged region lies there is therefore supported on a finite set of plaquettes, giving the
cutoff-independent local carrier required in the exhaustion argument
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- A finite box of quotient cubes around a finite window. -/
@[expose] def matchingSectorWindowCubes (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) := by
  classical
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  exact A.biUnion fun a =>
    ((I.product (I.product I)).image fun d => a + QuotientAddGroup.mk d)

/-- All oriented plaquettes based at cubes in the finite quotient box. -/
@[expose] def matchingSectorWindowPlaquettes (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) := by
  classical
  exact (matchingSectorWindowCubes n Θ₁ Θ₂ M A r).product Finset.univ

private theorem matchingSectorWindowNeighborhood_subset_cubes (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    {x : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)}
    (hx : x ∈ matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r) :
    x ∈ matchingSectorWindowCubes n Θ₁ Θ₂ M A r := by
  classical
  rcases hx with ⟨a, ha, d, hd, h₁, h₂, h₃⟩
  have hcoord : x = a + QuotientAddGroup.mk d := by
    calc
      x = a + (x - a) := by abel
      _ = a + QuotientAddGroup.mk d := by congr 1; exact hd.symm
  apply Finset.mem_biUnion.mpr
  refine ⟨a, ha, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨d, ?_, hcoord.symm⟩
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩⟩
  · change -(r : ℤ) ≤ d.1 ∧ d.1 ≤ r
    exact abs_le.mp h₁
  · change -(r : ℤ) ≤ d.2.1 ∧ d.2.1 ≤ r
    exact abs_le.mp h₂
  · change -(r : ℤ) ≤ d.2.2 ∧ d.2.2 ≤ r
    exact abs_le.mp h₃

/-- The source's cutoff-independent local contour family. -/
@[expose] def matchingSectorLocalContours (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
  {γ | matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
    matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r}

private theorem matchingSectorLocalContour_support_subset (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    {γ : MatchingSectorContour n Θ₁ Θ₂ M}
    (hγ : γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M A r) :
    γ.val ⊆ matchingSectorWindowPlaquettes n Θ₁ Θ₂ M A r := by
  intro p hp
  have hpBoundary : p ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
      (filling γ) :=
    (Set.ext_iff.mp (matchingSector_boundary_eq n Θ₁ Θ₂ M γ) p).mpr hp
  have hpRegion : p.1 ∈ matchingCylinderContourRegion
      (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) :=
    Or.inr ⟨p, hpBoundary, rfl⟩
  have hpHat : p.1 ∈ matchingSectorContourHat n Θ₁ Θ₂ M γ := by
    refine ⟨p.1, hpRegion, ?_⟩
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · calc
        QuotientAddGroup.mk 0 = 0 := by simp
        _ = p.1 - p.1 := by simp
    · simp
    · simp
    · simp
  have hpNear := hγ hpHat
  have hbase : p.1 ∈ matchingSectorWindowCubes n Θ₁ Θ₂ M A r :=
    matchingSectorWindowNeighborhood_subset_cubes n Θ₁ Θ₂ M A r hpNear
  exact Finset.mem_product.mpr ⟨hbase, Finset.mem_univ _⟩

/-- Every contour whose enlarged region lies in the window neighborhood is supported on the
finite quotient plaquette box. -/
theorem matchingSectorLocalContours_supported (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (hγ : γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M A r) :
    γ.val ⊆ matchingSectorWindowPlaquettes n Θ₁ Θ₂ M A r :=
  matchingSectorLocalContour_support_subset n Θ₁ Θ₂ M A r hγ

/-- The cutoff-independent local contour family is finite. Its size is not used in the
exponential estimate; finiteness is what makes the restricted gas a genuine finite gas. -/
theorem matchingSectorLocalContours_finite (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    (matchingSectorLocalContours n Θ₁ Θ₂ M A r).Finite := by
  classical
  let P := matchingSectorWindowPlaquettes n Θ₁ Θ₂ M A r
  let f : {γ : MatchingSectorContour n Θ₁ Θ₂ M //
      γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M A r} → P.powerset := fun γ =>
    ⟨γ.val, Finset.mem_powerset.mpr
      (matchingSectorLocalContour_support_subset n Θ₁ Θ₂ M A r γ.property)⟩
  have hf : Function.Injective f := by
    intro γ δ h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun s : P.powerset => s.val) h
  letI : Finite {γ : MatchingSectorContour n Θ₁ Θ₂ M //
      γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M A r} := Finite.of_injective f hf
  exact Set.toFinite _

/-- The canonical finite contour family for the radius-`r` window restriction. -/
@[expose] noncomputable def matchingSectorLocalContourFinset (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    Finset (MatchingSectorContour n Θ₁ Θ₂ M) := by
  classical
  exact (matchingSectorLocalContours_finite n Θ₁ Θ₂ M A r).toFinset

theorem mem_matchingSectorLocalContourFinset (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    γ ∈ matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r ↔
      γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M A r := by
  classical
  simp [matchingSectorLocalContourFinset]

/-- A finite larger family containing the canonical local carrier has precisely that family
after the source restriction. -/
theorem matchingSectorContoursNear_eq_localFinset
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hlocal : matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r ⊆ S) :
    matchingSectorContoursNear n Θ₁ Θ₂ M S A r =
      matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r := by
  classical
  ext γ
  simp only [matchingSectorContoursNear, Finset.mem_filter,
    mem_matchingSectorLocalContourFinset]
  constructor
  · rintro ⟨_, hγ⟩
    exact hγ
  · intro hγ
    have hfin : γ ∈ matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r :=
      (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r γ).2 hγ
    exact ⟨hlocal hfin, hγ⟩

end TiltedIsing.Impl.Ising
end

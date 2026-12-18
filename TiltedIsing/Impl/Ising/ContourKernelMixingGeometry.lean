-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelConcreteLimit
public import TiltedIsing.Impl.Ising.ContourKernelRestrictedGasTV
public import TiltedIsing.Impl.Ising.MatchingCylinderCarrierEquiv

import Mathlib.Tactic

/-! # Separation of local contour gases

The radius neighborhoods in the proof of `prop:ising-contour-kernel#mixing` contain no
incompatible contour types across the two windows (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem mixingDistanceWithin_symm
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {x y : MatchingCylinderCube P} {r : ℕ}
    (h : matchingCylinderDistanceWithin x y r) :
    matchingCylinderDistanceWithin y x r := by
  rcases h with ⟨d, hd, h₁, h₂, h₃⟩
  refine ⟨-d, ?_, ?_, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_neg, hd]
    abel
  · simpa using h₁
  · simpa using h₂
  · simpa using h₃

private theorem mixingDistanceWithin_triangle
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {x y z : MatchingCylinderCube P} {r s : ℕ}
    (hxy : matchingCylinderDistanceWithin x y r)
    (hyz : matchingCylinderDistanceWithin y z s) :
    matchingCylinderDistanceWithin x z (r + s) := by
  rcases hxy with ⟨d, hd, hcoord⟩
  rcases hyz with ⟨e, he, hcoord'⟩
  refine ⟨d + e, ?_, ?_, ?_, ?_⟩
  · calc
      QuotientAddGroup.mk (d + e) = QuotientAddGroup.mk d + QuotientAddGroup.mk e :=
        by rw [QuotientAddGroup.mk_add]
      _ = (x - y) + (y - z) := by rw [hd, he]
      _ = x - z := by abel
  · change |d.1 + e.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.1 + e.1| ≤ |d.1| + |e.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hcoord.1 hcoord'.1
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.1 + e.2.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.1 + e.2.1| ≤ |d.2.1| + |e.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hcoord.2.1 hcoord'.2.1
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.2 + e.2.2| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.2 + e.2.2| ≤ |d.2.2| + |e.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hcoord.2.2 hcoord'.2.2
      _ = ((r + s : ℕ) : ℤ) := by simp

private theorem mixingPlaquetteAdj_distance_le_two
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {p q : MatchingCylinderPlaquette P}
    (h : matchingCylinderPlaquetteAdj P p q) :
    matchingCylinderDistanceWithin p.1 q.1 2 := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  have hb0 : QuotientAddGroup.mk b.1 = p.1 := congrArg Prod.fst hb
  have hb1 : QuotientAddGroup.mk b'.1 = q.1 := congrArg Prod.fst hb'
  have hbase := plaquetteAdj_base_l1_le_two hadj
  refine ⟨b.1 - b'.1, ?_, ?_, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_sub, hb0, hb1]
  · have h0 : |b.1.1 - b'.1.1| ≤ 2 := by
      unfold cubeL1Distance at hbase
      have hy : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
      have hz : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
      linarith
    simpa using h0
  · have h1 : |b.1.2.1 - b'.1.2.1| ≤ 2 := by
      unfold cubeL1Distance at hbase
      have hx : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
      have hz : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
      linarith
    simpa using h1
  · have h2 : |b.1.2.2 - b'.1.2.2| ≤ 2 := by
      unfold cubeL1Distance at hbase
      have hx : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
      have hy : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
      linarith
    simpa using h2

private theorem mixingPlaquetteAdj_symm
    {b b' : TiltedIsing.Impl.Tetris.Cube × Fin 3}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem mixingCylinderPlaquetteAdj_symm
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {p q : MatchingCylinderPlaquette P}
    (h : matchingCylinderPlaquetteAdj P p q) :
    matchingCylinderPlaquetteAdj P q p := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  exact ⟨b', b, hb', hb, mixingPlaquetteAdj_symm hadj⟩

private theorem mixingIncompatibleWitness_distance
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    {p q : MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))}
    (h : p = q ∨ (matchingCylinderPlaquetteGraph
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))).Adj p q) :
    matchingCylinderDistanceWithin p.1 q.1 2 := by
  rcases h with heq | hadj
  · subst q
    refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp
  · change p ≠ q ∧ (matchingCylinderPlaquetteAdj
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) p q ∨
      matchingCylinderPlaquetteAdj
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) q p) at hadj
    rcases hadj with ⟨_, hpq | hqp⟩
    · exact mixingPlaquetteAdj_distance_le_two hpq
    · exact mixingPlaquetteAdj_distance_le_two (mixingCylinderPlaquetteAdj_symm hqp)

private theorem matchingSectorLocalContour_point_nearWindow
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    {γ : MatchingSectorContour n Θ₁ Θ₂ M}
    (hγ : γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M A r)
    {p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)} (hp : p ∈ γ.val) :
    ∃ a ∈ A, matchingCylinderDistanceWithin p.1 a r := by
  have hpBoundary : p ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (filling γ) :=
    (Set.ext_iff.mp (matchingSector_boundary_eq n Θ₁ Θ₂ M γ) p).mpr hp
  have hpRegion : p.1 ∈ matchingCylinderContourRegion
      (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) := Or.inr ⟨p, hpBoundary, rfl⟩
  have hpHat : p.1 ∈ matchingSectorContourHat n Θ₁ Θ₂ M γ := by
    refine ⟨p.1, hpRegion, ?_⟩
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · calc
        QuotientAddGroup.mk 0 = 0 := by simp
        _ = p.1 - p.1 := by simp
    · simp
    · simp
    · simp
  exact hγ hpHat

/-- The two radius-`r` local contour classes are disjoint and have no cross incompatibilities
whenever their windows are farther apart than `2r+2` in the quotient ℓ∞ metric. -/
theorem matchingSectorFixedInterfaceLocalContours_separated
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ matchingCylinderDistanceWithin a b (2 * r + 2)) :
    Disjoint
      (matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r)
      (matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r) ∧
    ∀ γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r,
      ∀ δ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r,
        Compatible (cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
          (contourSectorHeight n Θ₁ Θ₂ M)) γ δ := by
  classical
  let UA := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  let UB := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
  have hlocalA {γ : MatchingSectorContour n Θ₁ Θ₂ M} (hγ : γ ∈ UA) :
      γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M A r := by
    have hfin : γ ∈ matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r :=
      (Finset.mem_filter.mp hγ).1
    exact (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r γ).mp hfin
  have hlocalB {γ : MatchingSectorContour n Θ₁ Θ₂ M} (hγ : γ ∈ UB) :
      γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M B r := by
    have hfin : γ ∈ matchingSectorLocalContourFinset n Θ₁ Θ₂ M B r :=
      (Finset.mem_filter.mp hγ).1
    exact (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M B r γ).mp hfin
  have hcross : ∀ γ ∈ UA, ∀ δ ∈ UB, ¬ Incompatible γ δ := by
    intro γ hγ δ hδ hinc
    have hbackγ : matchingCylinderSupportContour n Θ₁ Θ₂ M
        (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) = γ :=
      (matchingCylinderContourEquiv n Θ₁ Θ₂ M).left_inv γ
    have hbackδ : matchingCylinderSupportContour n Θ₁ Θ₂ M
        (matchingSectorGeometricContour n Θ₁ Θ₂ M δ) = δ :=
      (matchingCylinderContourEquiv n Θ₁ Θ₂ M).left_inv δ
    have hsupport : Incompatible
        (matchingCylinderSupportContour n Θ₁ Θ₂ M
          (matchingSectorGeometricContour n Θ₁ Θ₂ M γ))
        (matchingCylinderSupportContour n Θ₁ Θ₂ M
          (matchingSectorGeometricContour n Θ₁ Θ₂ M δ)) := by
      rw [hbackγ, hbackδ]
      exact hinc
    obtain ⟨p, hp, q, hq, hrel⟩ :=
      (matchingCylinderSupportContour_incompatible n Θ₁ Θ₂ M _ _).mp hsupport
    have hp' : p ∈ γ.val := (Set.ext_iff.mp (matchingSector_boundary_eq n Θ₁ Θ₂ M γ) p).mp hp
    have hq' : q ∈ δ.val := (Set.ext_iff.mp (matchingSector_boundary_eq n Θ₁ Θ₂ M δ) q).mp hq
    obtain ⟨a, ha, hpa⟩ := matchingSectorLocalContour_point_nearWindow
      n Θ₁ Θ₂ M A r (hlocalA hγ) hp'
    obtain ⟨b, hb, hqb⟩ := matchingSectorLocalContour_point_nearWindow
      n Θ₁ Θ₂ M B r (hlocalB hδ) hq'
    have hpq := mixingIncompatibleWitness_distance M hrel
    have hab := mixingDistanceWithin_triangle
      (mixingDistanceWithin_triangle (mixingDistanceWithin_symm hpa) hpq) hqb
    have hab' : matchingCylinderDistanceWithin a b (2 * r + 2) := by
      exact matchingCylinderDistanceWithin_mono hab (by omega)
    exact hsep a ha b hb hab'
  constructor
  · apply Finset.disjoint_left.mpr
    intro γ hγA hγB
    obtain ⟨p, hp⟩ := γ.property.1
    obtain ⟨a, ha, hpa⟩ := matchingSectorLocalContour_point_nearWindow
      n Θ₁ Θ₂ M A r (hlocalA hγA) hp
    obtain ⟨b, hb, hpb⟩ := matchingSectorLocalContour_point_nearWindow
      n Θ₁ Θ₂ M B r (hlocalB hγB) hp
    have hab := mixingDistanceWithin_triangle (mixingDistanceWithin_symm hpa) hpb
    have hab' : matchingCylinderDistanceWithin a b (2 * r + 2) := by
      exact matchingCylinderDistanceWithin_mono hab (by omega)
    exact hsep a ha b hb hab'
  · intro γ hγ δ hδ
    change ¬ Incompatible γ δ
    exact hcross γ hγ δ hδ

/- Statement — `matchingSectorFixedInterfaceLocalContours_separated`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedInterfaceLocalContours_separated
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ matchingCylinderDistanceWithin a b (2 * r + 2)) :
    Disjoint
      (matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r)
      (matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r) ∧
    ∀ γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r,
      ∀ δ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r,
        Compatible (cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
          (contourSectorHeight n Θ₁ Θ₂ M)) γ δ
```

- The source's separated neighborhoods are `A` and `B`, both with radius `r`.
- `hsep` excludes quotient distance `2r+2`, the two radii plus the incompatibility reach 2.
- The first conclusion is disjointness of the finite local classes.
- The second conclusion is absence of every cross incompatibility.
-/

end TiltedIsing.Impl.Ising
end

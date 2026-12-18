-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelPathSeries
public import TiltedIsing.Impl.Ising.IsingContourKernelPathWeightNode
public import TiltedIsing.Impl.Ising.MatchingCylinderCarrierEquiv

import Mathlib.Tactic

/-! # Local restriction estimate for the finite contour gas

The proof uses the source's finite alternating-path union bound and the matching-cylinder
filling geometry (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The enlarged contour region: filling, plaquette anchors, and their unit neighborhood
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def matchingSectorContourHat (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    Set (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
  {x | ∃ y ∈ matchingCylinderContourRegion
      (matchingSectorGeometricContour n Θ₁ Θ₂ M γ),
    matchingCylinderDistanceWithin x y 1}

/-- The radius-`r` quotient neighborhood of a finite cube window. -/
@[expose] def matchingSectorWindowNeighborhood (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    Set (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
  {x | ∃ a ∈ A, matchingCylinderDistanceWithin x a r}

/-- The finite allowed family obtained by keeping only contours whose enlarged sets lie in
the radius-`r` neighborhood (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def matchingSectorContoursNear (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
  S.filter fun γ => matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
    matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r

private theorem matchingCylinderDistanceWithin_symm_local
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

private theorem matchingCylinderDistanceWithin_triangle_local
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

private theorem plaquetteAdj_symm_local
    {b b' : TiltedIsing.Impl.Tetris.Cube × Fin 3}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem matchingCylinderPlaquetteAdj_symm_local
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {p q : MatchingCylinderPlaquette P}
    (h : matchingCylinderPlaquetteAdj P p q) :
    matchingCylinderPlaquetteAdj P q p := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  exact ⟨b', b, hb', hb, plaquetteAdj_symm_local hadj⟩

private theorem matchingCylinderPlaquetteAdj_distance_le_two_local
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
  · have hy : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
    have hz : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
    have h0 : |b.1.1 - b'.1.1| ≤ 2 := by
      unfold cubeL1Distance at hbase
      linarith
    simpa using h0
  · have hx : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
    have hz : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
    have h1 : |b.1.2.1 - b'.1.2.1| ≤ 2 := by
      unfold cubeL1Distance at hbase
      linarith
    simpa using h1
  · have hx : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
    have hy : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
    have h2 : |b.1.2.2 - b'.1.2.2| ≤ 2 := by
      unfold cubeL1Distance at hbase
      linarith
    simpa using h2

private theorem matchingCylinderIncompatibleWitness_distance
    {n Θ₁ Θ₂ : ℕ+} (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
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
    · exact matchingCylinderPlaquetteAdj_distance_le_two_local hpq
    · exact matchingCylinderPlaquetteAdj_distance_le_two_local
        (matchingCylinderPlaquetteAdj_symm_local hqp)

private theorem matchingSectorContinuation_geometry_bound
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    {S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)} :
    ∀ k (i : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S})
      (q : ContourContinuation {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S} k)
      (v x : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)),
      v ∈ matchingCylinderContourRegion
        (matchingSectorGeometricContour n Θ₁ Θ₂ M i.val) →
      x ∈ matchingSectorContourHat n Θ₁ Θ₂ M
        (contourContinuationLast k i q).val →
      (i :: contourContinuationList k q).IsChain
        (fun γ δ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S} =>
          Incompatible γ.val δ.val) →
      matchingCylinderDistanceWithin v x
        (15 * (∑ j : Fin (k + 1),
          mass (contourPathVertex k i q j).val)) := by
  intro k
  induction k with
  | zero =>
      intro i q v x hv hx hchain
      cases q
      simp only [contourContinuationLast] at hx
      simp only [matchingSectorContourHat, Set.mem_setOf_eq] at hx
      rcases hx with ⟨y, hy, hxy⟩
      have hdiam := matchingCylinderContourRegion_diameter n Θ₁ Θ₂ M
        (matchingSectorGeometricContour n Θ₁ Θ₂ M i.val) v hv y hy
      have hdiam' : matchingCylinderDistanceWithin v y (12 * mass i.val) := by
        simpa only [matchingSectorGeometricContour_size] using hdiam
      have hm := mass_pos i.val
      have hr : 12 * mass i.val + 1 ≤ 15 * mass i.val := by omega
      have hbound' := matchingCylinderDistanceWithin_triangle_local hdiam'
        (matchingCylinderDistanceWithin_symm_local hxy)
      simpa [contourPathVertex, Fin.sum_univ_succ] using
        matchingCylinderDistanceWithin_mono hbound' hr
  | succ k ih =>
      intro i q v x hv hx hchain
      cases q with
      | mk qhead qtail =>
          have hc := List.isChain_cons_cons.mp hchain
          let g₀ := matchingSectorGeometricContour n Θ₁ Θ₂ M i.val
          let g₁ := matchingSectorGeometricContour n Θ₁ Θ₂ M qhead.val
          have hinv₀ : matchingCylinderSupportContour n Θ₁ Θ₂ M g₀ = i.val := by
            change (matchingCylinderContourEquiv n Θ₁ Θ₂ M).invFun
              ((matchingCylinderContourEquiv n Θ₁ Θ₂ M).toFun i.val) = i.val
            exact (matchingCylinderContourEquiv n Θ₁ Θ₂ M).left_inv i.val
          have hinv₁ : matchingCylinderSupportContour n Θ₁ Θ₂ M g₁ = qhead.val := by
            change (matchingCylinderContourEquiv n Θ₁ Θ₂ M).invFun
              ((matchingCylinderContourEquiv n Θ₁ Θ₂ M).toFun qhead.val) = qhead.val
            exact (matchingCylinderContourEquiv n Θ₁ Θ₂ M).left_inv qhead.val
          have hsupp : Incompatible
              (matchingCylinderSupportContour n Θ₁ Θ₂ M g₀)
              (matchingCylinderSupportContour n Θ₁ Θ₂ M g₁) := by
            change Incompatible
              (matchingCylinderSupportContour n Θ₁ Θ₂ M
                (matchingSectorGeometricContour n Θ₁ Θ₂ M i.val))
              (matchingCylinderSupportContour n Θ₁ Θ₂ M
                (matchingSectorGeometricContour n Θ₁ Θ₂ M qhead.val))
            rw [hinv₀, hinv₁]
            exact hc.1
          have hgeom := (matchingCylinderSupportContour_incompatible n Θ₁ Θ₂ M
            g₀ g₁).mp hsupp
          rcases hgeom with ⟨p₀, hp₀, p₁, hp₁, hrel⟩
          have hp₀reg : p₀.1 ∈ matchingCylinderContourRegion g₀ :=
            Or.inr ⟨p₀, hp₀, rfl⟩
          have hp₁reg : p₁.1 ∈ matchingCylinderContourRegion g₁ :=
            Or.inr ⟨p₁, hp₁, rfl⟩
          have hvp₀ := matchingCylinderContourRegion_diameter n Θ₁ Θ₂ M g₀
            v hv p₀.1 hp₀reg
          have hvp₀' : matchingCylinderDistanceWithin v p₀.1
              (12 * mass i.val) := by
            simpa only [g₀, matchingSectorGeometricContour_size] using hvp₀
          have hp₀p₁ := matchingCylinderIncompatibleWitness_distance M hrel
          have hp₁x := ih qhead qtail p₁.1 x hp₁reg hx hc.2
          have hfirst := matchingCylinderDistanceWithin_triangle_local hvp₀' hp₀p₁
          have htotal := matchingCylinderDistanceWithin_triangle_local hfirst hp₁x
          have hmass :
              (∑ j : Fin (k + 2),
                mass (contourPathVertex (k + 1) i (qhead, qtail) j).val) =
                mass i.val + ∑ j : Fin (k + 1), mass
                  (contourPathVertex k qhead qtail j).val := by
            rw [Fin.sum_univ_succ]
            simp only [contourPathVertex, contourContinuationTuple,
              Fin.cons_zero, Fin.cons_succ]
          have hm := mass_pos i.val
          have hr : 12 * mass i.val + 2 +
                15 * (∑ j : Fin (k + 1), mass
                  (contourPathVertex k qhead qtail j).val) ≤
              15 * (∑ j : Fin (k + 2),
                mass (contourPathVertex (k + 1) i (qhead, qtail) j).val) := by
            rw [hmass]
            omega
          exact matchingCylinderDistanceWithin_mono htotal hr

/-- Total contour mass along a finite path record, counting every path vertex once. -/
@[expose] def simpleContourPathDataMass
    {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    {S : Finset (Contour L height)} {A : Finset (CubeClass L)}
    {removed : Set {γ : Contour L height // γ ∈ S}}
    (d : SimpleContourPathData S A removed) : ℕ :=
  ∑ j : Fin (d.1.val + 1), mass
    (contourPathVertex d.1.val d.2.2.1 d.2.2.2.1 j).val

/-- A path weight is the Boltzmann factor of its total mass. -/
theorem simpleContourPathDataTransferWeight_eq_exp_mass
    {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    {S : Finset (Contour L height)} {A : Finset (CubeClass L)}
    {removed : Set {γ : Contour L height // γ ∈ S}}
    (β : ℝ) (d : SimpleContourPathData S A removed) :
    simpleContourPathDataTransferWeight β d =
      Real.exp (-(7 / 8 : ℝ) * β * (simpleContourPathDataMass d : ℝ)) := by
  rw [simpleContourPathDataTransferWeight_eq_vertexProduct]
  rw [show simpleContourPathDataMass d =
      ∑ j : Fin (d.1.val + 1), mass
        (contourPathVertex d.1.val d.2.2.1 d.2.2.2.1 j).val by rfl]
  simp only [contourPathActivity, activity]
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Nat.cast_sum]
  ring

/-- Every simple path ending at a contour excluded by the radius cutoff has total mass at least
its radius divided by 15 (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem simpleContourPathDataMass_ge_radius_of_removedEndpoint
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (d : SimpleContourPathData S A
      {γ : S | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r}) :
    r ≤ 15 * simpleContourPathDataMass d := by
  let k := d.1.val
  let i := d.2.2.1
  let q := d.2.2.2.1
  let endpoint := contourContinuationLast k i q
  have hsimple := d.2.2.2.2
  obtain ⟨v, hvA, hfill⟩ := hsimple.2.2.2.1
  have hend : endpoint.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r :=
    hsimple.2.2.2.2.1
  have hnot : ¬ endpoint.val ∈ S.filter (fun γ =>
      matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
        matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r) := by
    simpa [matchingSectorContoursNear, endpoint] using hend
  have hcut : ¬ matchingSectorContourHat n Θ₁ Θ₂ M endpoint.val ⊆
      matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r := by
    intro h
    apply hnot
    exact Finset.mem_filter.mpr ⟨endpoint.property, h⟩
  obtain ⟨x, hxhat, hxnot⟩ := Set.not_subset.mp hcut
  have hroot : v ∈ matchingCylinderContourRegion
      (matchingSectorGeometricContour n Θ₁ Θ₂ M i.val) := Or.inl hfill
  have hdist : matchingCylinderDistanceWithin v x
      (15 * simpleContourPathDataMass d) := by
    simpa [simpleContourPathDataMass, k, i, q] using
      matchingSectorContinuation_geometry_bound M k i q v x hroot hxhat
        (hsimple.2.2.1)
  by_contra hr
  have hr' : 15 * simpleContourPathDataMass d ≤ r := Nat.le_of_not_ge hr
  have hdist' := matchingCylinderDistanceWithin_mono hdist hr'
  apply hxnot
  exact ⟨v, hvA, matchingCylinderDistanceWithin_symm_local hdist'⟩

/-- Reweighting the path series at half temperature pays the distance to the cutoff, using the
mass lower bound for exceptional paths (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem simpleContourPathDataTransferWeight_tsum_le_radiusFactor
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (β : ℝ) (hβ : 0 ≤ β) :
    (∑' j, simpleContourPathLevel β S A
      {γ : S | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r} j) ≤
      Real.exp (-(7 / 240 : ℝ) * β * r) *
        ∑' j, simpleContourPathLevel (β / 2) S A
          {γ : S | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r} j := by
  let removed : Set {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S} :=
    {γ | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r}
  rw [← simpleContourPathDataTransferWeight_sum_eq_tsum S A removed β,
    ← simpleContourPathDataTransferWeight_sum_eq_tsum S A removed (β / 2)]
  calc
    (∑ d : SimpleContourPathData S A removed,
      simpleContourPathDataTransferWeight β d) ≤
      ∑ d : SimpleContourPathData S A removed,
        Real.exp (-(7 / 240 : ℝ) * β * r) *
          simpleContourPathDataTransferWeight (β / 2) d := by
            apply Finset.sum_le_sum
            intro d hd
            have hm := simpleContourPathDataMass_ge_radius_of_removedEndpoint M S A r d
            have hmass : (r : ℝ) ≤ 15 * (simpleContourPathDataMass d : ℝ) := by
              exact_mod_cast hm
            have hcoeff : (7 / 240 : ℝ) * β * (r : ℝ) ≤
                (7 / 16 : ℝ) * β * (simpleContourPathDataMass d : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left hmass
                (show 0 ≤ (7 / 240 : ℝ) * β by positivity)
              nlinarith
            have harg : -(7 / 8 : ℝ) * β * (simpleContourPathDataMass d : ℝ) ≤
                (-(7 / 240 : ℝ) * β * r) +
                  (-(7 / 8 : ℝ) * (β / 2) * (simpleContourPathDataMass d : ℝ)) := by
              nlinarith
            rw [simpleContourPathDataTransferWeight_eq_exp_mass,
              simpleContourPathDataTransferWeight_eq_exp_mass]
            calc
              Real.exp (-(7 / 8 : ℝ) * β * (simpleContourPathDataMass d : ℝ)) ≤
                  Real.exp ((-(7 / 240 : ℝ) * β * r) +
                    (-(7 / 8 : ℝ) * (β / 2) *
                      (simpleContourPathDataMass d : ℝ))) :=
                Real.exp_le_exp.mpr harg
              _ = Real.exp (-(7 / 240 : ℝ) * β * r) *
                  Real.exp (-(7 / 8 : ℝ) * (β / 2) *
                    (simpleContourPathDataMass d : ℝ)) := by rw [Real.exp_add]
    _ = Real.exp (-(7 / 240 : ℝ) * β * r) *
        (∑ d : SimpleContourPathData S A removed,
          simpleContourPathDataTransferWeight (β / 2) d) := by
        rw [← Finset.mul_sum]

private theorem simpleContourPathLevel_nonneg
    {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (β : ℝ) (S : Finset (Contour L height))
    (A : Finset (CubeClass L)) (removed : Set S) (n : ℕ) :
    0 ≤ simpleContourPathLevel β S A removed n := by
  unfold simpleContourPathLevel filteredContourPathLevel
  apply Finset.sum_nonneg
  intro color hc
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact mul_nonneg (by dsimp [contourPathActivity, activity]; positivity)
      (contourContinuationWeight_nonneg (contourTransfer β S)
        (fun γ δ => by
          dsimp [contourTransfer]
          split_ifs
          · dsimp [contourPathActivity, activity]
            positivity
          · exact le_rfl) n i p)
  · exact le_rfl

private theorem matchingSectorGasAllowedPair_finite
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S S' : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    Finite (ContourGas.GasAllowedPair
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := by
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let f₁ : ContourGas.GasAllowedFamily (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → S.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have hf₁ : Function.Injective f₁ := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : S.powerset => X.val) h
  let f₂ : ContourGas.GasAllowedFamily (G := G)
      (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → S'.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have hf₂ : Function.Injective f₂ := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : S'.powerset => X.val) h
  letI : Finite (ContourGas.GasAllowedFamily (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Finite.of_injective f₁ hf₁
  letI : Finite (ContourGas.GasAllowedFamily (G := G)
      (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Finite.of_injective f₂ hf₂
  exact inferInstance

/- Statement — `prop:ising-contour-kernel#restricted-gas-tv`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_restrictedGasTV :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)),
          ∀ r : ℕ,
            ∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
              let S' := matchingSectorContoursNear n Θ₁ Θ₂ M S A r
              let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                (contourSectorHeight n Θ₁ Θ₂ M)
              let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := fun γ =>
                contourBoltzmannActivity β γ
              let π := ContourGas.finiteLaw (G := G) z S
              let ρ := ContourGas.finiteLaw (G := G) z S'
              contourWindowTV π ρ reference A ≤
                C * (A.card : ℝ) * Real.exp (-c * β * r)
```

- Large inverse temperature: `β₀ ≤ β`.
- Quantifiers over every matching sector and finite larger family: `n Θ₁ Θ₂ M S`.
- Radius and finite window: `r` and `A`; `D` is `matchingSectorWindowNeighborhood ... A r`.
- Smaller allowed gas: `S'` filters `S` by the source condition `hatγ ⊆ D`.
- Common reference spins and normalized gas laws: `reference`, `π`, and `ρ`.
- Conclusion: window-spin total variation with constants `C,c` independent of all cylinder,
  sector, family, radius, window and reference data.
-/
theorem isingContourKernel_restrictedGasTV :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)),
          ∀ r : ℕ,
            ∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
              let S' := matchingSectorContoursNear n Θ₁ Θ₂ M S A r
              let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                (contourSectorHeight n Θ₁ Θ₂ M)
              let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := fun γ =>
                contourBoltzmannActivity β γ
              let π := ContourGas.finiteLaw (G := G) z S
              let ρ := ContourGas.finiteLaw (G := G) z S'
              contourWindowTV π ρ reference A ≤
                C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨βpath, B, cpath, hβpath, hB, hcpath, hbound⟩ :=
    isingContourKernel_pathWeightBound
  refine ⟨2 * βpath, 2 * B, 7 / 240, by positivity, by positivity,
    by norm_num, ?_⟩
  intro β hβ n Θ₁ Θ₂ M S r A reference
  have hβlarge : βpath ≤ β := by nlinarith
  have hβhalf : βpath ≤ β / 2 := by nlinarith
  let S' := matchingSectorContoursNear n Θ₁ Θ₂ M S A r
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := fun γ =>
    contourBoltzmannActivity β γ
  let π := ContourGas.finiteLaw (G := G) z S
  let ρ := ContourGas.finiteLaw (G := G) z S'
  have hS' : S' ⊆ S := Finset.filter_subset _ _
  have hβnonneg : 0 ≤ β := by nlinarith [hβpath]
  obtain ⟨κ, hκ, hκ', hbody⟩ := hbound β hβlarge
  obtain ⟨htv, hsummable, hpath⟩ := hbody n Θ₁ Θ₂ M S S' hS' A reference
  obtain ⟨κhalf, hκhalf, hκhalf', hbodyhalf⟩ := hbound (β / 2) hβhalf
  obtain ⟨_, hsummableHalf, hpathHalf⟩ :=
    hbodyhalf n Θ₁ Θ₂ M S S' hS' A reference
  have hscale := simpleContourPathDataTransferWeight_tsum_le_radiusFactor
    M S A r β hβnonneg
  have hlevelNonneg (j : ℕ) :
      0 ≤ simpleContourPathLevel β S A {γ : S | γ.val ∉ S'} j :=
    simpleContourPathLevel_nonneg β S A {γ : S | γ.val ∉ S'} j
  have hpathNonneg : 0 ≤ ∑' j,
      simpleContourPathLevel β S A {γ : S | γ.val ∉ S'} j :=
    tsum_nonneg hlevelNonneg
  have hremovedEN := ContourGas.removedComponentEvent_mass_le_pathLevel_tsum
    β hβnonneg S S' hS' A π ρ hsummable
  have hhalfBound :
      (∑' j, simpleContourPathLevel (β / 2) S A {γ : S | γ.val ∉ S'} j) ≤
        2 * B * (A.card : ℝ) := by
    have hden : 0 < 1 - κhalf := by linarith
    have hcontract : 1 ≤ 2 * (1 - κhalf) := by linarith
    have hnum : 0 ≤ B * (A.card : ℝ) * Real.exp (-cpath * (β / 2)) := by
      positivity
    have hfrac : B * (A.card : ℝ) * Real.exp (-cpath * (β / 2)) /
        (1 - κhalf) ≤ 2 * (B * (A.card : ℝ) * Real.exp (-cpath * (β / 2))) := by
      apply (div_le_iff₀ hden).2
      nlinarith [mul_le_mul_of_nonneg_left hcontract hnum]
    have hexp : Real.exp (-cpath * (β / 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hcpath])
    calc
      _ ≤ B * (A.card : ℝ) * Real.exp (-cpath * (β / 2)) /
          (1 - κhalf) := hpathHalf
      _ ≤ 2 * (B * (A.card : ℝ) * Real.exp (-cpath * (β / 2))) := hfrac
      _ = (2 * B * (A.card : ℝ)) * Real.exp (-cpath * (β / 2)) := by ring
      _ ≤ 2 * B * (A.card : ℝ) := by
        have hcoeff : 0 ≤ 2 * B * (A.card : ℝ) := by positivity
        calc
          (2 * B * (A.card : ℝ)) * Real.exp (-cpath * (β / 2)) ≤
              (2 * B * (A.card : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp hcoeff
          _ = 2 * B * (A.card : ℝ) := by ring
  have hseries :
      (∑' j, simpleContourPathLevel β S A {γ : S | γ.val ∉ S'} j) ≤
        Real.exp (-(7 / 240 : ℝ) * β * r) *
          (∑' j, simpleContourPathLevel (β / 2) S A
            {γ : S | γ.val ∉ S'} j) := by
    exact hscale
  have hseriesBound :
      (∑' j, simpleContourPathLevel β S A {γ : S | γ.val ∉ S'} j) ≤
        Real.exp (-(7 / 240 : ℝ) * β * r) * (2 * B * (A.card : ℝ)) :=
    hseries.trans (mul_le_mul_of_nonneg_left hhalfBound (Real.exp_pos _).le)
  letI : Finite (ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M))) :=
    matchingSectorGasAllowedPair_finite M S S'
  letI : Fintype (ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Fintype.ofFinite _
  let eventENN : ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → ENNReal := fun p =>
    if ContourGas.removedComponentEvent (G := G)
        (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (contourWindowTypes A) p then
      ContourGas.lawPMF π p.1 * ContourGas.lawPMF ρ p.2 else 0
  let eventReal : ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → ℝ := fun p =>
    if ContourGas.removedComponentEvent (G := G)
        (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (contourWindowTypes A) p then ContourGas.pairProbability π ρ p else 0
  have heventSum : (∑' p, eventReal p) = (∑' p, eventENN p).toReal := by
    calc
      _ = ∑ p, eventReal p := by rw [tsum_fintype]
      _ = ∑ p, (eventENN p).toReal := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases he : ContourGas.removedComponentEvent (G := G)
            (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (contourWindowTypes A) p
        · simp [eventReal, eventENN, he, ContourGas.pairProbability,
            ContourGas.probability, ENNReal.toReal_mul]
        · simp [eventReal, eventENN, he]
      _ = (∑ p, eventENN p).toReal := by
        rw [ENNReal.toReal_sum]
        intro p hp
        by_cases he : ContourGas.removedComponentEvent (G := G)
            (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (contourWindowTypes A) p
        · simp only [eventENN, if_pos he]
          exact ENNReal.mul_ne_top ((ContourGas.lawPMF π).apply_ne_top _)
            ((ContourGas.lawPMF ρ).apply_ne_top _)
        · simp [eventENN, he]
      _ = (∑' p, eventENN p).toReal := by rw [tsum_fintype]
  have hEventReal : (∑' p, eventReal p) ≤
      ∑' j, simpleContourPathLevel β S A {γ : S | γ.val ∉ S'} j := by
    calc
      _ = (∑' p, eventENN p).toReal := heventSum
      _ ≤ (ENNReal.ofReal (∑' j, simpleContourPathLevel β S A
          {γ : S | γ.val ∉ S'} j)).toReal :=
        ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hremovedEN
      _ = _ := ENNReal.toReal_ofReal hpathNonneg
  change contourWindowTV π ρ reference A ≤
    2 * B * (A.card : ℝ) * Real.exp (-(7 / 240 : ℝ) * β * r)
  calc
    contourWindowTV π ρ reference A ≤ ∑' p, eventReal p := htv
    _ ≤ ∑' j, simpleContourPathLevel β S A {γ : S | γ.val ∉ S'} j := hEventReal
    _ ≤ Real.exp (-(7 / 240 : ℝ) * β * r) * (2 * B * (A.card : ℝ)) := hseriesBound
    _ = 2 * B * (A.card : ℝ) * Real.exp (-(7 / 240 : ℝ) * β * r) := by ring

end TiltedIsing.Impl.Ising

end

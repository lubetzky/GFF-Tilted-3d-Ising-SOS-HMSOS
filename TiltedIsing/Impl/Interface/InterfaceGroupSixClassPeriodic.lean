-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedSixClasses
public import TiltedIsing.Impl.Lozenge.GeometryMixedPeriodicCounts
public import TiltedIsing.Impl.Lozenge.GeometryMarkedUnionPresentation

/-! # Six classes of a union of enlarged components with remainder (generic form)

Step 5 of the proof of Proposition 4.15 [`st:interface-completion-grassmann`] (a low-cost group is enlarged by its witness, and `lem:marked-union-envelopes` then applies to the absolute envelopes) together with `prop:periodic-witness` (Proposition 3.10 [`prop:periodic-witness`]) for the unions of the retained rows
of several components.  This is the geometric content of the source's union step for a fat *group*
pattern: a family of components `j`, each either `bad` (low cost: replaced by its periodic stack
witness `W j ⊇ T j`, with the counts of `PeriodicStackWitnessConclusion`) or kept (`T j`), whose union
`P` is connected, has the following six-class presentation.

The statement is the exact analogue of the `periodicMixedSixClass_of_systole`
(HMSOS, `GeometryMixedSixClasses`), with the footprint family replaced by an arbitrary family of tile
sets and the multiplicity `25` replaced by the parameter `a` (`Σ_j |T j| ≤ a |P|`; `a = 1` for pairwise
disjoint `T j ⊆ P`).  The budgets are charged to `|T j|`, not to `|W j|`, so that no factor `R` is lost.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge Set
open scoped Classical
noncomputable section

local instance groupSixClassTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _
local instance groupSixClassVertexEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- **Six-class presentation of a union of enlarged components** (generic form of the fat-group
verification, Step 5 of the proof of Proposition 4.15 [`st:interface-completion-grassmann`]).  `bad j` marks the low-cost components, whose pieces `Ps j` carry a periodic
stack witness `W j ⊇ T j` (`PeriodicStackWitnessConclusion`); the other components are kept as `T j`.
Assume `P` is the union, connected, with good mass `Σ_{j not bad} |T j| ≤ d |P|` and `Σ_j |T j| ≤ a |P|`.
Then `P` has a six-class presentation with remainder fraction `d + a C L/B` and exceptional fraction
`a C R²/L`, for every root. -/
theorem interfaceGroupSixClass_of_witnesses
    {n Θ₁ Θ₂ : ℕ+} (C c R L B d a : ℝ) (hC : 0 ≤ C) (hR : 2 ≤ R) (hL : 0 < L) (hB : 0 < B)
    (hsys : 2 < flatTorusSystole n Θ₁ Θ₂)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (Mh : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hMh : ∀ e ∈ φ, Mh.val e.1 = edgeOrientation e.1 e.2)
    {ι : Type*} [Fintype ι]
    (T W : ι → Finset (PeriodicTile n Θ₁ Θ₂)) (Ps : ι → Finset StackCoverPiece) (bad : ι → Prop)
    (hT : ∀ j, (T j : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    (hw : ∀ j, bad j → PeriodicStackWitnessConclusion n Θ₁ Θ₂ C c R L B φ (T j) (W j)
      (fun i : ↥(Ps j) => i.1))
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : P = Finset.univ.biUnion (fun j => if bad j then W j else T j))
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (hgood : (∑ j, if bad j then (0 : ℝ) else ((T j).card : ℝ)) ≤ d * P.card)
    (hmass : (∑ j, ((T j).card : ℝ)) ≤ a * P.card) :
    ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ P,
      ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R (d + a * (C * L / B))
          (a * (C * R ^ 2 / L)) P.card root,
        p.tiles = periodicTilePattern n Θ₁ Θ₂ P := by
  classical
  intro root hroot
  let V := fun j => if bad j then W j else T j
  let U := fun j i => if bad j then
    projectedTubeClassTiles n Θ₁ Θ₂ φ (retainedRow (fun i : ↥(Ps j) => i.1) L)
      (sixTubeClassPair i) R else ∅
  let E := fun j => if bad j then
    periodicRowRemainder n Θ₁ Θ₂ (T j) (fun i : ↥(Ps j) => i.1) L else T j
  let Z := fun j i => if bad j then
    projectedTubeClassCenters n Θ₁ Θ₂ (retainedRow (fun i : ↥(Ps j) => i.1) L)
      (sixTubeClassPair i) else ∅
  have hdecomp (j : ι) : V j = (Finset.univ.biUnion (U j)) ∪ E j := by
    by_cases hj : bad j
    · apply Finset.coe_injective
      simp only [V, hj, ite_true, U, E]
      rw [(hw j hj).construction, periodicStackEnlargement_class_decomposition]
      simp only [Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
        Set.iUnion_true]
    · simp [V, U, E, hj]
  have hTP (j : ι) : T j ⊆ P := by
    intro q hq
    rw [hP]
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    dsimp only [V] at *
    split_ifs with hj
    · exact (hw j hj).contains hq
    · exact hq
  have hPE : P = (Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => U j i) ∪
      Finset.univ.biUnion E := by
    have hP' : P = Finset.univ.biUnion V := hP
    rw [hP']
    ext q
    simp only [hdecomp, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj | hj⟩
      · obtain ⟨i, hi⟩ := hj
        exact Or.inl ⟨i, j, hi⟩
      · exact Or.inr ⟨j, hj⟩
    · rintro (⟨i, j, hij⟩ | ⟨j, hj⟩)
      · exact ⟨j, Or.inl ⟨i, hij⟩⟩
      · exact ⟨j, Or.inr hj⟩
  have hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ := by
    intro q hq
    rw [hP] at hq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    by_cases hb : bad j
    · exact (hw j hb).in_tiling (by simpa [hb] using hj)
    · exact hT j (show q ∈ T j from by simpa only [hb, ite_false] using hj)
  have hclosure (j : ι) (i : Fin 6) : periodicPatternSupport n Θ₁ Θ₂ (U j i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ φ
        (flatTorusBallUnion n Θ₁ Θ₂ (Z j i : Set _) R) := by
    by_cases hj : bad j
    · simp only [U, Z, hj, ite_true]
      exact (periodicTilePattern_support n Θ₁ Θ₂ _).symm.trans
        (projectedTubeClass_support n Θ₁ Θ₂ φ hφ Mh hMh _ _ R)
    · ext v
      simp [U, Z, hj, periodicPatternSupport, flatTorusBallUnion,
        mem_quotientTilingClosureSupport, tilingClosure, diagonalArea]
  have hclosureAll (i : Fin 6) : periodicPatternSupport n Θ₁ Θ₂
      (Finset.univ.biUnion fun j => U j i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ φ
        (flatTorusBallUnion n Θ₁ Θ₂ (Finset.univ.biUnion (fun j => Z j i) : Set _) R) := by
    have hs := markedPatternSupport_biUnion n Θ₁ Θ₂ (fun j => periodicTilePattern n Θ₁ Θ₂ (U j i))
    have hp : periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion fun j => U j i) =
        Finset.univ.biUnion (fun j => periodicTilePattern n Θ₁ Θ₂ (U j i)) :=
      Finset.biUnion_image
    rw [← periodicTilePattern_support, hp, hs]
    simp only [periodicTilePattern_support, hclosure]
    rw [flatTorusBallUnion_finite_biUnion, quotientTilingClosureSupport_finite_iUnion]
  have hLB : 0 ≤ C * L / B := by positivity
  have hRL : 0 ≤ C * R ^ 2 / L := by positivity
  have hE (j : ι) : ((E j).card : ℝ) ≤
      (if bad j then (0 : ℝ) else ((T j).card : ℝ)) + C * L / B * (T j).card := by
    by_cases hj : bad j
    · simpa only [E, hj, ite_true, zero_add] using (hw j hj).remainder_size
    · simp only [E, hj, ite_false]
      exact le_add_of_nonneg_right (by positivity)
  have hEAll : ((Finset.univ.biUnion E).card : ℝ) ≤ (d + a * (C * L / B)) * P.card := by
    calc
      _ ≤ ∑ j, ((E j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le (s := Finset.univ) (t := E)
      _ ≤ ∑ j, ((if bad j then (0 : ℝ) else ((T j).card : ℝ)) + C * L / B * (T j).card) :=
        Finset.sum_le_sum (fun j _ => hE j)
      _ = (∑ j, if bad j then (0 : ℝ) else ((T j).card : ℝ)) +
            C * L / B * ∑ j, ((T j).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ d * P.card + C * L / B * (a * P.card) :=
        add_le_add hgood (mul_le_mul_of_nonneg_left hmass hLB)
      _ = (d + a * (C * L / B)) * P.card := by ring
  have hX (j : ι) : (∑ i : Fin 6, ((periodicOrientedTiles (sixTubeClassPair i).2
      (periodicTilePattern n Θ₁ Θ₂ (U j i))).card : ℝ)) ≤ C * R ^ 2 / L * (T j).card := by
    by_cases hj : bad j
    · simpa only [U, hj, ite_true] using (hw j hj).fixedExceptional hsys (by positivity)
    · simp only [U, hj, ite_false, periodicTilePattern, Finset.image_empty, periodicOrientedTiles,
        Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero]
      positivity
  have hXAll : (∑ i : Fin 6, ((periodicOrientedTiles (sixTubeClassPair i).2
      (periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion fun j => U j i))).card : ℝ)) ≤
      a * (C * R ^ 2 / L) * P.card := by
    have hp (i : Fin 6) : periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion fun j => U j i) =
        Finset.univ.biUnion (fun j => periodicTilePattern n Θ₁ Θ₂ (U j i)) :=
      Finset.biUnion_image
    simp_rw [hp]
    exact markedClassExceptional_bound_of_sizeSum n Θ₁ Θ₂
      (fun j i => periodicTilePattern n Θ₁ Θ₂ (U j i)) (fun i => (sixTubeClassPair i).2)
      (fun j => (T j).card) (C * R ^ 2 / L) a P.card hRL hX hmass
  exact ⟨periodicPresentation_of_classes φ hφ Mh hMh P (Finset.univ.biUnion E)
    (fun i => Finset.univ.biUnion fun j => U j i)
    (fun i => Finset.univ.biUnion fun j => Z j i) (fun i => (sixTubeClassPair i).2)
    hPE hPφ hconn hclosureAll hEAll hXAll root hroot, rfl⟩

end
end TiltedIsing.Impl.Interface

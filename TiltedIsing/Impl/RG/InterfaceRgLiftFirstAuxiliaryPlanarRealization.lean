-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstSmallSheet
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEmbeddedCoefficient
import TiltedIsing.Impl.RG.CanonicalMatchingSupport
import TiltedIsing.Impl.Sos.PlanarHistoryReference
import TiltedIsing.Impl.Sos.PlanarHistoryActualRealization
import TiltedIsing.Impl.Interface.HistoryFootprintNonempty

/-! # Active periodic realizations of finite planar windows -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem periodicReference_vertical_active {n : ℕ+} (hn : 3 ≤ (n : ℕ))
    (ψ : PeriodicFootprintReference n n n) :
    AuxiliarySectorVerticalActive (interfaceMatchingSectorOf n n n hn ψ.matching.descend) := by
  obtain ⟨c, _, hc₁, hc₂⟩ := axisReferenceDot_exists 2 ψ.spin
    (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 ψ.monotone) 2) (ψ.ends 2) 0
  let e := plaquetteEdge c 2
  let q := projectPeriodicTile n n n e
  have he : e ∈ surfacePlaquetteImage ψ.spin := ⟨⟨(c, 2), hc₁, hc₂⟩, rfl⟩
  have hq := referenceTiles_subset_canonicalMatching ψ (Set.mem_image_of_mem _ he)
  obtain ⟨hb, ho⟩ := canonicalMatchingTiles_spec ψ.matching.descend q hq
  have hor : q.2 = 2 := plaquetteEdge_orientation c 2
  change 0 < lozengeCount n n n ψ.matching.descend 2
  unfold lozengeCount
  have hor' : ψ.matching.descend.orientation (q.1.1, true) = 2 := by
    rw [show (q.1.1, true) = q.1 from Prod.ext rfl hb.symm]
    exact ho.symm.trans hor
  letI : Nonempty {v : DiagonalTorus n n n // ψ.matching.descend.orientation (v, true) = 2} :=
    ⟨⟨q.1.1, hor'⟩⟩
  exact Nat.card_pos

private theorem projectedWindow_support (n : ℕ+) (T : Finset (HexVertex × HexVertex))
    (hedge : ∀ e ∈ T, honeycomb.Adj e.1 e.2) :
    (periodicPatternSupport n n n (T.image (projectPeriodicTile n n n)) : Set _) =
      quotientHex (diagonalLattice n n n) '' (triangleSupport T : Set HexVertex) := by
  rw [← Finset.coe_image]
  have he : periodicPatternSupport n n n (T.image (projectPeriodicTile n n n)) =
      (triangleSupport T).image (quotientHex (diagonalLattice n n n)) := by
    convert periodicPatternSupport_project n n n T hedge using 1 <;>
      ext e <;> simp only [periodicPatternSupport, Finset.mem_biUnion, Finset.mem_image]
  exact congrArg (fun F : Finset (QuotientHexVertex (diagonalLattice n n n)) =>
    (F : Set (QuotientHexVertex (diagonalLattice n n n)))) he

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §4.1.1 [`sec:canonical-extension`]).
-- Every finite connected planar patch contained in a proper continuation
-- occurs in active matchings of every sufficiently large equal-slope
-- torus. Its lift is a whole component, its tile projection is injective,
-- and a proper continuation agrees with the matching on that component.
theorem auxiliaryLiftFirst_planarPatch_activeRealization
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hconn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected) :
    ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      ∃ (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n n n))
        (P : TorusPartialMatching (diagonalLattice n n n)) (root : P.liftSupport)
        (ψ : PlanarFootprintReference),
        ((quotientHoneycomb _).induce P.support).Connected ∧
        P.ContainedIn (honeycombTorusMatchingEquiv n n n hn M) ∧
        P.componentStabilizer root = ⊥ ∧
        (triangleSupport T : Set HexVertex) = P.liftComponent root ∧
        (T : Set _) ⊆ ψ.tiling ∧
        T.image (projectPeriodicTile n n n) ⊆ canonicalMatchingTiles M ∧
        Set.InjOn (projectPeriodicTile n n n) (T : Set _) ∧
        (∀ c, MeetsW (P.liftComponent root) c → ψ.spin c =
          auxiliaryReference (interfaceMatchingSectorOf n n n hn M) c) ∧
        P.support = periodicPatternSupport n n n (T.image (projectPeriodicTile n n n)) ∧
        AuxiliarySectorVerticalActive (interfaceMatchingSectorOf n n n hn M) := by
  have face (e : ↥T) : ∃ q : SurfacePlaquette φ.spin, surfacePlaquetteEdge φ.spin q = e.val :=
    hTiles e.property
  choose q hq using face
  let W := Finset.univ.biUnion fun e : ↥T =>
    {(q e).val.1, (q e).val.1 + TiltedIsing.unitVec (q e).val.2}
  obtain ⟨N, hN⟩ := planarHistory_reference_realization φ W
  obtain ⟨r, hr, hball⟩ := planarHistory_finite_centroid_bound T
  obtain ⟨B, hB⟩ := exists_nat_gt (6 * (r + 1))
  refine ⟨max 3 (max N B), fun n hn₀ => ?_⟩
  have hn : 3 ≤ (n : ℕ) := (le_max_left _ _).trans hn₀
  have hnN : N ≤ (n : ℕ) := (le_max_left _ _).trans ((le_max_right _ _).trans hn₀)
  have hnB : B ≤ (n : ℕ) := (le_max_right _ _).trans ((le_max_right _ _).trans hn₀)
  have hwidth : 6 * (r + 1) < (n : ℕ) := hB.trans_le (by exact_mod_cast hnB)
  obtain ⟨χ, hχ⟩ := hN n hnN
  let M := χ.matching.descend
  let π := projectPeriodicTile n n n
  have hχT : (T : Set _) ⊆ surfacePlaquetteImage χ.spin := by
    intro e he
    let j : ↥T := ⟨e, he⟩
    let b := (q j).val
    have h₁ : b.1 ∈ W := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [b]⟩
    have h₂ : b.1 + TiltedIsing.unitVec b.2 ∈ W :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [b]⟩
    exact ⟨⟨b, (hχ _ h₁).trans (q j).property.1, (hχ _ h₂).trans (q j).property.2⟩, hq j⟩
  have hmatch : T.image π ⊆ canonicalMatchingTiles M := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    exact referenceTiles_subset_canonicalMatching χ (Set.mem_image_of_mem _ (hχT he))
  have hedge (e) (he : e ∈ T) : honeycomb.Adj e.1 e.2 := φ.isPerfectMatching.1 e (hTiles he)
  have hblack (e) (he : e ∈ T) : e.1.2 = true :=
    (surfacePlaquetteImage_black_white φ.spin (hTiles he)).1
  let lifted := rgGeometricLift (T.image π) 0 r
  have hsubset : (T : Set (HexVertex × HexVertex)) ⊆ (lifted : Set (HexVertex × HexVertex)) := by
    intro e he
    exact (mem_rgGeometricLift _ _ _ _).mpr
      ⟨(hball e he).1, (hball e he).2, hedge e he, hblack e he, Finset.mem_image_of_mem _ he⟩
  have hinj : Set.InjOn π (T : Set _) :=
    (rgGeometricLift_injective (T.image π) 0 r (by linarith)).mono hsubset
  obtain ⟨P, hP, hPM, _⟩ := auxiliaryCommonWindow_partialMatching hn M M (T.image π) hmatch hmatch
  have hquot : quotientHex (diagonalLattice n n n) '' (triangleSupport T : Set HexVertex) = P.support :=
    ((projectedWindow_support n T hedge).symm.trans hP.symm)
  have hPc : ((quotientHoneycomb _).induce P.support).Connected := by
    let Λ := diagonalLattice n n n
    let f : (honeycomb.induce (triangleSupport T : Set HexVertex)) →g
        ((quotientHoneycomb Λ).induce P.support) :=
      { toFun := fun v => ⟨quotientHex Λ v.val, hquot ▸ Set.mem_image_of_mem _ v.property⟩
        map_rel' := fun {v w} hw =>
          (quotientHoneycomb_adj_iff Λ _ _).mpr ⟨v.val, w.val, rfl, rfl, hw⟩ }
    apply hconn.map f
    intro v
    have hv : v.val ∈ quotientHex Λ '' (triangleSupport T : Set HexVertex) := by
      rw [hquot]
      exact v.property
    obtain ⟨w, hw, he⟩ := hv
    exact ⟨⟨w, hw⟩, Subtype.ext he⟩
  have hcent (v : HexVertex) (hv : v ∈ triangleSupport T) :
      periodDistance true (triangleCenter v) 0 ≤ r := by
    obtain ⟨e, he, rfl | rfl⟩ := (mem_triangleSupport_iff T v).mp hv
    · exact (hball e he).1
    · exact (hball e he).2
  obtain ⟨root, hroot, ht⟩ :=
    auxiliaryLiftFirst_boundedSheet P T hquot hconn 0 r hwidth hcent
  obtain ⟨ψ, hψ, hspin⟩ := auxiliaryLiftFirst_exists_planarReference_containing_embeddedTiles
    hn M P root T ht hroot hedge hblack hmatch
  exact ⟨hn, M, P, root, ψ, hPc, hPM, ht, hroot, hψ, hmatch, hinj, hspin, hP,
    periodicReference_vertical_active hn χ⟩

end
end TiltedIsing.Impl.RG

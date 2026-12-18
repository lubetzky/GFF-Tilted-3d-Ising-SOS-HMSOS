-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalRootedLift
public import TiltedIsing.Impl.RG.CanonicalCompletionExceptions

/-! # The canonical rooted fat family is a planar/periodic union

§4.1.1 [`sec:canonical-extension`]. References and lift choices are existential witnesses,
not labels counted in the family. The small part is the projection of a
single planar rooted family; the large part lies in the periodic family.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable
local instance canonicalFatRootedCountTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Project unordered planar matching patterns using the existing
physical sorting rotation and quotient triangle map. -/
def canonicalUnorderedProjection (n Θ₁ Θ₂ : ℕ+) (Q : Finset (Sym2 HexVertex)) :
    Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :=
  Q.image (Sym2.map (fun x => quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex x)))

/-- Forgetting endpoint order commutes with the actual canonical projection. -/
theorem CanonicalPlanarExtension.unordered_projection {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P) :
    canonicalUnorderedProjection n Θ₁ Θ₂ (sixUnionUnorderedPattern E.pattern) =
      periodicTilePattern n Θ₁ Θ₂ P := by
  let U := E.pattern.image sortingRotateEdge
  have hu : ∀ e ∈ U, honeycomb.Adj e.1 e.2 := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact sortingRotateHex_adj (E.reference.isPerfectMatching.1 _ (E.in_reference hf))
  have hp : U.image (projectPeriodicTile n Θ₁ Θ₂) = P := by
    rw [Finset.image_image]
    exact E.projects
  have h := periodicTilePattern_project n Θ₁ Θ₂ U hu
  rw [hp] at h
  apply Finset.ext
  intro q
  have hh := Finset.ext_iff.mp h.symm q
  simpa only [U,canonicalUnorderedProjection,sixUnionUnorderedPattern,Finset.image_image,
    Finset.mem_image,Function.comp_def,Sym2.map_mk,sortingRotateEdge] using hh

/-- The unlabelled canonical rooted fat family of §4.1.1 [`sec:canonical-extension`].
Connected partial matchings are read on the existing unordered torus
lozenge carrier. A reference or a coefficient decomposition is not counted. -/
def rootedCanonicalFatPatterns (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (n Θ₁ Θ₂ : ℕ+)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  {Q | ∃ P : Finset (PeriodicTile n Θ₁ Θ₂), P.card = s ∧
    periodicTilePattern n Θ₁ Θ₂ P = Q ∧ root ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected ∧
    (canonicalCoefficients K hK β hR P).2.2 ≠ 0}

/-- Root at a fixed covering lift. The whole canonical fat family lies
in the union of one projected planar rooted family and the periodic one. -/
theorem rootedCanonicalFatPatterns_subset_union
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ)) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : HexVertex) (s : ℕ) :
    rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂
        (quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r)) s ⊆
      canonicalUnorderedProjection n Θ₁ Θ₂ '' rootedMixedFatPatterns β hR r s ∪
        rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂
          (quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r)) s := by
  intro Q hQ
  obtain ⟨P,hcard,hPQ,hr,hconn,hfat⟩ := hQ
  by_cases hs : IsSmallCanonicalPattern K hK P
  · have he : Nonempty (CanonicalPlanarExtension P) := by
      by_contra he
      rw [canonicalCoefficients_small_unextendable K hK β hR P hs he] at hfat
      exact hfat rfl
    let E := Classical.choice he
    obtain ⟨F,hroot,hFE⟩ := E.exists_rooted r hr β hR
    have hcoef : F.coefficients β hR = canonicalCoefficients K hK β hR P :=
      hFE.trans (canonicalCoefficients_small_eq K hK hn β hR P hs E).symm
    have hz : mixedFatCoefficient F.reference β hR F.pattern ≠ 0 := by
      have hh := congrArg (fun a : ENNReal × ENNReal × ENNReal => a.2.2) hcoef
      exact (show mixedFatCoefficient F.reference β hR F.pattern =
        (canonicalCoefficients K hK β hR P).2.2 from hh) ▸ hfat
    apply Or.inl
    refine ⟨sixUnionUnorderedPattern F.pattern,?_,?_⟩
    · exact ⟨by rwa [sixUnionUnorderedPattern_support],F.reference,F.pattern,
        F.card.trans hcard,rfl,hz⟩
    · exact F.unordered_projection.trans hPQ
  · have he : PeriodicPatternExtendable P := by
      by_contra he
      rw [canonicalCoefficients_large_unextendable K hK β hR P hs he] at hfat
      exact hfat rfl
    obtain ⟨φ,hφ⟩ := he
    have hc := congrArg (fun a : ENNReal × ENNReal × ENNReal => a.2.2)
      (canonicalCoefficients_large K hK β hR P hs φ hφ hconn)
    have hz : periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≠ 0 := by
      change (canonicalCoefficients K hK β hR P).2.2 =
        periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β)
          (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P at hc
      rw [← hc]
      exact hfat
    apply Or.inr
    refine ⟨?_,φ,periodicHmsosDefectActivity φ β,P,hcard,hPQ,hconn,hz⟩
    rw [← hPQ,periodicTilePattern_support]
    exact hr

/-- The planar/periodic union loses at most the sum of the two rooted
counts. This counts final patterns once, regardless of their references. -/
theorem rootedCanonicalFatPatterns_count_le
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ)) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : HexVertex) (s : ℕ)
    (hp : (rootedMixedFatPatterns β hR r s).Finite)
    (ht : (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r)) s).Finite) :
    (rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r)) s).Finite ∧
    (rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r)) s).ncard ≤
      (rootedMixedFatPatterns β hR r s).ncard +
        (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂
          (quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r)) s).ncard := by
  have hi := hp.image (canonicalUnorderedProjection n Θ₁ Θ₂)
  have hu := hi.union ht
  have hs := rootedCanonicalFatPatterns_subset_union K hK (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) hn β hR r s
  refine ⟨hu.subset hs,?_⟩
  exact (Set.ncard_le_ncard hs hu).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_image_le hp) _))

end
end TiltedIsing.Impl.RG

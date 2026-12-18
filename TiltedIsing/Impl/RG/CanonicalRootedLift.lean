-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalCovariance
public import TiltedIsing.Impl.RG.CanonicalCompletionBounds

/-! # Rooting the canonical planar lift at a specified covering triangle

§4.1.1 [`sec:canonical-extension`]. Translations by periods do not alter the torus pattern,
and planar covariance does not alter any of its coefficient parts.
This permits counting unlabelled projected patterns by planar rooted ones.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalRootedLiftTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- The actual projected triangle support of any canonical extension. -/
theorem CanonicalPlanarExtension.projected_support {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P) :
    periodicPatternSupport n Θ₁ Θ₂ P =
      (triangleSupport E.pattern).image (fun x => quotientHex (diagonalLattice n Θ₁ Θ₂)
        (sortingRotateHex x)) := by
  let U := E.pattern.image sortingRotateEdge
  have hu : ∀ e ∈ U, honeycomb.Adj e.1 e.2 := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact sortingRotateHex_adj (E.reference.isPerfectMatching.1 _ (E.in_reference hf))
  have hp : U.image (projectPeriodicTile n Θ₁ Θ₂) = P := by
    rw [Finset.image_image]
    exact E.projects
  have hs : triangleSupport U = (triangleSupport E.pattern).image sortingRotateHex :=
    triangleSupport_image_endpoints sortingRotateHex E.pattern
  have h := periodicPatternSupport_project n Θ₁ Θ₂ U hu
  rw [hp,hs] at h
  apply Finset.ext
  intro q
  have hh := Finset.ext_iff.mp h q
  simpa only [Finset.image_image,Finset.mem_image,Function.comp_def] using hh

/-- Translating a torus pattern by a period is the identity on its actual
tile codes, including their orientations and colors. -/
theorem canonicalPatternTranslation_eq_self_of_period {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (ht : sortingTranslation t ∈ diagonalLattice n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : canonicalPatternTranslation t P = P := by
  have hz : (QuotientAddGroup.mk (sortingTranslation t) : DiagonalTorus n Θ₁ Θ₂) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ht
  have he (p : PeriodicTile n Θ₁ Θ₂) : canonicalTileTranslation n Θ₁ Θ₂ t p = p := by
    simp [canonicalTileTranslation,hz]
  simp only [canonicalPatternTranslation,Equiv.finsetCongr_apply,Finset.map_eq_image,
    Equiv.coe_toEmbedding]
  simpa only [show (fun p : PeriodicTile n Θ₁ Θ₂ => canonicalTileTranslation n Θ₁ Θ₂ t p) = id
    from funext he] using (Finset.image_id : P.image id = P)

/-- A canonical extension can be rooted at any specified covering lift
of a triangle of P, with all full/thin/fat coefficients unchanged. -/
theorem CanonicalPlanarExtension.exists_rooted {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P)
    (root : HexVertex)
    (hr : quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex root) ∈
      periodicPatternSupport n Θ₁ Θ₂ P) (β : ℝ) (hR : 2 ≤ historyRadius β) :
    ∃ F : CanonicalPlanarExtension P,
      root ∈ triangleSupport F.pattern ∧ F.coefficients β hR = E.coefficients β hR := by
  classical
  rw [E.projected_support] at hr
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hr
  have hquot := (quotientHex_eq_iff _ _ _).mp he.symm
  have hcolor : root.2 = r.2 := hquot.2
  let t := root.1-r.1
  have hroot : translateHex t r = root := by
    apply Prod.ext
    · change r.1+(root.1-r.1) = root.1
      abel
    · exact hcolor.symm
  have ht : sortingTranslation t ∈ diagonalLattice n Θ₁ Θ₂ := by
    have hd : (sortingRotateHex root).1-(sortingRotateHex r).1 = sortingTranslation t := by
      ext <;> simp [sortingRotateHex,sortingTranslation,t,Prod.sub_def,hcolor] <;> ring
    exact hd ▸ hquot.1
  let G := E.translate t
  let F : CanonicalPlanarExtension P :=
    { pattern := G.pattern
      reference := G.reference
      in_reference := G.in_reference
      connected := G.connected
      projects := G.projects.trans (canonicalPatternTranslation_eq_self_of_period t ht P)
      injective := G.injective }
  refine ⟨F,?_,E.translate_coefficients t β hR⟩
  obtain ⟨e,he,hre⟩ := (mem_triangleSupport_iff _ _).mp hr
  apply (mem_triangleSupport_iff _ _).mpr
  refine ⟨translatedEdge t e,(mem_translatedPattern t E.pattern e).mpr he,?_⟩
  rcases hre with hre | hre
  · exact Or.inl (hroot.symm.trans (congrArg (translateHex t) hre))
  · exact Or.inr (hroot.symm.trans (congrArg (translateHex t) hre))

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Kasteleyn
public import TiltedIsing.Impl.Lozenge.GeometryMixedConfigurationGas
public import TiltedIsing.Impl.Lozenge.TorusSurface

/-!
# The planar lift of a finite-region matching

For Corollary 4.9 [`prop:hmsos-fermions`]: glue a finite-region matching to the fixed
exterior matching, and lift its height using the fixed boundary lift. The reconstructed stepped
surface differs from a diagonal translate of the boundary surface at only finitely many sites on
each coordinate fiber, so it retains all three fiber ends.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

/-- A fixed planar boundary lift pairs its exterior matching with the reference surface that
records its chosen height lift (Corollary 4.9 [`prop:hmsos-fermions`]). -/
structure HmsosFixedBoundaryLift where
  matching : PlaneHoneycombMatching
  reference : PlanarFootprintReference
  surface_eq : matchingSurface matching = reference.spin

/-- Package an exterior matching together with the chosen height lift that represents it. -/
def HmsosFixedBoundaryLift.ofSurface (T : PlaneHoneycombMatching)
    (φ : PlanarFootprintReference) (h : matchingSurface T = φ.spin) :
    HmsosFixedBoundaryLift := ⟨T, φ, h⟩

/-- On a black vertex inside the region, the glued plane matching is exactly the finite
perfect matching supplied by the graph datum (Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem honeycombRegionPlaneExtension_mate_eq_inside
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R) (M : BipartitePerfectMatching E.graph)
    (p : HexCoord) (hp : blackVertex p ∈ R) :
    (honeycombRegionPlaneExtension E T hclosed M).mate (blackVertex p) =
      whiteVertex ((honeycombRegionWhiteCoordEquiv E
        (M.1 ((honeycombRegionBlackCoordEquiv E).symm ⟨p, hp⟩))).1) := by
  rw [planeMatching_mate_black, honeycombRegionPlaneExtension_equiv,
    honeycombRegionPlaneEquiv_apply]
  simp [honeycombRegionPlaneMap, hp, honeycombRegionBlackCoordEquiv,
    honeycombRegionWhiteCoordEquiv]

/-- Changing finitely many sites of a binary integer fiber preserves its two ends
(Definition 2.1 [`def:tetris-charge`]). -/
theorem hasEnds_of_finiteChanges {ω η : ℤ → Bool} (hω : HasEnds ω)
    (hfinite : {z : ℤ | ω z ≠ η z}.Finite) : HasEnds η := by
  rcases hω with ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
  obtain ⟨l₀, hl₀⟩ := hfinite.bddBelow
  obtain ⟨r₀, hr₀⟩ := hfinite.bddAbove
  refine ⟨⟨min l l₀, ?_⟩, ⟨max r (r₀ + 1), ?_⟩⟩
  · intro z hz
    have hout : ¬ ω z ≠ η z := by
      intro hne
      have hbound := hl₀ hne
      have hz' : z < l₀ := lt_of_lt_of_le hz (min_le_right _ _)
      omega
    have heq : ω z = η z := by
      by_contra hne
      exact hout hne
    rw [← heq]
    exact hl z (lt_of_lt_of_le hz (min_le_left _ _))
  · intro z hz
    have hout : ¬ ω z ≠ η z := by
      intro hne
      have hbound := hr₀ hne
      have hz' : r₀ < z := lt_of_lt_of_le (by omega) hz
      omega
    have heq : ω z = η z := by
      by_contra hne
      exact hout hne
    rw [← heq]
    exact hr z (le_trans (le_max_left _ _) hz)

/-- Finite changes along each coordinate fiber preserve `HasFiberEnds` of a stepped surface
(Definition 2.1 [`def:tetris-charge`]). -/
theorem hasFiberEnds_of_finiteFiberChanges (i : Fin 3)
    (σ τ : Cube → Bool) (hσ : HasFiberEnds i σ)
    (hfinite : ∀ c, {z : ℤ | fiber i σ c z ≠ fiber i τ c z}.Finite) :
    HasFiberEnds i τ := by
  intro c
  exact hasEnds_of_finiteChanges (hσ c) (hfinite c)

/-- Translating a stepped surface preserves every coordinate-fiber end. -/
theorem hasFiberEnds_translate (i : Fin 3) (σ : Cube → Bool) (v : Cube)
    (hσ : HasFiberEnds i σ) :
    HasFiberEnds i (fun c => σ (c + v)) := by
  intro c
  let c' := c + v
  have hseq : fiber i (fun c => σ (c + v)) c =
      fun z => fiber i σ c' (z + cubeCoord v i) := by
    funext z
    fin_cases i <;> simp [fiber, setCubeCoord, c', cubeCoord, Prod.add_def]
  rw [hseq]
  rcases hσ c' with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  refine ⟨⟨L - cubeCoord v i, ?_⟩, ⟨R - cubeCoord v i, ?_⟩⟩
  · intro z hz
    apply hL
    omega
  · intro z hz
    apply hR
    omega

/-- A matching glued to the fixed exterior differs from that exterior only on vertices of
the finite region. -/
theorem hmsosRegionPlaneExtension_finiteDisagreementWithBoundary
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (B : HmsosFixedBoundaryLift)
    (hclosed : ∀ v ∈ R, B.matching.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) :
    {v : HexVertex |
      (honeycombRegionPlaneExtension E B.matching hclosed M).mate v ≠
        B.matching.mate v}.Finite := by
  apply R.finite_toSet.subset
  intro v hv
  by_contra hout
  have heq := honeycombRegionPlaneExtension_mate_eq_of_not_mem E B.matching
    hclosed M v hout
  exact hv heq

/-- The glued matching has all three coordinate-fiber ends. The fixed boundary lift gives the
ends outside the region; the finite-disagreement height lemma aligns the two height functions
outside a finite set, and `hasFiberEnds_of_finiteFiberChanges` transfers the ends back to the
glued surface (Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosRegionPlaneExtension_hasFiberEnds
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (B : HmsosFixedBoundaryLift)
    (hclosed : ∀ v ∈ R, B.matching.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) :
    ∀ i : Fin 3,
      HasFiberEnds i (matchingSurface (honeycombRegionPlaneExtension E B.matching hclosed M)) := by
  intro i
  let F := honeycombRegionPlaneExtension E B.matching hclosed M
  obtain ⟨c, hheight⟩ := matchingHeight_eq_const_off_finite_of_planeDisagreement F
    B.matching (hmsosRegionPlaneExtension_finiteDisagreementWithBoundary E B hclosed M)
  let boundaryTranslate : Cube → Bool := fun x =>
    matchingSurface B.matching (x - (c, c, c))
  have hboundary : HasFiberEnds i boundaryTranslate := by
    have hends := B.reference.ends i
    rw [← B.surface_eq] at hends
    simpa [boundaryTranslate, sub_eq_add_neg, Prod.add_def] using
      hasFiberEnds_translate i (matchingSurface B.matching) (-c, -c, -c) hends
  apply hasFiberEnds_of_finiteFiberChanges i boundaryTranslate (matchingSurface F) hboundary
  intro x
  let g : ℤ → HexCoord := fun z => diagProj (setCubeCoord x i z)
  have hg : Function.Injective g := by
    intro z₁ z₂ hz
    fin_cases i <;>
      simp [g, diagProj, setCubeCoord] at hz ⊢ <;> omega
  have hpre : {z : ℤ | g z ∈ {p : HexCoord |
      matchingHeight F p - matchingHeight B.matching p - c ≠ 0}}.Finite :=
    hheight.preimage (fun z₁ _ z₂ _ hz => hg hz)
  apply hpre.subset
  intro z hz
  by_contra hnot
  apply hz
  have hp : diagProj (setCubeCoord x i z - (c, c, c)) = g z := by
    simp [g, diagProj]
  have hk : (setCubeCoord x i z - (c, c, c)).2.2 =
      (setCubeCoord x i z).2.2 - c := by
    simp
  have hzero : matchingHeight F (g z) - matchingHeight B.matching (g z) - c = 0 := by
    by_contra hn
    exact hnot (by simpa [g] using hn)
  have hshift : matchingHeight F (g z) = matchingHeight B.matching (g z) + c := by
    omega
  have hiff : (setCubeCoord x i z).2.2 ≤ matchingHeight F (g z) ↔
      (setCubeCoord x i z).2.2 - c ≤ matchingHeight B.matching (g z) := by
    rw [hshift]
    omega
  have hsurf : matchingSurface F (setCubeCoord x i z) =
      matchingSurface B.matching (setCubeCoord x i z - (c, c, c)) := by
    simp only [matchingSurface, hp, hk]
    by_cases hleft : (setCubeCoord x i z).2.2 ≤ matchingHeight F (g z)
    · have hright := hiff.mp hleft
      simp [g, hleft, hright]
    · have hright : ¬ (setCubeCoord x i z).2.2 - c ≤ matchingHeight B.matching (g z) :=
        fun hright => hleft (hiff.mpr hright)
      simp [g, hleft, hright]
  simpa [fiber, boundaryTranslate] using hsurf.symm

/-- The source reference lift of the glued finite-region matching. Its tiling is exactly the
full matching `M ∪ T`, not a separately chosen reference tiling (Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] noncomputable def hmsosRegionPlaneExtensionReference
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (B : HmsosFixedBoundaryLift)
    (hclosed : ∀ v ∈ R, B.matching.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) : PlanarFootprintReference where
  spin := matchingSurface (honeycombRegionPlaneExtension E B.matching hclosed M)
  monotone := matchingSurface_monotone _
  ends := hmsosRegionPlaneExtension_hasFiberEnds E B hclosed M

/-- Projecting the reference just constructed recovers every edge of the glued plane matching.
-/
theorem hmsosRegionPlaneExtensionReference_tiling
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (B : HmsosFixedBoundaryLift)
    (hclosed : ∀ v ∈ R, B.matching.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) :
    (hmsosRegionPlaneExtensionReference E B hclosed M).tiling =
      Set.range (fun p : HexCoord =>
        (blackVertex p,
          (honeycombRegionPlaneExtension E B.matching hclosed M).mate (blackVertex p))) := by
  change surfacePlaquetteImage
      (matchingSurface (honeycombRegionPlaneExtension E B.matching hclosed M)) = _
  exact matchingSurface_image (honeycombRegionPlaneExtension E B.matching hclosed M)

end TiltedIsing.Impl.Dimers

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityTransport
public import TiltedIsing.Impl.Lozenge.GeometryTilingClosureTest
public import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes

/-! # Torus tiling closure determined inside a common pattern

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Work with the complete planar inverse image of the
common pattern; it is countable and need not fit in a period cell.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge MeasureTheory
noncomputable section
attribute [local instance] Classical.propDecidable

theorem surfacePlaquetteImage_black_white (σ : TiltedIsing.Impl.Tetris.Cube → Bool)
    {e : HexVertex × HexVertex} (he : e ∈ surfacePlaquetteImage σ) :
    e.1.2 = true ∧ e.2.2 = false := by
  obtain ⟨⟨⟨c, i⟩, hq⟩, rfl⟩ := he
  fin_cases i <;> exact ⟨rfl, rfl⟩

/-- An ordered honeycomb tile with black first endpoint belongs to a periodic
reference exactly when its quotient tile belongs to that reference. -/
theorem periodicReference_surface_of_projected {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (e : HexVertex × HexVertex)
    (he : honeycomb.Adj e.1 e.2) (hb : e.1.2 = true)
    (hproj : projectPeriodicTile n Θ₁ Θ₂ e ∈
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin) :
    e ∈ surfacePlaquetteImage φ.spin := by
  obtain ⟨f, hf, hfe⟩ := hproj
  have hfBW := surfacePlaquetteImage_black_white φ.spin hf
  have hq : quotientHex (diagonalLattice n Θ₁ Θ₂) e.1 =
      quotientHex (diagonalLattice n Θ₁ Θ₂) f.1 := by
    have hh := congrArg Prod.fst hfe
    simpa only [projectPeriodicTile, hb, hfBW.1, Bool.true_eq, ite_true] using hh.symm
  have ho : edgeOrientation f.1 f.2 = edgeOrientation e.1 e.2 := congrArg Prod.snd hfe
  have hM : φ.matching.val e.1 = edgeOrientation e.1 e.2 :=
    (φ.matching.property.1 e.1 f.1 hq).trans ((φ.matching_agreement f hf).trans ho)
  have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  obtain ⟨g, ⟨hg, hge⟩, _⟩ := hφ.2 e.1
  have hgBW := surfacePlaquetteImage_black_white φ.spin hg
  rcases hge with hge | hge
  · have hgm := (periodicMatching_mate_of_edge φ.matching (hφ.1 g hg)
      (φ.matching_agreement g hg)).1
    have hem := (periodicMatching_mate_of_edge φ.matching he hM).1
    have hg1 : g.1 = e.1 := hge.symm
    have hg2 : g.2 = e.2 := by rw [hg1] at hgm; exact hgm.symm.trans hem
    have hgem : g = e := Prod.ext hg1 hg2
    exact hgem ▸ hg
  · have hc := congrArg Prod.snd hge
    rw [hb, hgBW.2] at hc
    exact Bool.noConfusion hc

/-- A countable, possibly infinite, common planar pattern determines any
open-core closure contained in it. Applied to the full lift of a torus
pattern, no embedded-ball assumption is needed. -/
theorem tilingClosure_eq_of_subset_commonSet
    (φ ψ P : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hψ : IsPerfectHoneycombMatching ψ)
    (hPφ : P ⊆ φ) (hPψ : P ⊆ ψ)
    (A : Set DiagonalPoint) (hA : IsOpen A) (hcl : tilingClosure φ A ⊆ P) :
    tilingClosure ψ A = tilingClosure φ A := by
  have hcore : A ⊆ coveredRegion P := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp (openCore_subset_coveredRegion φ hφ hA hx)
    exact Set.mem_iUnion₂.mpr ⟨e, hcl he, hxe⟩
  have hclψ : tilingClosure ψ A ⊆ P := by
    intro e he
    by_contra hn
    have hnull (f : P) : volume (lozengeRegion e ∩ lozengeRegion f.val) = 0 := by
      apply perfectMatching_volume_inter_eq_zero ψ hψ he.1 (hPψ f.property)
      intro hef
      exact hn (hef ▸ f.property)
    have hs : lozengeRegion e ∩ A ⊆ ⋃ f : P, lozengeRegion e ∩ lozengeRegion f.val := by
      intro x hx
      obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp (hcore hx.2)
      exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hx.1, hxf⟩
    have hz := measure_mono_null hs (measure_iUnion_null hnull)
    have ha : diagonalArea (lozengeRegion e ∩ A) = 0 := by simp [diagonalArea, hz]
    exact (ne_of_gt he.2) ha
  ext e
  exact ⟨fun he => ⟨hPφ (hclψ he), he.2⟩, fun he => ⟨hPψ (hcl he), he.2⟩⟩

/-- The two reference closures of an open core agree as soon as one closes
inside their common torus pattern; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem periodicTilingClosure_eq_of_subset_commonPattern {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (A : Set DiagonalPoint) (hA : IsOpen A)
    (hcl : projectPeriodicTile n Θ₁ Θ₂ '' tilingClosure (surfacePlaquetteImage φ.spin) A ⊆
      (P : Set _)) :
    tilingClosure (surfacePlaquetteImage ψ.spin) A =
      tilingClosure (surfacePlaquetteImage φ.spin) A := by
  let Q : Set (HexVertex × HexVertex) := {e | honeycomb.Adj e.1 e.2 ∧ e.1.2 = true ∧
    projectPeriodicTile n Θ₁ Θ₂ e ∈ P}
  have hQφ : Q ⊆ surfacePlaquetteImage φ.spin := by
    rintro e ⟨he, hb, hp⟩
    exact periodicReference_surface_of_projected φ e he hb (hPφ hp)
  have hQψ : Q ⊆ surfacePlaquetteImage ψ.spin := by
    rintro e ⟨he, hb, hp⟩
    exact periodicReference_surface_of_projected ψ e he hb (hPψ hp)
  apply tilingClosure_eq_of_subset_commonSet _ _ Q
    (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    (monotoneSurface_isPerfectMatching ψ.spin ψ.monotone ψ.ends).2 hQφ hQψ A hA
  intro e he
  exact ⟨(monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2.1 e he.1,
    (surfacePlaquetteImage_black_white φ.spin he.1).1, hcl ⟨e, he, rfl⟩⟩

/-- The projected tube is independent of the reference if contained in a
common pattern, including tubes whose balls wrap around the torus. -/
theorem projectedTube_eq_of_subset_commonPattern {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (J : StraightRow) (R : ℝ)
    (hcl : projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R ⊆ (P : Set _)) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin) J R =
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R := by
  unfold projectedTube straightTube
  rw [periodicTilingClosure_eq_of_subset_commonPattern φ ψ P hPφ hPψ
    (rowBallUnion J R) (rowBallUnion_isOpen J R) hcl]

end
end TiltedIsing.Impl.RG

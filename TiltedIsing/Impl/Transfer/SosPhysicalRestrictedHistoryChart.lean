-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryKernelComparison
public import TiltedIsing.Impl.Sos.ConditionalLocalityCollectionBudget
public import TiltedIsing.Impl.Sos.ConditionalLocalityLaws
public import TiltedIsing.Impl.Sos.PlanarHistoryKernelPatternProjection

/-! # Exact restricted physical SOS gas in an embedded chart

The geometric restriction of the
full physical overlap gas and the lifted periodic restriction enumerate
the same complete decorated histories with the same weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Sos TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance sosRestrictedChartTileDecidableEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Project the full family of compatible patterns into the embedded periodic window. -/
def sosChartProjectCollections {n a b : ℕ+} (φ : PlanarFootprintReference)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ φ.tiling)
    (center : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 1) < (n : ℝ))
    (hb : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r) :
    ↥(sosPlanarWindowCollections Ω) ≃
      ↥(sosPeriodicWindowCollections n a b (Ω.image (projectPeriodicTile n a b))) := by
  let f := fun P : Finset (HexVertex × HexVertex) => P.image (projectPeriodicTile n a b)
  obtain ⟨hi, he⟩ := sosKernelWindowCollectionProjection (n := n) (Θ₁ := a) (Θ₂ := b)
    φ Ω hΩ center r hn hb
  refine Equiv.ofBijective (fun F => ⟨F.val.image f, ?_⟩) ⟨?_, ?_⟩
  · have hm : F.val.image f ∈ (sosPlanarWindowCollections Ω).image (fun F => F.image f) :=
      Finset.mem_image.mpr ⟨F.val,F.property,rfl⟩
    exact Eq.mp (congrArg (fun S => F.val.image f ∈ S) he) hm
  · intro F H h
    exact Subtype.ext (hi F.property H.property (congrArg Subtype.val h))
  · intro H
    have hH : H.val ∈ (sosPlanarWindowCollections Ω).image (fun F => F.image f) :=
      Eq.mp (congrArg (fun S => H.val ∈ S) he.symm) H.property
    obtain ⟨F, hF, hf⟩ := Finset.mem_image.mp hH
    exact ⟨⟨F,hF⟩, Subtype.ext hf⟩

/-- Project the patterns present in one collection, keeping the dependent indices. -/
def sosChartProjectPresentPatterns {n a b : ℕ+} (φ : PlanarFootprintReference)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ φ.tiling)
    (center : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 1) < (n : ℝ))
    (hb : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r)
    (F : ↥(sosPlanarWindowCollections Ω)) :
    ↥F.val ≃ ↥(sosChartProjectCollections (n := n) (a := a) (b := b) φ Ω hΩ center r hn hb F).val := by
  let f := fun P : Finset (HexVertex × HexVertex) => P.image (projectPeriodicTile n a b)
  refine Equiv.ofBijective (fun P => ⟨f P.val, Finset.mem_image.mpr ⟨P.val,P.property,rfl⟩⟩)
    ⟨?_, ?_⟩
  · intro P Q he
    have hp := (sosPlanarWindowCollection_member Ω F P).1
    have hq := (sosPlanarWindowCollection_member Ω F Q).1
    apply Subtype.ext
    have hp' := sosKernelPatternPreimage_project φ Ω hΩ center r hn hb P.val hp
      (Θ₁ := a) (Θ₂ := b)
    have hq' := sosKernelPatternPreimage_project φ Ω hΩ center r hn hb Q.val hq
      (Θ₁ := a) (Θ₂ := b)
    have he' : f P.val = f Q.val := congrArg Subtype.val he
    exact hp'.symm.trans ((congrArg (sosKernelPatternPreimage n a b Ω) he').trans hq')
  · intro Q
    have hQ : Q.val ∈ F.val.image f := Q.property
    obtain ⟨P,hP,he⟩ := Finset.mem_image.mp hQ
    exact ⟨⟨P,hP⟩, Subtype.ext he⟩

/-- Membership in the geometric periodic collection records containment, connectivity, and disjointness. -/
theorem sosPeriodicCollection_mem {n a b : ℕ+}
    (W : Finset (PeriodicTile n a b)) (F : Finset (Finset (PeriodicTile n a b))) :
    F ∈ sosPeriodicWindowCollections n a b W ↔
      (∀ P ∈ F, P ⊆ W) ∧
      (∀ P ∈ F, ((honeycombTorus n a b).induce (periodicPatternSupport n a b P : Set _)).Connected) ∧
      (F : Set _).Pairwise (fun P Q => Disjoint (periodicPatternSupport n a b P)
        (periodicPatternSupport n a b Q)) := by
  simp only [sosPeriodicWindowCollections, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]

set_option backward.isDefEq.respectTransparency false in
/-- Identify geometric periodic collections with the allowed decorated collections. -/
def sosChartNaturalCollections {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (φ : PeriodicTorusSurface n a b)
    (hφ : IsMonotoneSurface φ.val) (W : Finset (PeriodicTile n a b)) :
    (Σ F : ↥(sosPeriodicWindowCollections n a b W),
      ∀ P : ↥F.val, SosPeriodicContributingHistory B φ hφ P.val) ≃
    {d : SosPeriodicDecoratedCollection B φ hφ // ∀ P ∈ d.1.val, P ⊆ W} where
  toFun d := by
    let F := d.1
    have hF := (sosPeriodicCollection_mem W F.val).mp F.property
    let G : EnlargedGas.PatternCollection (PeriodicTile n a b) := ⟨F.val, by
      intro P hP Q hQ hne
      have h := hF.2.2 hP hQ hne
      apply Finset.disjoint_left.mpr
      intro e heP heQ
      have hsub (S : Finset (PeriodicTile n a b)) (he : e ∈ S) :
          e.1 ∈ periodicPatternSupport n a b S := by
        exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_self _ _⟩
      exact Finset.disjoint_left.mp h (hsub P heP) (hsub Q heQ)⟩
    exact ⟨⟨G,d.2⟩, hF.1⟩
  invFun d := by
    let F := d.val.1
    let h (P : ↥F.val) := d.val.2 P
    have hsub (P : ↥F.val) : P.val ⊆
        canonicalMatchingTiles (physicalFootprintReference φ hφ).matching.descend :=
      fun q hq => referenceTiles_subset_canonicalMatching _
        (sosOverlapComponent_in_reference B φ hφ ⟨P.val, h P⟩ hq)
    let G : ↥(sosPeriodicWindowCollections n a b W) := ⟨F.val, by
      apply (sosPeriodicCollection_mem W F.val).mpr
      refine ⟨d.property,
        fun P hP => sosEnlargedSummand_pattern_connected B (h ⟨P,hP⟩).val P
          (h ⟨P,hP⟩).property, ?_⟩
      intro P hP Q hQ hne
      exact (canonicalMatchingTiles_supportDisjoint_iff _ _ _ (hsub ⟨P,hP⟩) (hsub ⟨Q,hQ⟩)).mpr
        (F.property hP hQ hne)⟩
    exact ⟨G,d.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The lifted chart carrier indexes the actual radius-restricted overlap
gas. Its image is the entire allowed family, including the empty family. -/
def sosPhysicalRestrictedHistoryChartEquiv {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (φ : PeriodicTorusSurface n a b)
    (hφ : IsMonotoneSurface φ.val) (Ω : Finset (HexVertex × HexVertex))
    (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.val)
    (center : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 1) < (n : ℝ))
    (hb : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r) :
    SosPeriodicLiftedWindowHistory B φ hφ Ω ≃
      Overlap.TypeGas.GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ)
        (sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b))) := by
  let W := Ω.image (projectPeriodicTile n a b)
  let ψ := planarHistory_reference φ hφ
  let e := sosChartProjectCollections ψ Ω hΩ center r hn hb (n := n) (a := a) (b := b)
  let f := fun F => sosChartProjectPresentPatterns ψ Ω hΩ center r hn hb F (n := n) (a := a) (b := b)
  let α := SosOverlapComponentAt B φ hφ
  let t := decoratedOverlapFamilyEquiv α (sosOverlapComponent_pattern_nonempty B φ hφ)
  refine (Equiv.sigmaCongr e (fun F => Equiv.piCongrLeft
    (fun P : ↥(e F).val => α P.val) (f F))).trans
    ((sosChartNaturalCollections B φ hφ W).trans (t.subtypeEquiv ?_))
  intro d
  let F : Finset (SosOverlapComponent B φ hφ) := (decoratedOverlapFamily α d).val
  change (∀ P ∈ d.1.val, P ⊆ W) ↔ (∀ k ∈ F, k.1 ⊆ W)
  have hF : F.image Sigma.fst = d.1.val := decoratedOverlapFamily_patterns α d
  rw [← hF]
  constructor
  · intro h k hk
    exact h k.1 (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
  · intro h P hP
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hP
    exact h k hk

end
end TiltedIsing.Impl.Transfer
end

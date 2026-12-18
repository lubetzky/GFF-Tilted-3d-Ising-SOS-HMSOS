-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarFrozenCoefficient
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorReferenceGeometry

/-! # Thin envelope on embedded sheets of frozen interface sectors -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem referenceConfig_pattern_coordinates {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (g : AuxiliaryReferenceMark U s →₀ ℕ) :
    let Ref := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
    let F := g.support.biUnion (auxiliaryReferenceMarkFootprint U s)
    ∃ hF : F ⊆ Ref, (auxiliaryReferencePatternTileEquiv U s ⟨F, hF⟩).val =
      auxiliaryReferenceGasTiles U s g := by
  intro Ref F
  have hF : F ⊆ Ref := by
    intro q hq
    obtain ⟨m, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact p.property
  refine ⟨hF, ?_⟩
  rw [auxiliaryReferencePatternTileEquiv_val]
  unfold auxiliaryReferenceGasTiles
  ext e
  simp only [F, Finset.mem_map, Finset.mem_subtype, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, ⟨m, hm, hp⟩, rfl⟩
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hp
    exact ⟨m, hm, Finset.mem_map.mpr ⟨q, hq, congrArg (auxiliaryContactReferenceTile U s) (Subtype.ext he)⟩⟩
  · rintro ⟨m, hm, he⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp he
    exact ⟨p, ⟨m, hm, Finset.mem_image_of_mem _ hp⟩, rfl⟩

private theorem referenceConfig_thinRate_on_tiles {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (β : ℝ)
    (thin : ∀ F : Finset (U.family.Plaquette (some s)),
      (∑' g : {g : AuxiliaryReferenceMark U s →₀ ℕ //
        IsGroup (AuxiliaryReferenceMarkOverlap U s) g ∧
          g.support.biUnion (auxiliaryReferenceMarkFootprint U s) = F},
        ENNReal.ofReal |auxiliaryReferenceConfigWeight U s β g.val|) ≤
          ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (F.card : ℝ))))
    (W : Finset (PeriodicTile (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂))
    (hW : W ⊆ canonicalMatchingTiles (U.sectorEquiv s).matching) :
    (∑' g : {g : {g : AuxiliaryReferenceMark U s →₀ ℕ //
        IsGroup (AuxiliaryReferenceMarkOverlap U s) g} //
        auxiliaryReferenceGasTiles U s g.val = W},
        ENNReal.ofReal |auxiliaryReferenceConfigWeight U s β g.val.val|) ≤
      ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (W.card : ℝ))) := by
  let E := auxiliaryReferencePatternTileEquiv U s
  let F := E.symm ⟨W, hW⟩
  have he : (E F).val = W := congrArg Subtype.val (E.apply_symm_apply ⟨W, hW⟩)
  have hcard : F.val.card = W.card := by
    calc
      _ = (E F).val.card := by
        rw [auxiliaryReferencePatternTileEquiv_val, Finset.card_map, Finset.card_subtype,
          Finset.filter_true_of_mem (fun p hp => F.property hp)]
      _ = _ := congrArg Finset.card he
  let G := {g : {g : AuxiliaryReferenceMark U s →₀ ℕ //
      IsGroup (AuxiliaryReferenceMarkOverlap U s) g} //
      auxiliaryReferenceGasTiles U s g.val = W}
  let B := {g : AuxiliaryReferenceMark U s →₀ ℕ //
      IsGroup (AuxiliaryReferenceMarkOverlap U s) g ∧
        g.support.biUnion (auxiliaryReferenceMarkFootprint U s) = F.val}
  let read (g : G) : B := ⟨g.val.val, g.val.property, by
    obtain ⟨h, hcoords⟩ := referenceConfig_pattern_coordinates U s g.val.val
    have hf := E.injective (Subtype.ext (hcoords.trans (g.property.trans he.symm)))
    exact congrArg Subtype.val hf⟩
  have hinjRead : Function.Injective read := by
    intro g g' h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val) h))
  have hb := thin F.val
  rw [hcard] at hb
  exact (ENNReal.tsum_comp_le_tsum_of_injective hinjRead
    (fun g : B => ENNReal.ofReal |auxiliaryReferenceConfigWeight U s β g.val|)).trans hb

/-- The exact reference-only group sum has the thin rate in periodic tile
coordinates. The reference footprint is encoded without changing size. -/
theorem auxiliaryReference_tileAbsolute_thinRate {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
        (W : Finset (PeriodicTile (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂)),
        W ⊆ canonicalMatchingTiles (U.sectorEquiv s).matching →
      (∑' g : {g : {g : AuxiliaryReferenceMark U s →₀ ℕ //
          IsGroup (AuxiliaryReferenceMarkOverlap U s) g} //
          auxiliaryReferenceGasTiles U s g.val = W},
          ENNReal.ofReal |auxiliaryReferenceConfigWeight U s β g.val.val|) ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (W.card : ℝ))) := by
  filter_upwards [auxiliaryReferenceGroups_thinEnvelope U] with β hβ
  intro s W hW
  exact referenceConfig_thinRate_on_tiles U s β (hβ s) W hW

-- Statement (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- Every exact planar summand in an embedded frozen sheet is a reference
-- mark group. Its absolute weight counts all occurrences and satisfies
-- the source thin rate with the number of tiles in the planar pattern.
theorem auxiliaryLiftFirst_planarAbsoluteSum_thinRate_frozenTile {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : HoneycombTorusMatching (diagonalLattice n a b))
      (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
      (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
      (hP : ((quotientHoneycomb _).induce P.support).Connected)
      (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
      (ht : P.componentStabilizer root = ⊥)
      (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
      (hedge : ∀ e ∈ T, honeycomb.Adj e.1 e.2),
      let π := projectPeriodicTile n a b
      let S := interfaceMatchingSectorOf n a b hn M
      ∀ (hmatch : T.image π ⊆ canonicalMatchingTiles M)
      (hinj : Set.InjOn π (T : Set _))
      (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
      (hQ : P.support = periodicPatternSupport n a b (T.image π))
      (hz : lozengeCount n a b M 2 = 0) (L : ℕ) (R : ℝ),
      auxiliaryLiftFirstPlanarAbsoluteSum U φ T β β L R ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (T.card : ℝ))) := by
  filter_upwards [auxiliaryReferenceGroups_thinEnvelope U] with β hβ
  intro n a b hn M P root φ T hP hM ht hT hedge π S hmatch hinj hφ hQ hz L R
  rw [auxiliaryLiftFirst_planarAbsoluteSum_eq_frozenTile U hn M P root φ T
    hP hM ht hT hedge hmatch hinj hφ hQ hz β β L R]
  let s := U.sectorEquiv.symm S
  let W := (referenceWindowCoordinates U hn M).symm (T.image π)
  have hcast (A B : InterfaceMatchingSector) (e : A = B)
      (D : Finset (PeriodicTile B.n B.Θ₁ B.Θ₂)) :
      let E := Equiv.cast (congrArg (fun V : InterfaceMatchingSector =>
        Finset (PeriodicTile V.n V.Θ₁ V.Θ₂)) e)
      ((E.symm D).card = D.card) ∧
        (D ⊆ canonicalMatchingTiles B.matching →
          E.symm D ⊆ canonicalMatchingTiles A.matching) := by
    subst B
    exact ⟨rfl, id⟩
  have hw := hcast (U.sectorEquiv s) S (U.sectorEquiv.apply_symm_apply S) (T.image π)
  have hW : W ⊆ canonicalMatchingTiles (U.sectorEquiv s).matching := hw.2 hmatch
  have hcard : W.card = T.card := hw.1.trans (Finset.card_image_of_injOn hinj)
  have hb := referenceConfig_thinRate_on_tiles U s β (hβ s) W hW
  rwa [hcard] at hb

end
end TiltedIsing.Impl.RG

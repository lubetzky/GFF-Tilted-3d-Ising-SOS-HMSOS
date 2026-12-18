-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTorusWindowGas
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowInclusion
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCost

/-! # Object equivalence of the two anchored lift-first window gases -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourTransferRegion TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b))
variable (hP : ((quotientHoneycomb _).induce P.support).Connected)
variable (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
variable (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
variable (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
variable (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
local notation "G" => auxiliaryLiftFirstTorusWindowGas U hn M P root
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U φ T

/-- Read a set of reference contact faces on the common diagonal torus. -/
def auxiliaryLiftFirstTorusWindowFaceTiles (A : Finset (U.family.Plaquette (some s₀))) :
    Finset (PeriodicTile n a b) :=
  let S := U.sectorEquiv s₀
  let A' := (A.subtype (· ∈ interfacePerturbedContactFaces U s₀ (auxiliaryReference S))).map
    (auxiliaryContactReferenceTile U s₀)
  let F (D : InterfaceMatchingSector) := Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)
  show F S₀ from cast (congrArg F (U.sectorEquiv.apply_symm_apply S₀)) A'

private theorem castTileFinset_coe {S R : InterfaceMatchingSector} (h : S = R)
    (A : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) :
    let F (D : InterfaceMatchingSector) := Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)
    let K (D : InterfaceMatchingSector) := Set (PeriodicTile D.n D.Θ₁ D.Θ₂)
    (↑(cast (congrArg F h) A) : K R) = cast (congrArg K h) (A : K S) := by
  subst R
  rfl

private theorem castBlockTiles {S R : InterfaceMatchingSector} (h : S = R)
    (B : AuxiliaryLiftFirstNormalizedBlock R) :
    let K (D : InterfaceMatchingSector) := Set (PeriodicTile D.n D.Θ₁ D.Θ₂)
    let B' := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h.symm) B
    cast (congrArg K h) (auxiliaryLiftFirstBlockExpandedTiles B'.val) =
      auxiliaryLiftFirstBlockExpandedTiles B.val := by
  subst R
  rfl

private theorem torusWindowBlockTiles (B : AuxiliaryLiftFirstTorusWindowBlock hn M P) (t : ℝ) :
    (↑(auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).cf B)) : Set (PeriodicTile n a b)) =
      auxiliaryLiftFirstBlockExpandedTiles B.val.val := by
  let h := U.sectorEquiv.apply_symm_apply S₀
  let F (D : InterfaceMatchingSector) := Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)
  let K (D : InterfaceMatchingSector) := Set (PeriodicTile D.n D.Θ₁ D.Θ₂)
  let C := (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h.symm)) B.val
  let A : F (U.sectorEquiv s₀) := (((G t).cf B).subtype
    (· ∈ interfacePerturbedContactFaces U s₀ (auxiliaryReference (U.sectorEquiv s₀)))).map
      (auxiliaryContactReferenceTile U s₀)
  change (↑(cast (congrArg F h) A) : K S₀) = _
  have hc : (↑A : K (U.sectorEquiv s₀)) = auxiliaryLiftFirstBlockExpandedTiles C.val :=
    (auxiliaryLiftFirstNormalizedBlockFootprint_tiles U s₀ C).symm
  exact (castTileFinset_coe h A).trans
    ((congrArg (cast (congrArg K h)) hc).trans (castBlockTiles h B.val))

private theorem torusWindowMarkTiles (m : AuxiliaryLiftFirstTorusWindowMark U hn M P root) (t : ℝ) :
    auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).lf m) =
      auxiliaryLabelClosureTiles U hn M (m.elim (fun x => x.1.val) Subtype.val) := by
  have encode (A : Finset ↥(interfacePerturbedContactFaces U s₀ (auxiliaryReference (U.sectorEquiv s₀)))) :
      (A.image Subtype.val).subtype
        (· ∈ interfacePerturbedContactFaces U s₀ (auxiliaryReference (U.sectorEquiv s₀))) = A := by
    ext p
    simp only [Finset.mem_subtype, Finset.mem_image]
    exact ⟨fun ⟨q, hq, h⟩ => (Subtype.ext h : q = p) ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩
  rcases m with r | x
  · change cast _ (((_ : Finset _).image Subtype.val).subtype _ |>.map _) = _
    rw [encode]
    rfl
  · change cast _ (((_ : Finset _).image Subtype.val).subtype _ |>.map _) = _
    rw [encode]
    rfl

/-- The cost of an actual planar object is its history excess or its label mass. -/
def auxiliaryLiftFirstPlanarObjectCost : (H 0).Obj → ℝ
  | .inl B => B.val.val.excess
  | .inr ⟨.inl m, _⟩ => U.family.mass none m.1.val
  | .inr ⟨.inr x, _⟩ => U.family.mass none x.val

/-- The total planar cost counts the actual multiplicity of each occurrence. -/
def auxiliaryLiftFirstPlanarGasCost (g : (H 0).Config) : ℝ :=
  ∑ o ∈ g.support, (g o : ℝ) * auxiliaryLiftFirstPlanarObjectCost U φ T o

private theorem blockExcess_cast {S D : InterfaceMatchingSector} (h : S = D)
    (B : AuxiliaryLiftFirstNormalizedBlock S) :
    (cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) B).val.history.excess = B.val.history.excess := by
  subst D
  rfl

include hP hM ht hT

/-- The embedded lift identifies all window objects while carrying their
block tags, contact requirements, projected footprints and occurrence
weights. The block equivalence also records the actual three-stage copy. All geometric
and marked occurrences keep their intrinsic cost. -/
theorem auxiliaryLiftFirst_planarWindowGas_objects_withCost
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) :
    ∃ e : (G 0).Comp ≃ (H 0).Comp,
      (∀ B, AuxiliaryLiftFirstPlanarHistorySupport B.val.val (P.liftComponent root) (e B).val.val) ∧
      ∃ ℓ : (G 0).Lab ≃ (H 0).Lab,
        ∃ d : ∀ m, (G 0).Mk m ≃ (H 0).Mk (ℓ m),
          (∀ m k, (H 0).req (ℓ m) (d m k) = ((G 0).req m k).map e.toEmbedding) ∧
          ∀ t, let E : (G t).Obj ≃ (H t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
            (∀ o, ((H t).foot (E o)).image (projectPeriodicTile n a b) =
              auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).foot o)) ∧
            (∀ o l, (H t).objWeight (E o) l = (G t).objWeight o l) ∧
            ∀ o, auxiliaryLiftFirstPlanarObjectCost U φ T (E o) =
              auxiliaryLiftFirstGasObjectCost U s₀
                (auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t o) := by
  obtain ⟨e, he, hmarks⟩ := auxiliaryLiftFirst_planarInteractionDecorationEquiv U hn M P hP hM root ht
    φ T hT hTiles hmatch hinj hφ active
  have hedge : ∀ x ∈ T, honeycomb.Adj x.1 x.2 :=
    fun x hx => φ.isPerfectMatching.1 x (hTiles hx)
  obtain ⟨r, hr⟩ := auxiliaryLiftFirst_planarReferenceMarkEquiv_withMass U hn M P hP hM root ht
    φ T hT hedge hmatch hφ
  let lift := U.planarLabelLift n a b hn M P hP hM root
    (matchingHeight (S₀).planeMatching root.val.1) ht
  let i : AuxiliaryLiftFirstTorusWindowLabel U hn M P root ≃ AuxiliaryLiftFirstPlanarWindowLabel U T :=
    lift.trans (Equiv.subtypeEquivRight (fun _ => by rw [hT]; rfl))
  let ℓ : (G 0).Lab ≃ (H 0).Lab := r.sumCongr i
  let d (m : (G 0).Lab) : (G 0).Mk m ≃ (H 0).Mk (ℓ m) :=
    match m with
    | .inl _ => Equiv.refl _
    | .inr x => (hmarks x).choose
  refine ⟨e, fun B => (he B).2.2, ℓ, d, ?_, ?_⟩
  · rintro (r | x) k
    · exact (Finset.map_empty _).symm
    · exact ((hmarks x).choose_spec k).1
  intro t E
  constructor
  · rintro (B | ⟨m, k⟩)
    · change ((auxiliaryLiftFirstPlanarBlockFootprint φ T (e B)).image
        (projectPeriodicTile n a b)) = auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).cf B)
      apply Finset.coe_injective
      rw [torusWindowBlockTiles U hn M P root]
      exact (he B).1
    · change (auxiliaryLiftFirstPlanarMarkFootprint U φ T (ℓ m)).image (projectPeriodicTile n a b) =
        auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).lf m)
      rw [torusWindowMarkTiles U hn M P root]
      rcases m with r' | x
      · exact (hr r').1
      · exact auxiliaryLiftFirst_planarMarkFootprint_projects U hn M P hP hM root ht
          φ T hT hedge hmatch _ x _ rfl
  · constructor
    · rintro (B | ⟨r' | x, k⟩) l
      · change Real.exp (-t * ((e B).val.val.excess : ℝ)) ^ l =
          Real.exp (-t * B.val.val.history.excess) ^ l
        rw [(he B).2.1]
      · cases k
        exact (hr r').2.2 t l
      · exact (((hmarks x).choose_spec k).2 t l).symm
    · rintro (B | ⟨r' | x, k⟩)
      · change ((e B).val.val.excess : ℝ) =
          (auxiliaryLiftFirstWindowBlockEmbedding U hn M P B).val.history.excess
        exact (he B).2.1.trans (blockExcess_cast
          (U.sectorEquiv.apply_symm_apply S₀).symm B.val).symm
      · change (U.family.mass none (r r').1.val : ℝ) = U.family.mass (some s₀) r'.1.val
        exact_mod_cast (hr r').2.1
      · change (U.family.mass none (i x).val : ℝ) = U.family.mass (some s₀) x.val
        exact_mod_cast (U.planarLabelLift_mass n a b hn M P hP hM root
          (matchingHeight (S₀).planeMatching root.val.1) ht x).symm

include hP hM ht hT

/-- The embedded lift identifies all window objects while carrying their
block tags, contact requirements, projected footprints and occurrence
weights. The block equivalence also records the actual three-stage copy. -/
theorem auxiliaryLiftFirst_planarWindowGas_objects
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) :
    ∃ e : (G 0).Comp ≃ (H 0).Comp,
      (∀ B, AuxiliaryLiftFirstPlanarHistorySupport B.val.val (P.liftComponent root) (e B).val.val) ∧
      ∃ ℓ : (G 0).Lab ≃ (H 0).Lab,
        ∃ d : ∀ m, (G 0).Mk m ≃ (H 0).Mk (ℓ m),
          (∀ m k, (H 0).req (ℓ m) (d m k) = ((G 0).req m k).map e.toEmbedding) ∧
          ∀ t, let E : (G t).Obj ≃ (H t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
            (∀ o, ((H t).foot (E o)).image (projectPeriodicTile n a b) =
              auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).foot o)) ∧
            ∀ o l, (H t).objWeight (E o) l = (G t).objWeight o l := by
  obtain ⟨e, he, ℓ, d, hd, hf⟩ := auxiliaryLiftFirst_planarWindowGas_objects_withCost U hn M P hP hM root ht
    φ T hT hTiles hmatch hinj hφ active
  exact ⟨e, he, ℓ, d, hd, fun t => ⟨(hf t).1, (hf t).2.1⟩⟩

end
end TiltedIsing.Impl.RG

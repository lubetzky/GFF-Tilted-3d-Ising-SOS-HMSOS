-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarMarkFootprints
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLabelReadout

/-! # Interaction-mark eligibility and weights on an embedded pattern -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourTransferRegion TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem mobiusCoefficient_map {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (J : Finset A) (f : Finset B → ℤ) :
    interfacePerturbedMobiusCoefficient f (J.map e) =
      interfacePerturbedMobiusCoefficient (fun K => f (K.map e)) J := by
  have hp : (J.map e).powerset = J.powerset.map (Finset.mapEmbedding e).toEmbedding := by
    rw [Finset.map_eq_image e, Finset.powerset_image, Finset.map_eq_image]
    congr 1
    funext K
    exact (Finset.map_eq_image e K).symm
  unfold interfacePerturbedMobiusCoefficient
  rw [hp, Finset.sum_map, Finset.card_map]
  apply Finset.sum_congr rfl
  intro K _
  change (-1 : ℤ) ^ (J.card - (K.map e).card) * f (K.map e) = _
  rw [Finset.card_map]

private theorem disjoint_image_iff_of_subsets {A B : Type*} [DecidableEq B] (f : A → B)
    (T U V : Finset A) (hf : Set.InjOn f (T : Set A)) (hU : U ⊆ T) (hV : V ⊆ T) :
    Disjoint (U.image f) (V.image f) ↔ Disjoint U V := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h a hUa hVa
    exact h (Finset.mem_image_of_mem f hUa) (Finset.mem_image_of_mem f hVa)
  · intro h b hbU hbV
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hbU
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hbV
    exact h hu ((hf (hV hv) (hU hu) he) ▸ hv)

private theorem contact_disjoint_iff_tiles {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (B : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s))
    (x : U.family.Label (some s)) :
    Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s B)
        (auxiliaryNormalizedMarkFootprint U s (.inr x)) ↔
      Disjoint (auxiliaryLiftFirstBlockExpandedTiles B.val) (normalizedLabelTiles U s x : Set _) := by
  let S := U.sectorEquiv s
  let Ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let A := (auxiliaryLiftFirstNormalizedBlockFootprint U s B).subtype (· ∈ Ref)
  let D := interfaceContactClosurePattern U (some s) Ref x
  let e := auxiliaryContactReferenceTile U s
  rw [auxiliaryLiftFirstNormalizedBlockFootprint_tiles U s B]
  change Disjoint _ _ ↔ Disjoint (↑(A.map e) : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) ↑(D.map e)
  rw [Finset.disjoint_coe, Finset.disjoint_map]
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun p hB hx =>
      Finset.disjoint_left.mp h (Finset.mem_subtype.mp hB) (Finset.mem_image_of_mem _ hx)
  · intro h
    refine Finset.disjoint_left.mpr fun p hB hx => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.disjoint_left.mp h (Finset.mem_subtype.mpr hB) hq

private theorem tile_disjoint_rebase {S R : InterfaceMatchingSector} (h : S = R)
    (B : AuxiliaryLiftFirstNormalizedBlock R) (A : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) :
    let back := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h.symm)
    let F (D : InterfaceMatchingSector) := Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)
    let Q : F R := cast (congrArg F h) A
    Disjoint (auxiliaryLiftFirstBlockExpandedTiles (back B).val) (A : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) ↔
      Disjoint (auxiliaryLiftFirstBlockExpandedTiles B.val) (Q : Set (PeriodicTile R.n R.Θ₁ R.Θ₂)) := by
  subst S
  rfl

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b))
variable (hP : ((quotientHoneycomb _).induce P.support).Connected)
variable (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
variable (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)

private theorem contact_disjoint_rebase
    (B : AuxiliaryLiftFirstNormalizedBlock S₀) (x : U.family.Label (some s₀)) :
    let e := Equiv.cast
      (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply S₀).symm)
    Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s₀ (e B))
        (auxiliaryNormalizedMarkFootprint U s₀ (.inr x)) ↔
      Disjoint (auxiliaryLiftFirstBlockExpandedTiles B.val) (auxiliaryLabelClosureTiles U hn M x : Set (PeriodicTile n a b)) := by
  intro e
  have h := tile_disjoint_rebase (U.sectorEquiv.apply_symm_apply S₀) B (normalizedLabelTiles U s₀ x)
  exact (contact_disjoint_iff_tiles U s₀ (e B) x).trans h

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §3.3.8 [`sec:interface-perturbed-absolute-history`]).
-- An actual eligible label and a finite required family of actual normalized
-- blocks are ported by the same embedded-lift equivalence. The exact contact
-- gate and every interaction occurrence weight, including its factorial,
-- agree in the two gases.
theorem auxiliaryLiftFirst_planarInteractionMark_readout
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) :
    let Blocks := {X : AuxiliaryLiftFirstNormalizedBlock S₀ //
      auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport}
    let f := (Function.Embedding.subtype (fun X : AuxiliaryLiftFirstNormalizedBlock S₀ =>
      auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport)).trans
      (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply S₀).symm)).toEmbedding
    ∃ e : Blocks ≃ AuxiliaryLiftFirstPlanarWindowBlock φ T,
      (∀ X : Blocks,
        (↑((auxiliaryLiftFirstPlanarBlockFootprint φ T (e X)).image (projectPeriodicTile n a b)) :
          Set (PeriodicTile n a b)) = auxiliaryLiftFirstBlockExpandedTiles X.val.val ∧
        ((e X).val.val.excess : ℝ) = X.val.val.history.excess ∧
        AuxiliaryLiftFirstPlanarHistorySupport X.val.val (P.liftComponent root) (e X).val.val) ∧
      ∀ x : InterfaceLabelsOverPattern U.family s₀ (U.projectedCarrier (some s₀)) P root,
        let y := U.planarLabelLift n a b hn M P hP hM root (matchingHeight (S₀).planeMatching root.val.1) ht x
        let z : AuxiliaryLiftFirstPlanarWindowLabel U T := ⟨y.val, hT.symm ▸ y.property⟩
        ∀ J : Finset Blocks,
          let A := AuxiliaryLiftFirstNormalizedMarkDecoration U s₀ (.inr x.val)
          let D := AuxiliaryLiftFirstPlanarMarkDecoration U φ T (.inr z)
          ∃ E : {K : A // K.val = J.map f} ≃ {K : D // K.val = J.map e.toEmbedding},
            ∀ (K : {K : A // K.val = J.map f}) (t : ℝ) (l : ℕ),
              (auxiliaryLiftFirstNormalizedGasData U s₀ t).objWeight (.inr ⟨.inr x.val, K.val⟩) l =
                (auxiliaryLiftFirstPlanarWindowGas U φ T t).objWeight (.inr ⟨.inr z, (E K).val⟩) l := by
  intro Blocks f
  obtain ⟨e, hfoot, hweight⟩ := auxiliaryLiftFirst_planarBlockFootprints_project U hn M P hP hM root ht
    φ T hT hTiles hφ active
  refine ⟨e, hfoot, ?_⟩
  intro x y z J A D
  let m := auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inr z)
  let π := projectPeriodicTile n a b
  have hm : m.image π = auxiliaryLabelClosureTiles U hn M x.val :=
    auxiliaryLiftFirst_planarMarkFootprint_projects U hn M P hP hM root ht φ T hT
      (fun p hp => φ.isPerfectMatching.1 p (hTiles hp)) hmatch _ x _ rfl
  have gates (B : Blocks) :
      Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s₀ (f B))
        (auxiliaryNormalizedMarkFootprint U s₀ (.inr x.val)) ↔
        Disjoint (auxiliaryLiftFirstPlanarBlockFootprint φ T (e B)) m := by
    have h := contact_disjoint_rebase U hn M B.val x.val
    dsimp only at h
    refine h.trans ?_
    rw [← (hfoot B).1, ← hm]
    have hBsub : auxiliaryLiftFirstPlanarBlockFootprint φ T (e B) ⊆ T := by
      unfold auxiliaryLiftFirstPlanarBlockFootprint
      exact Finset.filter_subset _ _
    have hmsub : m ⊆ T := by
      dsimp only [m, auxiliaryLiftFirstPlanarMarkFootprint, Sum.elim_inr]
      exact Finset.filter_subset _ _
    let Bfoot := auxiliaryLiftFirstPlanarBlockFootprint φ T (e B)
    change Disjoint (↑(Bfoot.image π) : Set (PeriodicTile n a b)) ↑(m.image π) ↔ Disjoint Bfoot m
    exact Finset.disjoint_coe.trans (disjoint_image_iff_of_subsets π T Bfoot m hinj hBsub hmsub)
  have torus_to_plane (K : {K : A // K.val = J.map f}) :
      {K : D // K.val = J.map e.toEmbedding} := by
    refine ⟨⟨J.map e.toEmbedding, ?_, ?_⟩, rfl⟩
    · apply Finset.map_nonempty.mpr
      exact Finset.map_nonempty.mp (K.property ▸ K.val.property.1)
    · intro B hB
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hB
      exact fun hd => K.val.property.2 _ (K.property.symm ▸ Finset.mem_map_of_mem f hb)
        ((gates b).mpr hd)
  have plane_to_torus (K : {K : D // K.val = J.map e.toEmbedding}) :
      {K : A // K.val = J.map f} := by
    refine ⟨⟨J.map f, ?_, ?_⟩, rfl⟩
    · apply Finset.map_nonempty.mpr
      exact Finset.map_nonempty.mp (K.property ▸ K.val.property.1)
    · intro B hB
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hB
      exact fun hd => K.val.property.2 _ (K.property.symm ▸ Finset.mem_map_of_mem e.toEmbedding hb)
        ((gates b).mp hd)
  let E : {K : A // K.val = J.map f} ≃ {K : D // K.val = J.map e.toEmbedding} :=
    { toFun := torus_to_plane
      invFun := plane_to_torus
      left_inv := fun K => by
        apply Subtype.ext
        apply Subtype.ext
        exact (plane_to_torus (torus_to_plane K)).property.trans K.property.symm
      right_inv := fun K => by
        apply Subtype.ext
        apply Subtype.ext
        exact (torus_to_plane (plane_to_torus K)).property.trans K.property.symm }
  refine ⟨E, ?_⟩
  intro K t l
  let C := auxiliaryLiftFirstPlanarNormalizedContact U y.val φ.spin
    (fun B : AuxiliaryLiftFirstPlanarWindowBlock φ T => B.val.val.interface.val)
  change auxiliaryLiftFirstNormalizedInteractionWeight U s₀ t K.val.val x.val ^ l /
      (l.factorial : ℝ) =
    (contactActivity U.family t none y.val *
      (interfacePerturbedMobiusCoefficient C (E K).val.val : ℝ)) ^ l / (l.factorial : ℝ)
  rw [K.property, (E K).property, mobiusCoefficient_map]
  have hC : (fun K => C (K.map e.toEmbedding)) =
      auxiliaryLiftFirstPlanarNormalizedContact U y.val φ.spin
        (fun B : Blocks => (e B).val.val.interface.val) := by
    funext K
    unfold C auxiliaryLiftFirstPlanarNormalizedContact
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, exists_exists_and_eq_and] <;> rfl
  rw [hC, hweight x J t]

end
end TiltedIsing.Impl.RG

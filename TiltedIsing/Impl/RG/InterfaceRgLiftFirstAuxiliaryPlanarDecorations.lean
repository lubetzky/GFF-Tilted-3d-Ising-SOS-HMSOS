-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarInteractionMarks

/-! # Reindexing all eligible decorations on an embedded diagonal window -/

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

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)

/-- Interaction decorations on the torus for which every required block
belongs to the prescribed normalized window. -/
def AuxiliaryLiftFirstWindowDecoration {B C : Type} (f : B ↪ C) (D : Finset C → Prop) :=
  {J : Finset B // D (J.map f)}

private def windowDecorationFiberEquiv {B C : Type} (f : B ↪ C) (D : Finset C → Prop)
    (J : Finset B) :
    {K : AuxiliaryLiftFirstWindowDecoration f D // K.val = J} ≃
      {K : {K : Finset C // D K} // K.val = J.map f} where
  toFun K := ⟨⟨K.val.val.map f, K.val.property⟩, congrArg (Finset.map f) K.property⟩
  invFun K := ⟨⟨J, K.property ▸ K.val.property⟩, rfl⟩
  left_inv K := Subtype.ext (Subtype.ext K.property.symm)
  right_inv K := Subtype.ext (Subtype.ext K.property.symm)

private def finsetEquivOfEquiv {B C : Type} (e : B ≃ C) : Finset B ≃ Finset C where
  toFun := Finset.map e.toEmbedding
  invFun := Finset.map e.symm.toEmbedding
  left_inv J := by simp [Finset.map_map]
  right_inv J := by simp [Finset.map_map]

/-- On the embedded lift the same block map transports all eligible
interaction decorations. In particular it carries their whole required sets
and preserves the weights of every occurrence at every multiplicity. -/
theorem auxiliaryLiftFirst_planarInteractionDecorationEquiv
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c →
      φ.spin c = auxiliaryReference S₀ c)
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
        let D : Finset (AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s₀)) → Prop :=
          fun J => J.Nonempty ∧ ∀ B ∈ J,
            ¬ Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s₀ B)
              (auxiliaryNormalizedMarkFootprint U s₀ (.inr x.val))
        ∃ E : AuxiliaryLiftFirstWindowDecoration f D ≃ AuxiliaryLiftFirstPlanarMarkDecoration U φ T (.inr z),
          ∀ K,
            (E K).val = K.val.map e.toEmbedding ∧
            ∀ (t : ℝ) (l : ℕ),
              (auxiliaryLiftFirstNormalizedGasData U s₀ t).objWeight
                  (.inr ⟨.inr x.val, ⟨K.val.map f, K.property⟩⟩) l =
                (auxiliaryLiftFirstPlanarWindowGas U φ T t).objWeight (.inr ⟨.inr z, E K⟩) l := by
  intro Blocks f
  obtain ⟨e, he, hfibers⟩ := auxiliaryLiftFirst_planarInteractionMark_readout U hn M P hP hM root ht
    φ T hT hTiles hmatch hinj hφ active
  refine ⟨e, he, ?_⟩
  intro x y z D
  let A := AuxiliaryLiftFirstWindowDecoration f D
  let B := AuxiliaryLiftFirstPlanarMarkDecoration U φ T (.inr z)
  let q := finsetEquivOfEquiv e
  let fibers (J : Finset Blocks) :=
    (windowDecorationFiberEquiv f D J).trans ((hfibers x J).choose)
  let E : A ≃ B := Equiv.ofFiberEquiv
    (f := fun (K : A) => K.val) (g := fun (K : B) => q.symm K.val)
    (fun J => (fibers J).trans (Equiv.subtypeEquivRight fun K => by
      change K.val = q J ↔ q.symm K.val = J
      constructor
      · intro h; rw [h, q.symm_apply_apply]
      · intro h; rw [← h, q.apply_symm_apply]))
  refine ⟨E, ?_⟩
  intro K
  let K' := windowDecorationFiberEquiv f D K.val ⟨K, rfl⟩
  let F := (hfibers x K.val).choose
  have hE : E K = (F K').val := rfl
  rw [hE]
  exact ⟨(F K').property, (hfibers x K.val).choose_spec K'⟩

end
end TiltedIsing.Impl.RG

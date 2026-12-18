-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarObjectEquiv
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryConfigCopy
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCost

/-! # Configurations and raw overlap groups on an embedded lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set Relation TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourTransferRegion TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem reindex_valid {F K : Type} (G : GasData F) (H : GasData K)
    (e : G.Comp ≃ H.Comp) (ℓ : G.Lab ≃ H.Lab) (d : ∀ m, G.Mk m ≃ H.Mk (ℓ m))
    (req : ∀ m k, H.req (ℓ m) (d m k) = (G.req m k).map e.toEmbedding)
    (compat : ∀ A B, H.compat (e A) (e B) ↔ G.compat A B) (c : G.Config) :
    let E := e.sumCongr (Equiv.sigmaCongr ℓ d)
    H.Valid (Finsupp.equivMapDomain E c) ↔ G.Valid c := by
  intro E
  let c' := Finsupp.equivMapDomain E c
  have comp (B : G.Comp) : c' (.inl (e B)) = c (.inl B) := by
    change c' (E (.inl B)) = _
    simp [c']
  have mark (m : Sigma G.Mk) : c' (.inr (Equiv.sigmaCongr ℓ d m)) = c (.inr m) := by
    change c' (E (.inr m)) = _
    simp [c']
  constructor
  · intro h
    refine ⟨fun B => comp B ▸ h.1 (e B), ?_, ?_⟩
    · intro A B hA hB hne
      apply (compat A B).mp
      exact h.2.1 _ _ (comp A ▸ hA) (comp B ▸ hB) (fun eq => hne (e.injective eq))
    · intro m hm B hB
      rcases m with ⟨x, k⟩
      have h := h.2.2 (Equiv.sigmaCongr ℓ d ⟨x, k⟩) (mark ⟨x, k⟩ ▸ hm) (e B)
      apply (comp B) ▸ h _
      change e B ∈ H.req (ℓ x) (d x k)
      rw [req x k]
      exact Finset.mem_map_of_mem e.toEmbedding hB
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro B
      obtain ⟨A, rfl⟩ := e.surjective B
      rw [comp]
      exact h.1 A
    · intro A B hA hB hne
      obtain ⟨A, rfl⟩ := e.surjective A
      obtain ⟨B, rfl⟩ := e.surjective B
      exact (compat A B).mpr (h.2.1 _ _ (comp A ▸ hA) (comp B ▸ hB) (fun eq => hne (congrArg e eq)))
    · intro m hm B hB
      obtain ⟨⟨x, k⟩, rfl⟩ := (Equiv.sigmaCongr ℓ d).surjective m
      change B ∈ H.req (ℓ x) (d x k) at hB
      rw [req x k] at hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      exact comp A ▸ h.2.2 ⟨x, k⟩ (mark ⟨x, k⟩ ▸ hm) A hA

private theorem reindex_isGroup {F K : Type} (G : GasData F) (H : GasData K)
    (E : G.Obj ≃ H.Obj) (ov : ∀ a b, H.ov (E a) (E b) ↔ G.ov a b) (c : G.Config) :
    IsGroup H.ov (Finsupp.equivMapDomain E c) ↔ IsGroup G.ov c := by
  let c' := Finsupp.equivMapDomain E c
  have hmem (a : G.Obj) : E a ∈ c'.support ↔ a ∈ c.support := by
    simp [c']
  have hz : c' ≠ 0 ↔ c ≠ 0 := by
    change Finsupp.equivCongrLeft E c ≠ Finsupp.equivCongrLeft E 0 ↔ c ≠ 0
    exact not_congr (Equiv.apply_eq_iff_eq _)
  have hr (a b : G.Obj) : SuppRel H.ov c' (E a) (E b) ↔ SuppRel G.ov c a b := by
    simp only [SuppRel, hmem, ov]
  refine ⟨fun h => ⟨hz.mp h.1, ?_⟩, fun h => ⟨hz.mpr h.1, ?_⟩⟩
  · intro a ha b hb
    have path := h.2 (E a) ((hmem a).mpr ha) (E b) ((hmem b).mpr hb)
    have step (x y : H.Obj) (hxy : SuppRel H.ov c' x y) :
        SuppRel G.ov c (E.symm x) (E.symm y) := (hr _ _).mp (by simpa using hxy)
    simpa only [Function.onFun, Equiv.symm_apply_apply] using
      ReflTransGen.lift E.symm step _ _ path
  · intro a ha b hb
    obtain ⟨a, rfl⟩ := E.surjective a
    obtain ⟨b, rfl⟩ := E.surjective b
    exact ReflTransGen.lift E (fun x y => (hr x y).mpr) _ _ (h.2 a ((hmem a).mp ha) b ((hmem b).mp hb))

private theorem disjoint_image_on_window {X Y : Type} [deq : DecidableEq Y] (p : X → Y) (W A B : Finset X)
    (hp : Set.InjOn p (W : Set X)) (hA : A ⊆ W) (hB : B ⊆ W) :
    Disjoint (@Finset.image X Y deq p A) (@Finset.image X Y deq p B) ↔ Disjoint A B := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h x hx hy
    exact h (Finset.mem_image_of_mem p hx) (Finset.mem_image_of_mem p hy)
  · intro h y hy hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hz
    exact h ha ((hp (hB hb) (hA ha) he) ▸ hb)

private theorem disjoint_cast_tileFinsets {S R : InterfaceMatchingSector} (h : S = R)
    (A B : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) :
    let F (D : InterfaceMatchingSector) := Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)
    Disjoint (cast (congrArg F h) A) (cast (congrArg F h) B) ↔ Disjoint A B := by
  subst R
  rfl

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

private theorem disjoint_torusWindowFaceTiles {A B : Finset (U.family.Plaquette (some s₀))}
    (hA : A ⊆ interfacePerturbedContactFaces U s₀ (auxiliaryReference (U.sectorEquiv s₀))) :
    Disjoint (auxiliaryLiftFirstTorusWindowFaceTiles U hn M A)
      (auxiliaryLiftFirstTorusWindowFaceTiles U hn M B) ↔ Disjoint A B := by
  let h := U.sectorEquiv.apply_symm_apply S₀
  let F (D : InterfaceMatchingSector) := Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)
  let encode (X : Finset (U.family.Plaquette (some s₀))) : F (U.sectorEquiv s₀) :=
    (X.subtype (· ∈ interfacePerturbedContactFaces U s₀ (auxiliaryReference (U.sectorEquiv s₀)))).map
      (auxiliaryContactReferenceTile U s₀)
  change Disjoint (cast (congrArg F h) (encode A)) (cast (congrArg F h) (encode B)) ↔ Disjoint A B
  refine (disjoint_cast_tileFinsets h (encode A) (encode B)).trans ?_
  dsimp only [encode]
  rw [Finset.disjoint_map, Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · exact fun h a ha hb => h (a := ⟨a, hA ha⟩) (Finset.mem_subtype.mpr ha) (Finset.mem_subtype.mpr hb)
  · exact fun h a ha hb => h (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)

private theorem torusWindowGas_foot_subset (t : ℝ) (o : (G t).Obj) :
    (G t).foot o ⊆ interfacePerturbedContactFaces U s₀ (auxiliaryReference (U.sectorEquiv s₀)) := by
  cases o with
  | inl B =>
    exact auxiliaryLiftFirstExpandedFaces_contact_subset U s₀
      (auxiliaryLiftFirstWindowBlockEmbedding U hn M P B).val
  | inr m =>
    exact auxiliaryNormalizedMarkFootprint_subset U s₀
      (auxiliaryLiftFirstWindowMarkLabel U hn M P root m.1)

private theorem planarWindowGas_foot_subset (t : ℝ) (o : (H t).Obj) : (H t).foot o ⊆ T := by
  rcases o with B | ⟨m, d⟩
  · exact Finset.filter_subset _ _
  · exact Finset.filter_subset _ _

include hP hM ht hT

/-- On an embedded diagonal window, the actual finite-multiplicity
configurations reindex bijectively, preserving validity, signed weight
and membership in a single raw overlap group. -/
theorem auxiliaryLiftFirst_planarWindowGas_configs_withCost
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    ∃ e : (G t).Comp ≃ (H t).Comp,
      (∀ B, AuxiliaryLiftFirstPlanarHistorySupport B.val.val (P.liftComponent root) (e B).val.val) ∧
      ∃ ℓ : (G t).Lab ≃ (H t).Lab,
        ∃ d : ∀ m, (G t).Mk m ≃ (H t).Mk (ℓ m),
          let E : (G t).Obj ≃ (H t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
          (∀ o, ((H t).foot (E o)).image (projectPeriodicTile n a b) =
            auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).foot o)) ∧
          ∀ g : (G t).Config,
            let g' := Finsupp.equivCongrLeft E g
            ((H t).Valid g' ↔ (G t).Valid g) ∧
            (H t).weight g' = (G t).weight g ∧
            (IsGroup (H t).ov g' ↔ IsGroup (G t).ov g) ∧
            auxiliaryLiftFirstPlanarGasCost U φ T g' = auxiliaryLiftFirstGasCost U s₀
              (g.embDomain (auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t)) := by
  obtain ⟨e, he, ℓ, d, hd, hr⟩ := auxiliaryLiftFirst_planarWindowGas_objects_withCost U hn M P hP hM root ht
    φ T hT hTiles hmatch hinj hφ active
  let E : (G t).Obj ≃ (H t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
  obtain ⟨hf, hw, hcost⟩ := hr t
  change ∀ o, ((H t).foot (E o)).image (projectPeriodicTile n a b) =
    auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).foot o) at hf
  have hover (A B : (G t).Obj) : (H t).ov (E A) (E B) ↔ (G t).ov A B := by
    unfold GasData.ov
    apply not_congr
    refine (disjoint_image_on_window (projectPeriodicTile n a b) T _ _ hinj
      (planarWindowGas_foot_subset U φ T t _) (planarWindowGas_foot_subset U φ T t _)).symm.trans ?_
    have hDisjoint := congrArg₂ Disjoint (hf A) (hf B)
    exact (Iff.of_eq hDisjoint).trans
      (disjoint_torusWindowFaceTiles U hn M (torusWindowGas_foot_subset U hn M P root t A))
  have compat (A B : (G t).Comp) : (H t).compat (e A) (e B) ↔ (G t).compat A B := by
    let f := auxiliaryLiftFirstWindowBlockEmbedding U hn M P
    change Disjoint ((H t).cf (e A)) ((H t).cf (e B)) ↔
      (auxiliaryLiftFirstNormalizedGasData U s₀ t).compat (f A) (f B)
    rw [auxiliaryLiftFirstNormalizedGas_compat_iff_disjoint_footprint]
    exact (not_not.symm.trans (hover (.inl A) (.inl B)).not).trans not_not
  refine ⟨e, he, ℓ, d, hf, fun g => ?_⟩
  have hv : (H t).Valid (Finsupp.equivMapDomain E g) ↔ (G t).Valid g :=
    reindex_valid (G t) (H t) e ℓ d hd compat g
  refine ⟨hv, ?_, reindex_isGroup (G t) (H t) E hover g, ?_⟩
  · change (H t).weight (Finsupp.equivMapDomain E g) = (G t).weight g
    simp only [GasData.weight, hv, Finsupp.prod_equivMapDomain]
    congr 1
    exact Finsupp.prod_congr (fun o _ => hw o (g o))
  · let I := auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t
    change (g.equivMapDomain E).sum (fun o k => (k : ℝ) * auxiliaryLiftFirstPlanarObjectCost U φ T o) =
      auxiliaryLiftFirstGasCost U s₀ (g.embDomain I)
    rw [Finsupp.sum_equivMapDomain, auxiliaryLiftFirstGasCost, Finsupp.support_embDomain,
      Finset.sum_map]
    exact Finset.sum_congr rfl fun o _ => by
      rw [Finsupp.embDomain_apply_self]
      exact congrArg ((g o : ℝ) * ·) (hcost o)

include hP hM ht hT

/-- On an embedded diagonal window, the actual finite-multiplicity
configurations reindex bijectively, preserving validity, signed weight
and membership in a single raw overlap group. -/
theorem auxiliaryLiftFirst_planarWindowGas_configs
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    ∃ e : (G t).Comp ≃ (H t).Comp,
      (∀ B, AuxiliaryLiftFirstPlanarHistorySupport B.val.val (P.liftComponent root) (e B).val.val) ∧
      ∃ ℓ : (G t).Lab ≃ (H t).Lab,
        ∃ d : ∀ m, (G t).Mk m ≃ (H t).Mk (ℓ m),
          let E : (G t).Obj ≃ (H t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
          (∀ o, ((H t).foot (E o)).image (projectPeriodicTile n a b) =
            auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).foot o)) ∧
          ∀ g : (G t).Config,
            let g' := Finsupp.equivCongrLeft E g
            ((H t).Valid g' ↔ (G t).Valid g) ∧
            (H t).weight g' = (G t).weight g ∧
            (IsGroup (H t).ov g' ↔ IsGroup (G t).ov g) := by
  obtain ⟨e, he, ℓ, d, hf, hg⟩ := auxiliaryLiftFirst_planarWindowGas_configs_withCost U hn M P hP hM root ht
    φ T hT hTiles hmatch hinj hφ active t
  exact ⟨e, he, ℓ, d, hf, fun g => ⟨(hg g).1, (hg g).2.1, (hg g).2.2.1⟩⟩

end
end TiltedIsing.Impl.RG

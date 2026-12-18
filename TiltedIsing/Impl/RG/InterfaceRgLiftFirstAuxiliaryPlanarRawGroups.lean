-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowAmbientSlots
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowConfigurations

/-! # Actual marked raw groups on a trivial-stabilizer window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourTransferRegion TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem castBiUnion {A B : InterfaceMatchingSector} (h : A = B) {I : Type}
    (s : Finset I) (f : I → Finset (PeriodicTile A.n A.Θ₁ A.Θ₂)) :
    let F (D : InterfaceMatchingSector) := Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)
    cast (congrArg F h) (s.biUnion f) = s.biUnion (fun i => cast (congrArg F h) (f i)) := by
  subst B
  rfl

private theorem rawSupport_rebase {A B : InterfaceMatchingSector} (h : A = B)
    (W : Finset (PeriodicTile A.n A.Θ₁ A.Θ₂))
    (P : TorusPartialMatching (diagonalLattice B.n B.Θ₁ B.Θ₂)) :
    let Q := cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂)) h.symm) P
    let W' := cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) h) W
    (periodicPatternSupport A.n A.Θ₁ A.Θ₂ W : Set _) ⊆ Q.support ↔
      (periodicPatternSupport B.n B.Θ₁ B.Θ₂ W' : Set _) ⊆ P.support := by
  subst B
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
local notation "K" => auxiliaryLiftFirstNormalizedGasData U s₀
local notation "tiles" => auxiliaryLiftFirstTorusWindowFaceTiles U hn M

private theorem windowFaceTiles_biUnion {I : Type} (J : Finset I)
    (f : I → Finset (U.family.Plaquette (some s₀))) :
    tiles (J.biUnion f) = J.biUnion (fun i => tiles (f i)) := by
  let S := U.sectorEquiv s₀
  let h := U.sectorEquiv.apply_symm_apply S₀
  let Ref := interfacePerturbedContactFaces U s₀ (auxiliaryReference S)
  let F (D : InterfaceMatchingSector) := Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)
  let encode (A : Finset (U.family.Plaquette (some s₀))) : F S :=
    (A.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s₀)
  have hUnion : encode (J.biUnion f) = J.biUnion (fun i => encode (f i)) := by
    ext p
    simp only [encode, Finset.mem_map, Finset.mem_subtype, Finset.mem_biUnion]
    constructor
    · rintro ⟨q, ⟨i, hi, hq⟩, rfl⟩
      exact ⟨i, hi, q, hq, rfl⟩
    · rintro ⟨i, hi, q, hq, rfl⟩
      exact ⟨q, ⟨i, hi, hq⟩, rfl⟩
  change cast (congrArg F h) (encode (J.biUnion f)) =
    J.biUnion (fun i => cast (congrArg F h) (encode (f i)))
  exact (congrArg (cast (congrArg F h)) hUnion).trans (castBiUnion h J (fun i => encode (f i)))

private theorem planarGas_pattern_projection (t : ℝ)
    (E : (G t).Obj ≃ (H t).Obj)
    (hfoot : ∀ o, ((H t).foot (E o)).image (projectPeriodicTile n a b) = tiles ((G t).foot o))
    (g : (G t).Config) :
    ((H t).pattern (Finsupp.equivCongrLeft E g)).image (projectPeriodicTile n a b) =
      tiles ((G t).pattern g) := by
  simp only [GasData.pattern, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain,
    Finset.biUnion_image, windowFaceTiles_biUnion U hn M]
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨o, ho, rfl⟩, hq⟩
    exact ⟨o, ho, (hfoot o) ▸ hq⟩
  · rintro ⟨o, ho, hq⟩
    exact ⟨E o, ⟨o, ho, rfl⟩, (hfoot o).symm ▸ hq⟩

include hT in
private theorem projectedPlanarGas_pattern_support (hTiles : (T : Set _) ⊆ φ.tiling)
    (t : ℝ) (g : (H t).Config) :
    (periodicPatternSupport n a b (((H t).pattern g).image (projectPeriodicTile n a b)) : Set _) ⊆
      P.support := by
  intro v hv
  obtain ⟨tile, ht, hv⟩ := (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mp hv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
  have he' : ∃ o ∈ g.support, e ∈ (H t).foot o := by
    simpa only [GasData.pattern, Finset.mem_biUnion] using he
  obtain ⟨o, _, he⟩ := he'
  have hTile : e ∈ T := by
    cases o with
    | inl B => exact (Finset.filter_subset _ _) he
    | inr m => exact (Finset.filter_subset _ _) he
  have hedge := φ.isPerfectMatching.1 e (hTiles hTile)
  have hor : v ∈ periodicTileEdge n a b (projectPeriodicTile n a b e) := by
    simpa only [periodicTileEdge, Sym2.mem_iff] using hv
  rw [periodicTileEdge_project n a b e hedge] at hor
  have hin (z : HexVertex) (hz : z = e.1 ∨ z = e.2) : quotientHex _ z ∈ P.support := by
    apply liftComponent_subset_liftSupport P root
    exact hT ▸ (mem_triangleSupport_iff _ _).mpr ⟨e, hTile, hz⟩
  simp only [Sym2.map_mk, Sym2.mem_iff] at hor
  rcases hor with hv | hv
  · exact hv.symm ▸ hin e.1 (Or.inl rfl)
  · exact hv.symm ▸ hin e.2 (Or.inr rfl)

/-- In the marked group equivalence, every long slot keeps its owner and
the complete retained slice on the chosen planar sheet. -/
def AuxiliaryLiftFirstPlanarAmbientSlotsMatch (t : ℝ) (g : (H t).Config) (w : (K t).Config) : Prop :=
  ∀ L : ℕ, 0 < L →
    ∃ E : AuxiliaryLiftFirstPlanarLongSlots U T t g L ≃ AuxiliaryLiftFirstLongSlots U s₀ t w L,
      ∀ j, let D := auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
        let k := E j
        cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s₀)) '' D =
          auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val ∧
        ∀ f ∈ D, IsWBond (P.liftComponent root) f.1

private theorem ambientSlotsMatch_of_window (t : ℝ) (g : (H t).Config) (w : (G t).Config)
    (slots : ∀ (L : ℕ), 0 < L →
      ∃ E : AuxiliaryLiftFirstPlanarLongSlots U T t g L ≃
            AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t w L,
        ∀ j, let D := auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
          let k := E j
          cylOrientedFace (auxiliaryPeriodMap S₀) '' D =
            auxiliaryLiftFirstRetainedSlot k.1.val.val.val k.2.1 k.2.2.val ∧
          ∀ f ∈ D, IsWBond (P.liftComponent root) f.1) :
    AuxiliaryLiftFirstPlanarAmbientSlotsMatch U hn M P root φ T t g
      (w.embDomain (auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t)) := by
  intro L hL
  have he := slots L hL
  let E := he.choose
  have read := he.choose_spec
  have hi := auxiliaryLiftFirst_windowAmbient_longSlots U hn M P root t w L
  let I := hi.choose
  have hI := hi.choose_spec
  exact ⟨E.trans I, fun j => ⟨hI (E j) _ (read j).1, (read j).2⟩⟩

include hP hM ht hT in
/-- Valid ambient raw groups supported in an embedded diagonal window
correspond bijectively to the valid planar raw groups in that window.
Each group has the same signed weight and its exact planar pattern projects
to its ambient torus pattern. The same equivalence preserves retained
owner slots and full geometric and label cost (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLiftFirst_planarAmbientRawGroups_withLongSlotsAndCost
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    let Q := cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂))
      (U.sectorEquiv.apply_symm_apply S₀).symm) P
    let S := U.sectorEquiv s₀
    let A := {g : (K t).Config // (K t).Valid g ∧ IsGroup (K t).ov g ∧
      (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s₀ t g) : Set _) ⊆ Q.support}
    let B := {g : (H t).Config // (H t).Valid g ∧ IsGroup (H t).ov g}
    ∃ e : B ≃ A, ∀ g,
      (K t).weight (e g).val = (H t).weight g.val ∧
      ((H t).pattern g.val).image (projectPeriodicTile n a b) = tiles ((K t).pattern (e g).val) ∧
      auxiliaryLiftFirstPlanarGasCost U φ T g.val = auxiliaryLiftFirstGasCost U s₀ (e g).val ∧
      AuxiliaryLiftFirstPlanarAmbientSlotsMatch U hn M P root φ T t g.val (e g).val := by
  intro Q S A B
  have hcfg := auxiliaryLiftFirst_planarWindowGas_configs_withLongSlotsAndCost U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ active t
  let E : (G t).Obj ≃ (H t).Obj := hcfg.choose
  have hf := hcfg.choose_spec.1
  have hg := hcfg.choose_spec.2
  let F : (G t).Config ≃ (H t).Config := Finsupp.equivCongrLeft E
  let I := auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t
  have read (w : (G t).Config) :
      ((H t).pattern (F w)).image (projectPeriodicTile n a b) =
        tiles ((K t).pattern (w.embDomain I)) := by
    have hi := (auxiliaryLiftFirstWindowConfiguration_inclusion U hn M P root t w).2.1
    exact (planarGas_pattern_projection U hn M P root φ T t E hf w).trans (congrArg tiles hi.symm)
  have supported (w : (G t).Config) :
      (periodicPatternSupport S.n S.Θ₁ S.Θ₂
        (auxiliaryLiftFirstGasPatternTiles U s₀ t (w.embDomain I)) : Set _) ⊆ Q.support := by
    have h := rawSupport_rebase (U.sectorEquiv.apply_symm_apply S₀)
      (auxiliaryLiftFirstGasPatternTiles U s₀ t (w.embDomain I)) P
    apply h.mpr
    have hp := projectedPlanarGas_pattern_support U P root φ T hT hTiles t (F w)
    change (periodicPatternSupport n a b (tiles ((K t).pattern (w.embDomain I))) : Set _) ⊆ P.support
    rw [← read w]
    exact hp
  let f (g : B) : A := by
    let w := F.symm g.val
    have eq : F w = g.val := F.apply_symm_apply _
    obtain ⟨hv, _, hgroup, _⟩ := hg w
    change (H t).Valid (F w) ↔ (G t).Valid w at hv
    change IsGroup (H t).ov (F w) ↔ IsGroup (G t).ov w at hgroup
    rw [eq] at hv hgroup
    obtain ⟨hw, _, _, hwGroup⟩ := auxiliaryLiftFirstWindowConfiguration_inclusion U hn M P root t w
    exact ⟨w.embDomain I, hw.mpr (hv.mp g.property.1), hwGroup.mpr (hgroup.mp g.property.2), supported w⟩
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact F.symm.injective (Finsupp.embDomain_inj.mp (congrArg Subtype.val h))
    · intro g
      obtain ⟨w, he, _⟩ := auxiliaryLiftFirstWindowConfiguration_exists U hn M P root t g.val
        g.property.1 hP g.property.2.2
      have hval := g.property.1
      have hgrp := g.property.2.1
      rw [← he] at hval hgrp
      obtain ⟨hv, _, _, hgroup⟩ := auxiliaryLiftFirstWindowConfiguration_inclusion U hn M P root t w
      obtain ⟨hw, _, hwGroup, _⟩ := hg w
      refine ⟨⟨F w, hw.mpr (hv.mp hval), hwGroup.mpr (hgroup.mp hgrp)⟩, ?_⟩
      apply Subtype.ext
      change (F.symm (F w)).embDomain I = g.val
      rw [F.symm_apply_apply]
      exact he
  refine ⟨Equiv.ofBijective f hb, fun g => ?_⟩
  let w := F.symm g.val
  have eq : F w = g.val := F.apply_symm_apply _
  have hw := (hg w).2.1
  change (H t).weight (F w) = (G t).weight w at hw
  refine ⟨(auxiliaryLiftFirstWindowConfiguration_inclusion U hn M P root t w).2.2.1.trans (eq ▸ hw).symm, ?_⟩
  have cost : auxiliaryLiftFirstPlanarGasCost U φ T (F w) =
      auxiliaryLiftFirstGasCost U s₀ (w.embDomain I) := (hg w).2.2.2.1
  refine ⟨eq ▸ read w, eq ▸ cost, ?_⟩
  have hs := ambientSlotsMatch_of_window U hn M P root φ T t (F w) w (hg w).2.2.2.2
  exact Eq.mp (congrArg (fun g' => AuxiliaryLiftFirstPlanarAmbientSlotsMatch U hn M P root φ T t g'
    (w.embDomain I)) eq) hs

include hP hM ht hT in
/-- Valid ambient raw groups supported in an embedded diagonal window
correspond bijectively to the valid planar raw groups in that window.
Each group has the same signed weight and its exact planar pattern projects
to its ambient torus pattern. The same equivalence preserves retained
owner slots (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLiftFirst_planarAmbientRawGroups_withLongSlots
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    let Q := cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂))
      (U.sectorEquiv.apply_symm_apply S₀).symm) P
    let S := U.sectorEquiv s₀
    let A := {g : (K t).Config // (K t).Valid g ∧ IsGroup (K t).ov g ∧
      (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s₀ t g) : Set _) ⊆ Q.support}
    let B := {g : (H t).Config // (H t).Valid g ∧ IsGroup (H t).ov g}
    ∃ e : B ≃ A, ∀ g,
      (K t).weight (e g).val = (H t).weight g.val ∧
      ((H t).pattern g.val).image (projectPeriodicTile n a b) = tiles ((K t).pattern (e g).val) ∧
      AuxiliaryLiftFirstPlanarAmbientSlotsMatch U hn M P root φ T t g.val (e g).val := by
  intro Q S A B
  have he := auxiliaryLiftFirst_planarAmbientRawGroups_withLongSlotsAndCost U hn M P hP hM root ht
    φ T hT hTiles hmatch hinj hφ active t
  refine ⟨he.choose, fun g => ?_⟩
  have h := he.choose_spec g
  exact ⟨h.1, h.2.1, h.2.2.2⟩

include hP hM ht hT in
/-- Valid ambient raw groups supported in an embedded diagonal window
correspond bijectively to the valid planar raw groups in that window.
Each group has the same signed weight and its exact planar pattern projects
to its ambient torus pattern (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLiftFirst_planarAmbientRawGroups
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    let Q := cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂))
      (U.sectorEquiv.apply_symm_apply S₀).symm) P
    let S := U.sectorEquiv s₀
    let A := {g : (K t).Config // (K t).Valid g ∧ IsGroup (K t).ov g ∧
      (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s₀ t g) : Set _) ⊆ Q.support}
    let B := {g : (H t).Config // (H t).Valid g ∧ IsGroup (H t).ov g}
    ∃ e : B ≃ A, ∀ g,
      (K t).weight (e g).val = (H t).weight g.val ∧
      ((H t).pattern g.val).image (projectPeriodicTile n a b) = tiles ((K t).pattern (e g).val) := by
  intro Q S A B
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarAmbientRawGroups_withLongSlots U hn M P hP hM root ht
    φ T hT hTiles hmatch hinj hφ active t
  exact ⟨e, fun g => ⟨(he g).1, (he g).2.1⟩⟩

end
end TiltedIsing.Impl.RG

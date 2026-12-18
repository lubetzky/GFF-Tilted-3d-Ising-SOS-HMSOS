-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusWindowLabelTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusInteractionTranslation

/-! # Translation of eligible decorations on the actual torus window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
  TiltedIsing.Impl.Transfer
open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
local notation "Λ" => diagonalLattice n a b

private def windowBondOrbit (S : InterfaceMatchingSector)
    (q : CylOrientedFace (auxiliaryPeriodMap S)) : InterfaceCylinderPlaquette S :=
  auxiliaryBondOrbitEquiv S q.1

private theorem windowBondOrbit_mk (S : InterfaceMatchingSector) (q : OrientedReferenceFace) :
    windowBondOrbit S (cylOrientedFace (auxiliaryPeriodMap S) q) =
      interfaceCylinderPlaquetteProjection S q.1 := rfl

private theorem castCylinderPlaquette_mk {S T : InterfaceMatchingSector} (h : S = T) (b : Bond) :
    Equiv.cast (congrArg InterfaceCylinderPlaquette h) (interfaceCylinderPlaquetteProjection S b) =
      interfaceCylinderPlaquetteProjection T b := by
  subst T
  rfl

private theorem blockContactFootprint_cast {S : InterfaceMatchingSector} (s : U.family.Sector)
    (h : S = U.sectorEquiv s) (B : AuxiliaryLiftFirstNormalizedBlock S) :
    auxiliaryLiftFirstNormalizedBlockFootprint U s
      (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) B) =
      (auxiliaryLiftFirstExpandedFaces B.val).image
        (fun q => (U.auxiliaryPlaquetteEquiv s).symm
          (Equiv.cast (congrArg InterfaceCylinderPlaquette h) (windowBondOrbit S q))) := by
  subst S
  rfl

private theorem blockOrbit_disjoint_cast {S T : InterfaceMatchingSector} (h : S = T)
    (A B : AuxiliaryLiftFirstNormalizedBlock S) :
    let e := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h)
    Disjoint (auxiliaryLiftFirstExpandedFaces (e A).val) (auxiliaryLiftFirstExpandedFaces (e B).val) ↔
      Disjoint (auxiliaryLiftFirstExpandedFaces A.val) (auxiliaryLiftFirstExpandedFaces B.val) := by
  subst T
  rfl

/-- The actual window-block equivalence preserves the assigned contact footprint,
disjointness of the expanded oriented windows, and the block energy weight. -/
theorem auxiliaryLiftFirst_torusWindowBlockData_translate (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
    (M : HoneycombTorusMatching Λ) (P : TorusPartialMatching Λ)
    (root : P.liftSupport) (root' : (auxiliaryLiftFirstTranslateTorusWindow t P).liftSupport) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let Q := auxiliaryLiftFirstTranslateTorusWindow t P
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    let G := auxiliaryLiftFirstTorusWindowGas U hn M P root
    let H := auxiliaryLiftFirstTorusWindowGas U hn N Q root'
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' ∧
      ∃ hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice,
      ∃ E : AuxiliaryLiftFirstTorusWindowBlock hn M P ≃ AuxiliaryLiftFirstTorusWindowBlock hn N Q,
        (∀ B, (E B).val.val.history.interface = physicalInterfaceCubeTranslate u B.val.val.history.interface) ∧
        (∀ B, (H 0).cf (E B) = ((G 0).cf B).map (auxiliaryLiftFirst_contactFaceShift U s s' hp u).toEmbedding) ∧
        (∀ A B, (H 0).compat (E A) (E B) ↔ (G 0).compat A B) ∧
        ∀ β B, (H β).cw (E B) = (G β).cw B := by
  intro N Q S S' s s' G H
  obtain ⟨u, hu, hp, href, E, hE⟩ := auxiliaryLiftFirst_torusWindowBlocks_translate hn t M P
  let hS : S = U.sectorEquiv s := (U.sectorEquiv.apply_symm_apply S).symm
  let hS' : S' = U.sectorEquiv s' := (U.sectorEquiv.apply_symm_apply S').symm
  have hΓ : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice := by
    rw [← hS, ← hS', InterfaceMatchingSector.periodLattice_eq_periodHom_range,
      InterfaceMatchingSector.periodLattice_eq_periodHom_range]
    exact congrArg AddMonoidHom.range hp
  let f := auxiliaryLiftFirst_contactFaceShift U s s' hΓ u
  let Qf := auxiliaryLiftFirst_cylFaceTranslation hp u
  let g (q : CylOrientedFace (auxiliaryPeriodMap S)) :=
    (U.auxiliaryPlaquetteEquiv s).symm
      (Equiv.cast (congrArg InterfaceCylinderPlaquette hS) (windowBondOrbit S q))
  let g' (q : CylOrientedFace (auxiliaryPeriodMap S')) :=
    (U.auxiliaryPlaquetteEquiv s').symm
      (Equiv.cast (congrArg InterfaceCylinderPlaquette hS') (windowBondOrbit S' q))
  have comm (q : CylOrientedFace (auxiliaryPeriodMap S)) : g' (Qf q) = f (g q) := by
    obtain ⟨⟨c, i⟩, b⟩ := q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    change g' (Qf (cylOrientedFace _ ((z, i), b))) = f (g (cylOrientedFace _ ((z, i), b)))
    rw [show Qf (cylOrientedFace _ ((z, i), b)) = cylOrientedFace _ (orientedFaceShift u ((z, i), b))
      from auxiliaryLiftFirst_cylFaceTranslation_mk hp u _]
    have read (q : OrientedReferenceFace) :
        g (cylOrientedFace (auxiliaryPeriodMap S) q) =
          (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) q.1) := by
      unfold g
      rw [windowBondOrbit_mk, castCylinderPlaquette_mk hS]
    have read' (q : OrientedReferenceFace) :
        g' (cylOrientedFace (auxiliaryPeriodMap S') q) =
          (U.auxiliaryPlaquetteEquiv s').symm (interfaceCylinderPlaquetteProjection (U.sectorEquiv s') q.1) := by
      unfold g'
      rw [windowBondOrbit_mk, castCylinderPlaquette_mk hS']
    change g' (cylOrientedFace (auxiliaryPeriodMap S') (orientedFaceShift u ((z, i), b))) =
      f (g (cylOrientedFace (auxiliaryPeriodMap S) ((z, i), b)))
    rw [read, read']
    exact (auxiliaryLiftFirst_contactFaceShift_bond U s s' hΓ u (z, i)).symm
  let W (B : AuxiliaryLiftFirstTorusWindowBlock hn M P) := auxiliaryLiftFirstExpandedFaces B.val.val
  let W' (B : AuxiliaryLiftFirstTorusWindowBlock hn N Q) := auxiliaryLiftFirstExpandedFaces B.val.val
  have hW (B : AuxiliaryLiftFirstTorusWindowBlock hn M P) : W' (E B) = (W B).map Qf.toEmbedding :=
    (hE B).2.2
  refine ⟨u, hu, href, hΓ, E, fun B => (hE B).1, ?_, ?_, ?_⟩
  · intro B
    have hi : (G 0).cf B = (W B).image g := blockContactFootprint_cast U s hS B.val
    have hj : (H 0).cf (E B) = (W' (E B)).image g' := blockContactFootprint_cast U s' hS' (E B).val
    change (H 0).cf (E B) = ((G 0).cf B).map f.toEmbedding
    rw [hi, hj, hW]
    apply Finset.ext
    intro p
    constructor
    · intro h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
      exact Finset.mem_map.mpr ⟨g q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, (comm q).symm⟩
    · intro h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_image.mpr ⟨Qf q, Finset.mem_map_of_mem _ hq, comm q⟩
  · intro A B
    have hi : (G 0).compat A B ↔ Disjoint (W A) (W B) :=
      blockOrbit_disjoint_cast hS A.val B.val
    have hj : (H 0).compat (E A) (E B) ↔ Disjoint (W' (E A)) (W' (E B)) :=
      blockOrbit_disjoint_cast hS' (E A).val (E B).val
    change (H 0).compat (E A) (E B) ↔ (G 0).compat A B
    rw [hi, hj, hW, hW]
    exact Finset.disjoint_map _
  · intro β B
    change Real.exp (-β * (E B).val.val.history.excess) = Real.exp (-β * B.val.val.history.excess)
    rw [(hE B).2.1]

private theorem contactFaces_shift (s s' : U.family.Sector)
    (hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
    (u : Cube) (σ : Cube → Bool) :
    let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
    interfacePerturbedContactFaces U s' (physicalInterfaceCubeTranslate u σ) =
      (interfacePerturbedContactFaces U s σ).map f.toEmbedding := by
  intro f
  let S := U.sectorEquiv s
  let S' := U.sectorEquiv s'
  let A := (U.auxiliaryPlaquetteEquiv s).symm '' auxiliaryInterfacePlaquettes S σ
  let B := (U.auxiliaryPlaquetteEquiv s').symm ''
    auxiliaryInterfacePlaquettes S' (physicalInterfaceCubeTranslate u σ)
  have hA : B = f '' A := by
    ext p
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      let q : Bond := interfaceTranslateBond (-u) b
      have hq : interfaceTranslateBond u q = b := by
        rcases b with ⟨z, i⟩
        simp [q, interfaceTranslateBond, add_assoc]
      refine ⟨(U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S q), ?_, ?_⟩
      · refine ⟨_, ⟨q, ?_, rfl⟩, rfl⟩
        change σ q.1 ≠ σ (q.1 + TiltedIsing.unitVec q.2)
        change σ (b.1 - u) ≠ σ (b.1 + TiltedIsing.unitVec b.2 - u) at hb
        simpa only [q, interfaceTranslateBond, ← sub_eq_add_neg, add_sub_right_comm] using hb
      · rw [auxiliaryLiftFirst_contactFaceShift_bond U s s' hp u q, hq]
    · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      rw [auxiliaryLiftFirst_contactFaceShift_bond U s s' hp u b]
      refine ⟨_, ⟨interfaceTranslateBond u b, ?_, rfl⟩, rfl⟩
      change σ (b.1 + u - u) ≠ σ ((b.1 + u) + TiltedIsing.unitVec b.2 - u)
      rw [add_sub_cancel_right, add_right_comm b.1 u, add_sub_cancel_right]
      exact hb
  by_cases hfin : (auxiliaryInterfacePlaquettes S σ).Finite
  · have hB : B.Finite := hA ▸ (hfin.image _).image _
    have hfin' : (auxiliaryInterfacePlaquettes S' (physicalInterfaceCubeTranslate u σ)).Finite :=
      (Set.finite_image_iff (U.auxiliaryPlaquetteEquiv s').symm.injective.injOn).mp hB
    exact auxiliaryLiftFirst_contactFaces_translate U s s' hp u σ hfin hfin'
  · have hfinA : ¬ A.Finite := fun h =>
      hfin ((Set.finite_image_iff (U.auxiliaryPlaquetteEquiv s).symm.injective.injOn).mp h)
    have hfinB : ¬ B.Finite := fun h =>
      hfinA ((Set.finite_image_iff f.injective.injOn).mp (hA ▸ h))
    unfold interfacePerturbedContactFaces
    rw [dite_eq_right hfinA, dite_eq_right hfinB, Finset.map_empty]

private theorem windowBlockInterface_cast {S T : InterfaceMatchingSector} (h : S = T)
    (B : AuxiliaryLiftFirstNormalizedBlock S) :
    (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) B).val.history.interface =
      B.val.history.interface := by
  subst T
  rfl

private theorem mobius_embedding {A B : Type} (e : A ↪ B) (J : Finset A) (f : Finset B → ℤ) :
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

private theorem windowInteractionWeight_translate
    (s s' : U.family.Sector)
    (hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
    (u : Cube)
    (href : physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv s)) =
      auxiliaryReference (U.sectorEquiv s'))
    {A B : Type}
    (i : A ↪ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s))
    (j : B ↪ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s'))
    (E : A ≃ B)
    (hI : ∀ a, (j (E a)).val.history.interface = physicalInterfaceCubeTranslate u (i a).val.history.interface)
    (x : U.family.Label (some s)) (y : U.family.Label (some s'))
    (hlabel : ∀ p, auxiliaryLiftFirst_contactFaceShift U s s' hp u p ∈ U.family.carrier (some s') y ↔
      p ∈ U.family.carrier (some s) x)
    (β : ℝ) (hw : contactActivity U.family β (some s') y = contactActivity U.family β (some s) x)
    (J : Finset A) :
    auxiliaryLiftFirstNormalizedInteractionWeight U s' β ((J.map E.toEmbedding).map j) y =
      auxiliaryLiftFirstNormalizedInteractionWeight U s β (J.map i) x := by
  let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
  have hRef := contactFaces_shift U s s' hp u (auxiliaryReference (U.sectorEquiv s))
  dsimp only at hRef
  rw [href] at hRef
  change interfacePerturbedContactFaces U s' (auxiliaryReference (U.sectorEquiv s')) =
    (interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))).map f.toEmbedding at hRef
  have mem (F : Finset (U.family.Plaquette (some s))) (p : U.family.Plaquette (some s)) :
      f p ∈ F.map f.toEmbedding ↔ p ∈ F := by
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have hmem (a : A) (p : U.family.Plaquette (some s)) :
      f p ∈ auxiliaryLiftFirstNormalizedBlockChange U s' (j (E a)) ↔
        p ∈ auxiliaryLiftFirstNormalizedBlockChange U s (i a) := by
    have hFace := contactFaces_shift U s s' hp u (i a).val.history.interface
    dsimp only at hFace
    rw [← hI a] at hFace
    change interfacePerturbedContactFaces U s' (j (E a)).val.history.interface =
      (interfacePerturbedContactFaces U s (i a).val.history.interface).map f.toEmbedding at hFace
    simp only [auxiliaryLiftFirstNormalizedBlockChange, Finset.mem_symmDiff, hFace, hRef, mem]
  have readUnion (K : Finset A) (p : U.family.Plaquette (some s)) :
      f p ∈ ((K.map E.toEmbedding).map j).biUnion (auxiliaryLiftFirstNormalizedBlockChange U s') ↔
        p ∈ (K.map i).biUnion (auxiliaryLiftFirstNormalizedBlockChange U s) := by
    constructor
    · intro h
      obtain ⟨b, hb, hbp⟩ := Finset.mem_biUnion.mp h
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb₀
      exact Finset.mem_biUnion.mpr ⟨i a, Finset.mem_map_of_mem _ ha, (hmem a p).mp hbp⟩
    · intro h
      obtain ⟨a₀, ha₀, hap⟩ := Finset.mem_biUnion.mp h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha₀
      exact Finset.mem_biUnion.mpr ⟨j (E a), Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ ha),
        (hmem a p).mpr hap⟩
  have read (K : Finset A) :
      auxiliaryLiftFirstNormalizedContact U s' y ((K.map E.toEmbedding).map j) =
        auxiliaryLiftFirstNormalizedContact U s x (K.map i) := by
    unfold auxiliaryLiftFirstNormalizedContact
    apply if_congr ?_ rfl rfl
    refine f.surjective.exists.trans (exists_congr fun p => and_congr ?_ (hlabel p))
    simp only [Finset.mem_symmDiff, hRef, mem, readUnion]
  have heq : (fun K : Finset A => auxiliaryLiftFirstNormalizedContact U s' y (K.map (E.toEmbedding.trans j))) =
      (fun K : Finset A => auxiliaryLiftFirstNormalizedContact U s x (K.map i)) := by
    funext K
    rw [← Finset.map_map]
    exact read K
  have hcoeff :
      interfacePerturbedMobiusCoefficient (auxiliaryLiftFirstNormalizedContact U s' y)
        ((J.map E.toEmbedding).map j) =
      interfacePerturbedMobiusCoefficient (auxiliaryLiftFirstNormalizedContact U s x) (J.map i) := by
    calc
      _ = interfacePerturbedMobiusCoefficient
          (fun K => auxiliaryLiftFirstNormalizedContact U s' y (K.map (E.toEmbedding.trans j))) J := by
        rw [Finset.map_map]
        exact mobius_embedding (E.toEmbedding.trans j) J _
      _ = _ := (congrArg (fun c => interfacePerturbedMobiusCoefficient c J) heq).trans
        (mobius_embedding i J _).symm
  exact congrArg₂ (fun (w : ℝ) (k : ℤ) => w * (k : ℝ)) hw hcoeff

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- The actual torus window has precisely the translated eligible decorations.
-- Reindexing carries every required block set and both kinds of mark footprint.
theorem auxiliaryLiftFirst_torusWindowDecorations_translate (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
    (M : HoneycombTorusMatching Λ) (P : TorusPartialMatching Λ)
    (root : P.liftSupport) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root' : (auxiliaryLiftFirstTranslateTorusWindow t P).liftSupport) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let Q := auxiliaryLiftFirstTranslateTorusWindow t P
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    let G := auxiliaryLiftFirstTorusWindowGas U hn M P root
    let H := auxiliaryLiftFirstTorusWindowGas U hn N Q root'
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' ∧
      ∃ hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice,
      ∃ (E : (G 0).Comp ≃ (H 0).Comp) (L : (G 0).Lab ≃ (H 0).Lab)
        (D : ∀ m, (G 0).Mk m ≃ (H 0).Mk (L m)),
        (∀ B, (E B).val.val.history.interface = physicalInterfaceCubeTranslate u B.val.val.history.interface) ∧
        (∀ B, (H 0).cf (E B) = ((G 0).cf B).map (auxiliaryLiftFirst_contactFaceShift U s s' hp u).toEmbedding) ∧
        (∀ m, (H 0).lf (L m) = ((G 0).lf m).map (auxiliaryLiftFirst_contactFaceShift U s s' hp u).toEmbedding) ∧
        (∀ A B, (H 0).compat (E A) (E B) ↔ (G 0).compat A B) ∧
        (∀ β B, (H β).cw (E B) = (G β).cw B) ∧
        (∀ m, U.family.mass (some s') ((L m).elim (fun r => r.1.val) Subtype.val) =
          U.family.mass (some s) (m.elim (fun r => r.1.val) Subtype.val)) ∧
        (∀ m d, (H 0).req (L m) (D m d) = ((G 0).req m d).map E.toEmbedding) ∧
        ∀ β m d, (H β).mw (L m) (D m d) = (G β).mw m d := by
  intro N Q S S' s s' G H
  obtain ⟨u, hu, href, hp, E, hI, hcf, hcompat, hcw⟩ :=
    auxiliaryLiftFirst_torusWindowBlockData_translate U hn t M P root root'
  obtain ⟨v, hv, href', _, L, R, hL, hLfoot, hR⟩ :=
    auxiliaryLiftFirst_torusWindowMarks_translate U hn t M P root hP root'
  have huv := auxiliaryLiftFirst_referenceShift_unique S u v (hu.trans hv.symm) (href.trans href'.symm)
  subst v
  let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
  let e : (G 0).Lab ≃ (H 0).Lab := R.sumCongr L
  have hlf (m : (G 0).Lab) : (H 0).lf (e m) = ((G 0).lf m).map f.toEmbedding := by
    rcases m with r | x
    · have h := hLfoot r.1
      change (H 0).lf (.inr (R r).1) = _
      rw [(hR r).1]
      exact h
    · exact hLfoot x
  let D (m : (G 0).Lab) : (G 0).Mk m ≃ (H 0).Mk (e m) := by
    rcases m with r | x
    · exact Equiv.refl PUnit
    · let p (J : Finset (G 0).Comp) :=
        J.Nonempty ∧ ∀ B ∈ J, ¬ Disjoint ((G 0).cf B) ((G 0).lf (.inr x))
      let q (J : Finset (H 0).Comp) :=
        J.Nonempty ∧ ∀ B ∈ J, ¬ Disjoint ((H 0).cf B) ((H 0).lf (.inr (L x)))
      have hpJ (J : Finset (G 0).Comp) :
          p J ↔ q (J.map E.toEmbedding) := by
        have hd (B : (G 0).Comp) :
            Disjoint ((H 0).cf (E B)) ((H 0).lf (.inr (L x))) ↔
              Disjoint ((G 0).cf B) ((G 0).lf (.inr x)) := by
          have hl : (H 0).lf (.inr (L x)) = ((G 0).lf (.inr x)).map f.toEmbedding := hLfoot x
          rw [hcf B, hl]
          exact Finset.disjoint_map _
        constructor
        · rintro ⟨hne, h⟩
          refine ⟨hne.map, ?_⟩
          intro A hA
          obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hA
          exact fun h' => h B hB ((hd B).mp h')
        · rintro ⟨hne, h⟩
          refine ⟨Finset.map_nonempty.mp hne, ?_⟩
          intro B hB h'
          exact h (E B) (Finset.mem_map_of_mem _ hB) ((hd B).mpr h')
      let i := auxiliaryLiftFirstWindowBlockEmbedding U hn M P
      let j := auxiliaryLiftFirstWindowBlockEmbedding U hn N Q
      change {J : Finset (G 0).Comp // (J.map i).Nonempty ∧
          ∀ B ∈ J.map i, ¬ Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s B) ((G 0).lf (.inr x))} ≃
        {J : Finset (H 0).Comp // (J.map j).Nonempty ∧
          ∀ B ∈ J.map j, ¬ Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s' B) ((H 0).lf (.inr (L x)))}
      apply (Equiv.finsetCongr E).subtypeEquiv
      intro J
      rw [Finset.map_nonempty, Finset.map_nonempty,
        Finset.forall_mem_map, Finset.forall_mem_map]
      exact hpJ J
  refine ⟨u, hu, href, hp, E, e, D, hI, hcf, hlf, hcompat, hcw, ?_, ?_, ?_⟩
  · rintro (r | x)
    · change U.family.mass (some s') (R r).1.val = U.family.mass (some s) r.1.val
      rw [(hR r).1]
      exact (hL r.1).2.2.1
    · exact (hL x).2.2.1
  · rintro (r | x) d
    · exact (Finset.map_empty _).symm
    · rfl
  · intro β m d
    rcases m with r | x
    · exact (hR r).2.2 β
    · let i := auxiliaryLiftFirstWindowBlockEmbedding U hn M P
      let j := auxiliaryLiftFirstWindowBlockEmbedding U hn N Q
      let hS : S = U.sectorEquiv s := (U.sectorEquiv.apply_symm_apply S).symm
      let hS' : S' = U.sectorEquiv s' := (U.sectorEquiv.apply_symm_apply S').symm
      have hs (a : (G 0).Comp) :
          (j (E a)).val.history.interface = physicalInterfaceCubeTranslate u (i a).val.history.interface := by
        exact (windowBlockInterface_cast hS' (E a).val).trans ((hI a).trans
          (congrArg (physicalInterfaceCubeTranslate u) (windowBlockInterface_cast hS a.val).symm))
      have hRef : physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv s)) =
          auxiliaryReference (U.sectorEquiv s') := by
        rw [← hS, ← hS']
        exact href
      change auxiliaryLiftFirstNormalizedInteractionWeight U s' β ((d.val.map E.toEmbedding).map j) (L x).val =
        auxiliaryLiftFirstNormalizedInteractionWeight U s β (d.val.map i) x.val
      exact windowInteractionWeight_translate U s s' hp u hRef i j E hs x.val (L x).val
        (hL x).2.1 β ((hL x).2.2.2 β) d.val

end
end TiltedIsing.Impl.RG

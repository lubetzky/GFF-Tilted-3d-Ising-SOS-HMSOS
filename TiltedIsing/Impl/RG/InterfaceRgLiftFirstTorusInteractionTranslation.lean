-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusWindowBlockTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusReferenceMarkTranslation
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryNormalizedGas

/-! # Translation of the actual normalized contact activities -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Transfer
open scoped Classical symmDiff
noncomputable section

/-- The anchored cube shift is determined by the translated reference and the diagonal shift. -/
theorem auxiliaryLiftFirst_referenceShift_unique (S : InterfaceMatchingSector) (u v : Cube)
    (hp : diagProj u = diagProj v)
    (h : physicalInterfaceCubeTranslate u (auxiliaryReference S) =
      physicalInterfaceCubeTranslate v (auxiliaryReference S)) : u = v := by
  have le_of (a b : Cube) (hproj : diagProj a = diagProj b)
      (he : physicalInterfaceCubeTranslate a (auxiliaryReference S) =
        physicalInterfaceCubeTranslate b (auxiliaryReference S)) : a.2.2 ≤ b.2.2 := by
    let height := matchingHeight S.planeMatching 0
    let c := matchingCube 0 height
    have hdiag : diagProj (c + a - b) = 0 := by
      have h₁ := congrArg Prod.fst hproj
      have h₂ := congrArg Prod.snd hproj
      change a.1 - a.2.2 = b.1 - b.2.2 at h₁
      change a.2.1 - a.2.2 = b.2.1 - b.2.2 at h₂
      apply Prod.ext
      · change (0 + height + a.1 - b.1) - (height + a.2.2 - b.2.2) = 0
        omega
      · change (0 + height + a.2.1 - b.2.1) - (height + a.2.2 - b.2.2) = 0
        omega
    have hc : auxiliaryReference S c = true := by
      change matchingSurface S.planeMatching (matchingCube 0 height) = true
      rw [matchingSurface_diagonal_ends]
      exact decide_eq_true le_rfl
    have hread := congrFun he (c + a)
    change auxiliaryReference S (c + a - a) = auxiliaryReference S (c + a - b) at hread
    rw [add_sub_cancel_right, hc] at hread
    change true = decide ((c + a - b).2.2 ≤ matchingHeight S.planeMatching (diagProj (c + a - b))) at hread
    rw [hdiag] at hread
    have hle : height + a.2.2 - b.2.2 ≤ height := of_decide_eq_true hread.symm
    omega
  have hz := le_antisymm (le_of u v hp h) (le_of v u hp.symm h.symm)
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  change u.1 - u.2.2 = v.1 - v.2.2 at h₁
  change u.2.1 - u.2.2 = v.2.1 - v.2.2 at h₂
  exact Prod.ext (by omega) (Prod.ext (by omega) hz)

private theorem castNormalizedBlock_interface {S T : InterfaceMatchingSector} (h : S = T)
    (B : AuxiliaryLiftFirstNormalizedBlock S) :
    ((Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h)) B).val.history.interface =
      B.val.history.interface := by
  subst T
  rfl

private theorem mobius_map {A B : Type} (e : A ↪ B) (J : Finset A) (f : Finset B → ℤ) :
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

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Definition 4.3 [`def:rg-admissible`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- On an active torus, translation transports the actual compatible-history
-- block carrier and the contact labels. Every subset contact test and
-- the corresponding Möbius activity are preserved, at all temperatures.
theorem auxiliaryLiftFirst_torusInteractionActivity_translate {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
    (M : HoneycombTorusMatching (diagonalLattice n a b))
    (hactive : 0 < lozengeCount n a b M 2) :
    let source := interfaceMatchingSectorOf n a b hn M
    let target := interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching t M)
    let x := U.sectorEquiv.symm source
    let y := U.sectorEquiv.symm target
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      ∃ E : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv x) ≃
          AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv y),
        ∃ L : U.family.Label (some x) ≃ U.family.Label (some y),
          (∀ B, (E B).val.history.interface = physicalInterfaceCubeTranslate u B.val.history.interface) ∧
          (∀ l J, auxiliaryLiftFirstNormalizedContact U y (L l) (J.map E.toEmbedding) =
            auxiliaryLiftFirstNormalizedContact U x l J) ∧
          ∀ β l J, auxiliaryLiftFirstNormalizedInteractionWeight U y β (J.map E.toEmbedding) (L l) =
            auxiliaryLiftFirstNormalizedInteractionWeight U x β J l := by
  intro source target x y
  obtain ⟨u, hu, _, href, E₀, hE₀⟩ := auxiliaryLiftFirst_torusNormalizedBlock_translate hn t M
  obtain ⟨v, hv, hanchor, hp, L, hcarrier, hactivity⟩ := auxiliaryLiftFirst_torusLabels_translate U hn t M
  have hv' : diagProj (-v) = sortingTranslation t := by
    have h := congrArg Neg.neg hv
    simpa [diagProj, sub_eq_add_neg, add_comm] using h
  have htrans : physicalInterfaceCubeTranslate (-v) (auxiliaryReference source) = auxiliaryReference target := by
    funext c
    simpa [physicalInterfaceCubeTranslate] using (hanchor c).symm
  have heq : u = -v := auxiliaryLiftFirst_referenceShift_unique source u (-v)
    (hu.trans hv'.symm) (href.trans htrans.symm)
  let hx : U.sectorEquiv x = source := U.sectorEquiv.apply_symm_apply _
  let hy : U.sectorEquiv y = target := U.sectorEquiv.apply_symm_apply _
  let cx := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock hx)
  let cy := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock hy.symm)
  let E := cx.trans (E₀.trans cy)
  have hs (B : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv x)) :
      (E B).val.history.interface = physicalInterfaceCubeTranslate u B.val.history.interface := by
    change (cy (E₀ (cx B))).val.history.interface = _
    calc
      _ = (E₀ (cx B)).val.history.interface := castNormalizedBlock_interface hy.symm _
      _ = physicalInterfaceCubeTranslate u (cx B).val.history.interface := (hE₀ (cx B)).1
      _ = _ := congrArg (physicalInterfaceCubeTranslate u) (castNormalizedBlock_interface hx B)
  have activeX : 0 < lozengeCount (U.sectorEquiv x).n (U.sectorEquiv x).Θ₁
      (U.sectorEquiv x).Θ₂ (U.sectorEquiv x).matching 2 := by
    rw [hx]
    exact hactive
  have activeY : 0 < lozengeCount (U.sectorEquiv y).n (U.sectorEquiv y).Θ₁
      (U.sectorEquiv y).Θ₂ (U.sectorEquiv y).matching 2 := by
    rw [hy]
    exact (auxiliaryLiftFirst_lozengeCount_translate hn t M 2).symm ▸ hactive
  let e := auxiliaryLiftFirst_contactFaceShift U x y hp u
  have hr : physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv x)) =
      auxiliaryReference (U.sectorEquiv y) := by
    rw [hx, hy]
    exact href
  let F (σ : Cube → Bool) := interfacePerturbedContactFaces U x σ
  let F' (σ : Cube → Bool) := interfacePerturbedContactFaces U y σ
  have fref : F' (auxiliaryReference (U.sectorEquiv y)) =
      (F (auxiliaryReference (U.sectorEquiv x))).map e.toEmbedding := by
    have hfin : (auxiliaryInterfacePlaquettes (U.sectorEquiv y)
        (physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv x)))).Finite := by
      rw [hr]
      exact auxiliaryReference_plaquettes_finite _
    have h := auxiliaryLiftFirst_contactFaces_translate U x y hp u _
      (auxiliaryReference_plaquettes_finite _) hfin
    rw [hr] at h
    exact h
  have fblock (B : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv x)) :
      F' (E B).val.history.interface = (F B.val.history.interface).map e.toEmbedding := by
    have hfin : (auxiliaryInterfacePlaquettes (U.sectorEquiv y)
        (physicalInterfaceCubeTranslate u B.val.history.interface)).Finite := by
      rw [← hs B]
      exact auxiliaryHistory_plaquettes_finite U y (E B).val activeY
    have h := auxiliaryLiftFirst_contactFaces_translate U x y hp u _
      (auxiliaryHistory_plaquettes_finite U x B.val activeX) hfin
    rw [hs B]
    exact h
  have map_mem (A : Finset (U.family.Plaquette (some x))) (p : U.family.Plaquette (some x)) :
      e p ∈ A.map e.toEmbedding ↔ p ∈ A := by
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have readRef (p : U.family.Plaquette (some x)) :
      e p ∈ F' (auxiliaryReference (U.sectorEquiv y)) ↔
        p ∈ F (auxiliaryReference (U.sectorEquiv x)) :=
    fref ▸ map_mem _ _
  have readBlock (B : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv x))
      (p : U.family.Plaquette (some x)) :
      e p ∈ auxiliaryLiftFirstNormalizedBlockChange U y (E B) ↔
        p ∈ auxiliaryLiftFirstNormalizedBlockChange U x B := by
    change e p ∈ F' (E B).val.history.interface ∆ F' (auxiliaryReference (U.sectorEquiv y)) ↔
      p ∈ F B.val.history.interface ∆ F (auxiliaryReference (U.sectorEquiv x))
    simp only [Finset.mem_symmDiff, fblock B, fref, map_mem]
  have readUnion (J : Finset (AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv x)))
      (p : U.family.Plaquette (some x)) :
      e p ∈ (J.map E.toEmbedding).biUnion (auxiliaryLiftFirstNormalizedBlockChange U y) ↔
        p ∈ J.biUnion (auxiliaryLiftFirstNormalizedBlockChange U x) := by
    constructor
    · intro h
      obtain ⟨B', hB', hp'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hB'
      exact Finset.mem_biUnion.mpr ⟨B, hB, (readBlock B p).mp hp'⟩
    · intro h
      obtain ⟨B, hB, hp'⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨E B, Finset.mem_map_of_mem _ hB, (readBlock B p).mpr hp'⟩
  have readCarrier (l : U.family.Label (some x)) (p : U.family.Plaquette (some x)) :
      e p ∈ U.family.carrier (some y) (L l) ↔ p ∈ U.family.carrier (some x) l := by
    rw [hcarrier l (e p)]
    have step (q : U.family.Plaquette (some x)) :
        interfacePlaquetteTranslate U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
          (some y) (-v) (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
            U.auxiliaryPlaquetteEquiv x y hp q) = e q := by
      rw [← heq]
      exact (auxiliaryLiftFirst_contactFaceShift_apply U x y hp u q).symm
    constructor
    · rintro ⟨q, hq, heq⟩
      simpa only [e.injective (heq.trans (step q))] using hq
    · intro hq
      exact ⟨p, hq, (step p).symm⟩
  have read (l : U.family.Label (some x)) (J : Finset (AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv x))) :
      auxiliaryLiftFirstNormalizedContact U y (L l) (J.map E.toEmbedding) =
        auxiliaryLiftFirstNormalizedContact U x l J := by
    unfold auxiliaryLiftFirstNormalizedContact
    apply if_congr ?_ rfl rfl
    refine e.surjective.exists.trans (exists_congr fun p => and_congr ?_ (readCarrier l p))
    rw [Finset.mem_symmDiff, Finset.mem_symmDiff]
    have refRead := readRef p
    change (e p ∈ interfacePerturbedContactFaces U y (auxiliaryReference (U.sectorEquiv y)) ↔
      p ∈ interfacePerturbedContactFaces U x (auxiliaryReference (U.sectorEquiv x))) at refRead
    simp only [refRead, readUnion]
  refine ⟨u, hu, E, L, hs, read, ?_⟩
  intro β l J
  have hcoeff : interfacePerturbedMobiusCoefficient
      (auxiliaryLiftFirstNormalizedContact U y (L l)) (J.map E.toEmbedding) =
      interfacePerturbedMobiusCoefficient (auxiliaryLiftFirstNormalizedContact U x l) J :=
    (mobius_map E.toEmbedding J (auxiliaryLiftFirstNormalizedContact U y (L l))).trans
      (congrArg (fun f => interfacePerturbedMobiusCoefficient f J) (funext (read l)))
  exact congrArg₂ (fun (w : ℝ) (k : ℤ) => w * (k : ℝ)) ((hactivity l).2 β) hcoeff

end
end TiltedIsing.Impl.RG

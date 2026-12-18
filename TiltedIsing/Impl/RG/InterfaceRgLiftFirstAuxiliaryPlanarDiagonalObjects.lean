-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDiagonalSlots
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDiagonalMarks
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarObjectEquiv
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryContactTrace

/-! # Planar marked occurrences under a diagonal change of lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising.ContourTransferRegion TiltedIsing.Impl.Tetris TiltedIsing.Impl.Ising TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem planarMobius_map {A B : Type} (e : A ↪ B) (J : Finset A) (f : Finset B → ℤ) :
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

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (T : Finset (HexVertex × HexVertex))
variable (φ ψ : PlanarFootprintReference)
local notation "G" => auxiliaryLiftFirstPlanarWindowGas U φ T
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U ψ T

private theorem planarContact_map_of_shift
    {T' : Finset (HexVertex × HexVertex)}
    (e : (G 0).Comp ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T' 0).Comp) (v : Cube)
    (ref : ∀ c, ψ.spin c = φ.spin (c + v))
    (stage : ∀ B c, (e B).val.val.interface.val c = B.val.val.interface.val (c + v))
    (x : AuxiliaryLiftFirstPlanarWindowLabel U T) (y : AuxiliaryLiftFirstPlanarWindowLabel U T')
    (carrier : U.liftedCarrier none y.val = interfaceTranslateBond (-v) '' U.liftedCarrier none x.val)
    (J : Finset (G 0).Comp) :
    auxiliaryLiftFirstPlanarNormalizedContact U y.val ψ.spin
          (fun B : (auxiliaryLiftFirstPlanarWindowGas U ψ T' 0).Comp => B.val.val.interface.val) (J.map e.toEmbedding) =
      auxiliaryLiftFirstPlanarNormalizedContact U x.val φ.spin
          (fun B : (G 0).Comp => B.val.val.interface.val) J := by
  have read (σ τ : Cube → Bool) (h : ∀ c, τ c = σ (c + v)) (q : Bond) :
      IsReferencePlaquette τ (interfaceTranslateBond (-v) q) ↔ IsReferencePlaquette σ q := by
    simp only [IsReferencePlaquette, interfaceTranslateBond, h, neg_add_cancel_right]
    rw [add_right_comm q.1 (-v), neg_add_cancel_right]
  unfold auxiliaryLiftFirstPlanarNormalizedContact
  apply if_congr ?_ rfl rfl
  rw [carrier]
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  have h := And.intro (read _ _ ref q) (fun B => read _ _ (stage B) q)
  have change_eq :
      (∃ B ∈ J.map e.toEmbedding,
        Xor (IsReferencePlaquette B.val.val.interface.val (interfaceTranslateBond (-v) q))
          (IsReferencePlaquette ψ.spin (interfaceTranslateBond (-v) q))) ↔
      ∃ B ∈ J, Xor (IsReferencePlaquette B.val.val.interface.val q) (IsReferencePlaquette φ.spin q) := by
    constructor
    · rintro ⟨B, hB, hb⟩
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      change Xor (IsReferencePlaquette (e A).val.val.interface.val (interfaceTranslateBond (-v) q))
        (IsReferencePlaquette ψ.spin (interfaceTranslateBond (-v) q)) at hb
      exact ⟨A, hA, by rwa [h.2 A, h.1] at hb⟩
    · rintro ⟨B, hB, hb⟩
      exact ⟨e B, Finset.mem_map_of_mem _ hB, by rwa [h.1, h.2 B]⟩
  rw [change_eq, h.1]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- Under a diagonal shift of a finite tile patch, the actual block, reference
-- incidence and interaction decoration carriers transport bijectively.
-- The required block sets, exact tile footprints and multiplicity-weighted
-- activities are preserved for every weight temperature.
theorem auxiliaryLiftFirst_planarWindowGas_objects_diagonalShift
    (k : ℤ) :
    let ψ := latticeShiftReference (k, k, k) φ
    ∃ e : (G 0).Comp ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T 0).Comp,
      (∀ B L, ∃ E :
        (Σ o : AuxiliaryLiftFirstPlanarOwner B.val.val,
          AuxiliaryLiftFirstPlanarOwnerLongSlots B.val.val o L) ≃
        (Σ o : AuxiliaryLiftFirstPlanarOwner (e B).val.val,
          AuxiliaryLiftFirstPlanarOwnerLongSlots (e B).val.val o L),
        ∀ j, (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot (e B).val.val (E j).1 (E j).2.val =
        (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot B.val.val j.1 j.2.val) ∧
      ∃ ℓ : (G 0).Lab ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T 0).Lab,
        ∃ d : ∀ m, (G 0).Mk m ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T 0).Mk (ℓ m),
          (∀ m k, (auxiliaryLiftFirstPlanarWindowGas U ψ T 0).req (ℓ m) (d m k) = ((G 0).req m k).map e.toEmbedding) ∧
          ∀ t, let E : (G t).Obj ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
            (∀ o, (auxiliaryLiftFirstPlanarWindowGas U ψ T t).foot (E o) = (G t).foot o) ∧
            (∀ o l, (auxiliaryLiftFirstPlanarWindowGas U ψ T t).objWeight (E o) l = (G t).objWeight o l) ∧
            ∀ o, auxiliaryLiftFirstPlanarObjectCost U ψ T (E o) =
              auxiliaryLiftFirstPlanarObjectCost U φ T o := by
  intro ψ
  let Gas := auxiliaryLiftFirstPlanarWindowGas U ψ T
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarWindowBlock_equiv_diagonalShift φ T k
  obtain ⟨r, hr⟩ := auxiliaryLiftFirst_planarReferenceMarkEquiv_diagonalShift U φ T k
  obtain ⟨a, ha⟩ := auxiliaryLiftFirst_planarWindowLabelEquiv_diagonalShift U T (-k)
  have hb (B : (G 0).Comp) :
      auxiliaryLiftFirstPlanarBlockFootprint ψ T (e B) =
        auxiliaryLiftFirstPlanarBlockFootprint φ T B := (he B).2.2
  have hs (B : (G 0).Comp) :
      ((e B).val.val : InterfaceFinitePlanarHistory ψ) = B.val.val.shift (k, k, k) := (he B).1
  let ℓ : (G 0).Lab ≃ (Gas 0).Lab := r.sumCongr a
  have footprint (x : AuxiliaryLiftFirstPlanarWindowLabel U T) :
      auxiliaryLiftFirstPlanarMarkFootprint U ψ T (.inr (a x)) =
        auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inr x) := by
    change T.filter (fun p => p.1 ∈ U.projectedCarrier none (a x).val ∨
      p.2 ∈ U.projectedCarrier none (a x).val) =
      T.filter (fun p => p.1 ∈ U.projectedCarrier none x.val ∨
        p.2 ∈ U.projectedCarrier none x.val)
    rw [(ha x).2.2.1]
  have decorated (x : AuxiliaryLiftFirstPlanarWindowLabel U T) (J : Finset (G 0).Comp) :
      (J.Nonempty ∧ ∀ B ∈ J, ¬ Disjoint ((G 0).cf B) ((G 0).lf (.inr x))) ↔
      ((e.finsetCongr J).Nonempty ∧
        ∀ B ∈ e.finsetCongr J, ¬ Disjoint ((Gas 0).cf B) ((Gas 0).lf (.inr (a x)))) := by
    rw [Equiv.finsetCongr_apply, Finset.map_nonempty]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h B hm
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hm
      change ¬ Disjoint (auxiliaryLiftFirstPlanarBlockFootprint ψ T (e A))
        (auxiliaryLiftFirstPlanarMarkFootprint U ψ T (.inr (a x)))
      rw [hb A, footprint x]
      exact h A hA
    · intro h A hm
      have hh := h (e A) (Finset.mem_map_of_mem _ hm)
      change ¬ Disjoint (auxiliaryLiftFirstPlanarBlockFootprint ψ T (e A))
        (auxiliaryLiftFirstPlanarMarkFootprint U ψ T (.inr (a x))) at hh
      rw [hb A, footprint x] at hh
      exact hh
  let d (m : (G 0).Lab) : (G 0).Mk m ≃ (Gas 0).Mk (ℓ m) :=
    match m with
    | .inl _ => Equiv.refl _
    | .inr x => e.finsetCongr.subtypeEquiv (decorated x)
  have req (m : (G 0).Lab) (k : (G 0).Mk m) :
      (Gas 0).req (ℓ m) (d m k) = ((G 0).req m k).map e.toEmbedding := by
    cases m
    · exact (Finset.map_empty _).symm
    · rfl
  refine ⟨e, ?_, ℓ, d, req, ?_⟩
  · intro B L
    have hslots := auxiliaryLiftFirst_planarOwnerLongSlots_equiv_diagonalShift B.val.val k L
    change ∃ S :
      (Σ o : AuxiliaryLiftFirstPlanarOwner B.val.val, AuxiliaryLiftFirstPlanarOwnerLongSlots B.val.val o L) ≃
      (Σ o : AuxiliaryLiftFirstPlanarOwner ((e B).val.val : InterfaceFinitePlanarHistory ψ),
        AuxiliaryLiftFirstPlanarOwnerLongSlots (e B).val.val o L),
      ∀ j, (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
        auxiliaryLiftFirstPlanarRetainedSlot (e B).val.val (S j).1 (S j).2.val =
      (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
        auxiliaryLiftFirstPlanarRetainedSlot B.val.val j.1 j.2.val
    rw [hs B]
    exact hslots
  intro t E
  refine ⟨?_, ?_, ?_⟩
  · rintro (B | ⟨m | x, mdec⟩)
    · exact (he B).2.2
    · exact (hr m).2.1
    · exact footprint x
  · rintro (B | ⟨m | x, mdec⟩) l
    · change Real.exp (-t * ((e B).val.val.excess : ℝ)) ^ l =
        Real.exp (-t * (B.val.val.excess : ℝ)) ^ l
      rw [(he B).2.1]
    · cases mdec
      exact congrArg (fun w : ℝ => w ^ l / (l.factorial : ℝ)) ((hr m).2.2 t)
    · let f := auxiliaryLiftFirstPlanarNormalizedContact U (a x).val ψ.spin
        (fun B : (Gas 0).Comp => B.val.val.interface.val)
      let g := auxiliaryLiftFirstPlanarNormalizedContact U x.val φ.spin
        (fun B : (G 0).Comp => B.val.val.interface.val)
      let J : Finset (G 0).Comp := mdec.val
      have hcontact : (fun K : Finset (G 0).Comp => f (K.map e.toEmbedding)) = g :=
        funext (planarContact_map_of_shift U T φ ψ e (k,k,k) (fun _ => rfl)
          (fun B c => congrArg (fun Q : InterfaceFinitePlanarHistory ψ => Q.interface.val c) (hs B))
          x (a x) (ha x).2.1)
      have h := (planarMobius_map e.toEmbedding J f).trans
        (congrArg (fun w => interfacePerturbedMobiusCoefficient w J) hcontact)
      change (contactActivity U.family t none (a x).val * ↑(interfacePerturbedMobiusCoefficient
        f (J.map e.toEmbedding))) ^ l / (l.factorial : ℝ) =
        (contactActivity U.family t none x.val * ↑(interfacePerturbedMobiusCoefficient
          g J)) ^ l / (l.factorial : ℝ)
      rw [(ha x).2.2.2.2 t]
      exact congrArg (fun z : ℤ =>
        (contactActivity U.family t none x.val * (z : ℝ)) ^ l / (l.factorial : ℝ)) h
  · rintro (B | ⟨m | x, mdec⟩)
    · change ((e B).val.val.excess : ℝ) = (B.val.val.excess : ℝ)
      exact congrArg (fun z : ℤ => (z : ℝ)) (he B).2.1
    · change (U.family.mass none (r m).1.val : ℝ) = (U.family.mass none m.1.val : ℝ)
      rw [(hr m).1, U.translation.mass_shift]
    · change (U.family.mass none (a x).val : ℝ) = (U.family.mass none x.val : ℝ)
      rw [(ha x).2.2.2.1]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- Under an arbitrary translation of a finite tile patch, the actual block, reference
-- incidence and interaction decoration carriers transport bijectively.
-- Required block sets and exact footprints translate, and activities
-- retain their occurrence factorials and values at every temperature.
theorem auxiliaryLiftFirst_planarWindowGas_objects_translate
    (v : Cube) :
    let ψ := latticeShiftReference v φ
    let T' := translatedPattern (-diagProj v) T
    ∃ e : (G 0).Comp ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T' 0).Comp,
      (∀ B L, ∃ E :
        (Σ o : AuxiliaryLiftFirstPlanarOwner B.val.val,
          AuxiliaryLiftFirstPlanarOwnerLongSlots B.val.val o L) ≃
        (Σ o : AuxiliaryLiftFirstPlanarOwner (e B).val.val,
          AuxiliaryLiftFirstPlanarOwnerLongSlots (e B).val.val o L),
        ∀ j, (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot (e B).val.val (E j).1 (E j).2.val =
        translatedEdge (-diagProj v) '' ((fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot B.val.val j.1 j.2.val)) ∧
      ∃ ℓ : (G 0).Lab ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T' 0).Lab,
        ∃ d : ∀ m, (G 0).Mk m ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T' 0).Mk (ℓ m),
          (∀ m k, (auxiliaryLiftFirstPlanarWindowGas U ψ T' 0).req (ℓ m) (d m k) = ((G 0).req m k).map e.toEmbedding) ∧
          ∀ t, let E : (G t).Obj ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
            (∀ o, (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).foot (E o) = translatedPattern (-diagProj v) ((G t).foot o)) ∧
            (∀ o l, (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).objWeight (E o) l = (G t).objWeight o l) ∧
            ∀ o, auxiliaryLiftFirstPlanarObjectCost U ψ T' (E o) =
              auxiliaryLiftFirstPlanarObjectCost U φ T o := by
  intro ψ T'
  let Gas := auxiliaryLiftFirstPlanarWindowGas U ψ T'
  have disjoint_translation (A B : Finset (HexVertex × HexVertex)) :
      Disjoint (translatedPattern (-diagProj v) A) (translatedPattern (-diagProj v) B) ↔
        Disjoint A B :=
    Finset.disjoint_map (edgeTranslationEquiv (-diagProj v)).toEmbedding
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarWindowBlock_equiv_translate φ T v
  obtain ⟨r, hr⟩ := auxiliaryLiftFirst_planarReferenceMarkEquiv_translate U φ T v
  obtain ⟨a, ha⟩ := auxiliaryLiftFirst_planarWindowLabelEquiv_translate U T v
  have hb (B : (G 0).Comp) :
      auxiliaryLiftFirstPlanarBlockFootprint ψ T' (e B) =
        translatedPattern (-diagProj v) (auxiliaryLiftFirstPlanarBlockFootprint φ T B) := (he B).2.2
  have hs (B : (G 0).Comp) :
      ((e B).val.val : InterfaceFinitePlanarHistory ψ) = B.val.val.shift v := (he B).1
  let ℓ : (G 0).Lab ≃ (Gas 0).Lab := r.sumCongr a
  have footprint (x : AuxiliaryLiftFirstPlanarWindowLabel U T) :
      auxiliaryLiftFirstPlanarMarkFootprint U ψ T' (.inr (a x)) =
        translatedPattern (-diagProj v) (auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inr x)) :=
    auxiliaryLiftFirst_planarMarkFootprint_translate U φ T v (.inr x) (.inr (a x)) (ha x).1
  have decorated (x : AuxiliaryLiftFirstPlanarWindowLabel U T) (J : Finset (G 0).Comp) :
      (J.Nonempty ∧ ∀ B ∈ J, ¬ Disjoint ((G 0).cf B) ((G 0).lf (.inr x))) ↔
      ((e.finsetCongr J).Nonempty ∧
        ∀ B ∈ e.finsetCongr J, ¬ Disjoint ((Gas 0).cf B) ((Gas 0).lf (.inr (a x)))) := by
    rw [Equiv.finsetCongr_apply, Finset.map_nonempty]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h B hm
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hm
      change ¬ Disjoint (auxiliaryLiftFirstPlanarBlockFootprint ψ T' (e A))
        (auxiliaryLiftFirstPlanarMarkFootprint U ψ T' (.inr (a x)))
      rw [hb A, footprint x, disjoint_translation]
      exact h A hA
    · intro h A hm
      have hh := h (e A) (Finset.mem_map_of_mem _ hm)
      change ¬ Disjoint (auxiliaryLiftFirstPlanarBlockFootprint ψ T' (e A))
        (auxiliaryLiftFirstPlanarMarkFootprint U ψ T' (.inr (a x))) at hh
      rw [hb A, footprint x, disjoint_translation] at hh
      exact hh
  let d (m : (G 0).Lab) : (G 0).Mk m ≃ (Gas 0).Mk (ℓ m) :=
    match m with
    | .inl _ => Equiv.refl _
    | .inr x => e.finsetCongr.subtypeEquiv (decorated x)
  have req (m : (G 0).Lab) (k : (G 0).Mk m) :
      (Gas 0).req (ℓ m) (d m k) = ((G 0).req m k).map e.toEmbedding := by
    cases m
    · exact (Finset.map_empty _).symm
    · rfl
  refine ⟨e, ?_, ℓ, d, req, ?_⟩
  · intro B L
    have hslots := auxiliaryLiftFirst_planarOwnerLongSlots_equiv_translate B.val.val v L
    change ∃ S :
      (Σ o : AuxiliaryLiftFirstPlanarOwner B.val.val, AuxiliaryLiftFirstPlanarOwnerLongSlots B.val.val o L) ≃
      (Σ o : AuxiliaryLiftFirstPlanarOwner ((e B).val.val : InterfaceFinitePlanarHistory ψ),
        AuxiliaryLiftFirstPlanarOwnerLongSlots (e B).val.val o L),
      ∀ j, (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
        auxiliaryLiftFirstPlanarRetainedSlot (e B).val.val (S j).1 (S j).2.val =
      translatedEdge (-diagProj v) '' ((fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
        auxiliaryLiftFirstPlanarRetainedSlot B.val.val j.1 j.2.val)
    rw [hs B]
    exact ⟨hslots.choose, fun j => (hslots.choose_spec j).2⟩
  intro t E
  refine ⟨?_, ?_, ?_⟩
  · rintro (B | ⟨m | x, mdec⟩)
    · exact (he B).2.2
    · exact (hr m).2.1
    · exact footprint x
  · rintro (B | ⟨m | x, mdec⟩) l
    · change Real.exp (-t * ((e B).val.val.excess : ℝ)) ^ l =
        Real.exp (-t * (B.val.val.excess : ℝ)) ^ l
      rw [(he B).2.1]
    · cases mdec
      exact congrArg (fun w : ℝ => w ^ l / (l.factorial : ℝ)) ((hr m).2.2 t)
    · let f := auxiliaryLiftFirstPlanarNormalizedContact U (a x).val ψ.spin
        (fun B : (Gas 0).Comp => B.val.val.interface.val)
      let g := auxiliaryLiftFirstPlanarNormalizedContact U x.val φ.spin
        (fun B : (G 0).Comp => B.val.val.interface.val)
      let J : Finset (G 0).Comp := mdec.val
      have hcontact : (fun K : Finset (G 0).Comp => f (K.map e.toEmbedding)) = g :=
        funext (planarContact_map_of_shift U T φ ψ e v (fun _ => rfl)
          (fun B c => congrArg (fun Q : InterfaceFinitePlanarHistory ψ => Q.interface.val c) (hs B))
          x (a x) (ha x).2.1)
      have h := (planarMobius_map e.toEmbedding J f).trans
        (congrArg (fun w => interfacePerturbedMobiusCoefficient w J) hcontact)
      change (contactActivity U.family t none (a x).val * ↑(interfacePerturbedMobiusCoefficient
        f (J.map e.toEmbedding))) ^ l / (l.factorial : ℝ) =
        (contactActivity U.family t none x.val * ↑(interfacePerturbedMobiusCoefficient
          g J)) ^ l / (l.factorial : ℝ)
      rw [(ha x).2.2.2.2 t]
      exact congrArg (fun z : ℤ =>
        (contactActivity U.family t none x.val * (z : ℝ)) ^ l / (l.factorial : ℝ)) h
  · rintro (B | ⟨m | x, mdec⟩)
    · change ((e B).val.val.excess : ℝ) = (B.val.val.excess : ℝ)
      exact congrArg (fun z : ℤ => (z : ℝ)) (he B).2.1
    · change (U.family.mass none (r m).1.val : ℝ) = (U.family.mass none m.1.val : ℝ)
      rw [(hr m).1, U.translation.mass_shift]
    · change (U.family.mass none (a x).val : ℝ) = (U.family.mass none x.val : ℝ)
      rw [(ha x).2.2.2.1]

end
end TiltedIsing.Impl.RG

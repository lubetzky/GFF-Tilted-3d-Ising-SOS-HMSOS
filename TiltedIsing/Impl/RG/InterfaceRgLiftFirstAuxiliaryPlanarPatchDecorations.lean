-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchBlockEquiv
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchMarks
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarObjectEquiv
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryContactTrace

/-! # Planar marked occurrences on an aligned reference patch -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising.ContourTransferRegion TiltedIsing.Impl.Tetris TiltedIsing.Impl.Ising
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

private theorem planarContact_map_of_stage_agreement
    (e : (G 0).Comp ≃ (H 0).Comp)
    (ref : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c)
    (stage : ∀ B c, MeetsW (triangleSupport T : Set HexVertex) c →
      (e B).val.val.interface.val c = B.val.val.interface.val c)
    (x : AuxiliaryLiftFirstPlanarWindowLabel U T) (J : Finset (G 0).Comp) :
    auxiliaryLiftFirstPlanarNormalizedContact U x.val ψ.spin
          (fun B : (H 0).Comp => B.val.val.interface.val) (J.map e.toEmbedding) =
      auxiliaryLiftFirstPlanarNormalizedContact U x.val φ.spin
          (fun B : (G 0).Comp => B.val.val.interface.val) J := by
  have read {q : Bond} (hq : q ∈ U.liftedCarrier none x.val) :
      (IsReferencePlaquette ψ.spin q ↔ IsReferencePlaquette φ.spin q) ∧
        ∀ B : (G 0).Comp, IsReferencePlaquette (e B).val.val.interface.val q ↔
          IsReferencePlaquette B.val.val.interface.val q := by
    have hq' : IsWBond (triangleSupport T : Set HexVertex) q := by
      obtain ⟨p, hp, rfl⟩ := hq
      exact fun v hv => x.property ⟨p, hp, hv⟩
    obtain ⟨hl, hr⟩ := meetsW_of_face hq'
    refine ⟨?_, fun B => ?_⟩
    · unfold IsReferencePlaquette
      rw [ref _ hl, ref _ hr]
    · unfold IsReferencePlaquette
      rw [stage B _ hl, stage B _ hr]
  unfold auxiliaryLiftFirstPlanarNormalizedContact
  apply if_congr ?_ rfl rfl
  refine exists_congr fun q => and_congr_right fun hq => ?_
  have h := read hq
  have change_eq :
      (∃ B ∈ J.map e.toEmbedding,
        Xor (IsReferencePlaquette B.val.val.interface.val q) (IsReferencePlaquette ψ.spin q)) ↔
      ∃ B ∈ J, Xor (IsReferencePlaquette B.val.val.interface.val q) (IsReferencePlaquette φ.spin q) := by
    constructor
    · rintro ⟨B, hB, hb⟩
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      change Xor (IsReferencePlaquette (e A).val.val.interface.val q) (IsReferencePlaquette ψ.spin q) at hb
      exact ⟨A, hA, by rwa [h.2 A, h.1] at hb⟩
    · rintro ⟨B, hB, hb⟩
      exact ⟨e B, Finset.mem_map_of_mem _ hB, by rwa [h.1, h.2 B]⟩
  dsimp only
  rw [change_eq, h.1]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- After aligning a shared finite tile patch, the actual block, reference
-- incidence and interaction decoration carriers transport bijectively.
-- The required block sets, exact tile footprints and multiplicity-weighted
-- activities are preserved for every weight temperature.
theorem auxiliaryLiftFirst_planarWindowGas_objects_of_patch_agreement
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c) :
    ∃ e : (G 0).Comp ≃ (H 0).Comp,
      (∀ B, ∃ E : AuxiliaryLiftFirstPlanarOwner B.val.val ≃ AuxiliaryLiftFirstPlanarOwner (e B).val.val,
        ∀ d j, auxiliaryLiftFirstPlanarRetainedSlot (e B).val.val (E d) j =
          auxiliaryLiftFirstPlanarRetainedSlot B.val.val d j) ∧
      ∃ ℓ : (G 0).Lab ≃ (H 0).Lab,
        ∃ d : ∀ m, (G 0).Mk m ≃ (H 0).Mk (ℓ m),
          (∀ m k, (H 0).req (ℓ m) (d m k) = ((G 0).req m k).map e.toEmbedding) ∧
          ∀ t, let E : (G t).Obj ≃ (H t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
            (∀ o, (H t).foot (E o) = (G t).foot o) ∧
            (∀ o l, (H t).objWeight (E o) l = (G t).objWeight o l) ∧
            ∀ o, auxiliaryLiftFirstPlanarObjectCost U ψ T (E o) =
              auxiliaryLiftFirstPlanarObjectCost U φ T o := by
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarWindowBlock_equiv_of_patch_agreement T φ ψ hφ hψ agree
  obtain ⟨r, hr⟩ := auxiliaryLiftFirst_planarReferenceMarkEquiv_of_patch_agreement U φ ψ T agree
  let ℓ : (G 0).Lab ≃ (H 0).Lab := r.sumCongr (Equiv.refl _)
  have footprint (x : AuxiliaryLiftFirstPlanarWindowLabel U T) :
      auxiliaryLiftFirstPlanarMarkFootprint U ψ T (.inr x) =
        auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inr x) := rfl
  have decorated (x : AuxiliaryLiftFirstPlanarWindowLabel U T) (J : Finset (G 0).Comp) :
      (J.Nonempty ∧ ∀ B ∈ J, ¬ Disjoint ((G 0).cf B) ((G 0).lf (.inr x))) ↔
      ((e.finsetCongr J).Nonempty ∧
        ∀ B ∈ e.finsetCongr J, ¬ Disjoint ((H 0).cf B) ((H 0).lf (.inr x))) := by
    rw [Equiv.finsetCongr_apply, Finset.map_nonempty]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h B hm
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hm
      change ¬ Disjoint (auxiliaryLiftFirstPlanarBlockFootprint ψ T (e A))
        (auxiliaryLiftFirstPlanarMarkFootprint U ψ T (.inr x))
      rw [(he A).2.1, footprint x]
      exact h A hA
    · intro h A hm
      have hh := h (e A) (Finset.mem_map_of_mem _ hm)
      change ¬ Disjoint (auxiliaryLiftFirstPlanarBlockFootprint ψ T (e A))
        (auxiliaryLiftFirstPlanarMarkFootprint U ψ T (.inr x)) at hh
      rw [(he A).2.1, footprint x] at hh
      exact hh
  let d (m : (G 0).Lab) : (G 0).Mk m ≃ (H 0).Mk (ℓ m) :=
    match m with
    | .inl _ => Equiv.refl _
    | .inr x => e.finsetCongr.subtypeEquiv (decorated x)
  have req (m : (G 0).Lab) (k : (G 0).Mk m) :
      (H 0).req (ℓ m) (d m k) = ((G 0).req m k).map e.toEmbedding := by
    cases m
    · exact (Finset.map_empty _).symm
    · rfl
  refine ⟨e, fun B => (he B).2.2.2, ℓ, d, req, ?_⟩
  intro t E
  refine ⟨?_, ?_, ?_⟩
  · rintro (B | ⟨m | x, k⟩)
    · exact (he B).2.1
    · exact (hr m).2.2.1
    · rfl
  · rintro (B | ⟨m | x, k⟩) l
    · change Real.exp (-t * ((e B).val.val.excess : ℝ)) ^ l =
        Real.exp (-t * (B.val.val.excess : ℝ)) ^ l
      rw [(he B).1]
    · cases k
      exact congrArg (fun w : ℝ => w ^ l / (l.factorial : ℝ)) ((hr m).2.2.2 t)
    · let f := auxiliaryLiftFirstPlanarNormalizedContact U x.val ψ.spin
        (fun B : (H 0).Comp => B.val.val.interface.val)
      let g := auxiliaryLiftFirstPlanarNormalizedContact U x.val φ.spin
        (fun B : (G 0).Comp => B.val.val.interface.val)
      let J : Finset (G 0).Comp := k.val
      have hcontact : (fun K : Finset (G 0).Comp => f (K.map e.toEmbedding)) = g :=
        funext (planarContact_map_of_stage_agreement U T φ ψ e agree
          (fun B c hc => ((he B).2.2.1 c hc).2.2) x)
      have h := (planarMobius_map e.toEmbedding J f).trans
        (congrArg (fun w => interfacePerturbedMobiusCoefficient w J) hcontact)
      change (contactActivity U.family t none x.val * ↑(interfacePerturbedMobiusCoefficient
        f (J.map e.toEmbedding))) ^ l / (l.factorial : ℝ) =
        (contactActivity U.family t none x.val * ↑(interfacePerturbedMobiusCoefficient
          g J)) ^ l / (l.factorial : ℝ)
      exact congrArg (fun z : ℤ =>
        (contactActivity U.family t none x.val * (z : ℝ)) ^ l / (l.factorial : ℝ)) h
  · rintro (B | ⟨m | x, k⟩)
    · change ((e B).val.val.excess : ℝ) = (B.val.val.excess : ℝ)
      exact congrArg (fun z : ℤ => (z : ℝ)) (he B).1
    · exact congrArg
        (fun z : AuxiliaryLiftFirstPlanarWindowLabel U T => (U.family.mass none z.val : ℝ))
        (hr m).1
    · rfl

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarFinalGroups
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarFrozen

/-! # The exact planar summands in a frozen vertical sector -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U φ T

private theorem frozenPlanarRawPattern (t : ℝ) (g : (H t).Config) :
    (H t).pattern g ⊆ T := by
  intro e he
  simp only [GasData.pattern, Finset.mem_biUnion] at he
  obtain ⟨x, _, hx⟩ := he
  cases x with
  | inl x => exact (Finset.filter_subset _ _) hx
  | inr x => exact (Finset.filter_subset _ _) hx

private theorem frozenPlanarEnlargement (hempty : IsEmpty (H 0).Comp)
    (t β : ℝ) (L : ℕ) (R : ℝ) (g : (H t).Config) :
    auxiliaryLiftFirstPlanarEnlargement U φ T t β L R g = ((H t).pattern g : Set _) := by
  letI : IsEmpty (AuxiliaryLiftFirstPlanarLongSlots U T t g L) :=
    ⟨fun j => hempty.false j.1.val⟩
  unfold auxiliaryLiftFirstPlanarEnlargement
  split
  · rfl
  · simp [auxiliaryLiftFirstPlanarRetainedEnlargement]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- On the embedded sheet of a vertically frozen matching, an exact
-- one-group planar summand consists of one raw group, and the support
-- of that group consists entirely of reference mark occurrences.
theorem auxiliaryLiftFirst_planarFinalGroups_referenceOnly_of_vertical_count_zero
    {S : InterfaceMatchingSector} (h₃ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (root : P.liftSupport)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (t β : ℝ) (L : ℕ) (R : ℝ) (F : AuxiliaryLiftFirstPlanarSummand U φ T t β L R) :
    ∃ g : AuxiliaryLiftFirstPlanarEnlargedAtom U φ T t β L R,
      F.val = {g} ∧ (H t).pattern g.val.val = T ∧
      ∀ o ∈ g.val.val.support, ∃ m : AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T,
        o = .inr ⟨.inl m, PUnit.unit⟩ := by
  have noBlock : IsEmpty (H 0).Comp := by
    have h := auxiliaryLiftFirst_planarNormalizedBlock_empty_of_vertical_count_zero h₃ P root hφ
    exact ⟨fun b => h.false ⟨b.val, fun C => hT ▸ b.property C⟩⟩
  let A := AuxiliaryLiftFirstPlanarEnlargedAtom U φ T t β L R
  let win := auxiliaryLiftFirstPlanarEnlargedAtomTiles U φ T t β L R
  let base (g : A) := (H t).pattern g.val.val
  have eq (g : A) : win g = base g := by
    ext x
    change x ∈ T.filter (· ∈ auxiliaryLiftFirstPlanarEnlargement U φ T t β L R g.val.val) ↔ x ∈ base g
    rw [Finset.mem_filter, frozenPlanarEnlargement U φ T noBlock t β L R g.val.val]
    exact ⟨And.right, fun hx => ⟨frozenPlanarRawPattern U φ T t _ hx, hx⟩⟩
  let graph := (overlapGraph win).induce (F.val : Set A)
  have hbot : graph = ⊥ := by
    ext a b
    change (a.val ≠ b.val ∧ ¬ Disjoint (win a.val) (win b.val)) ↔ False
    refine ⟨fun h => h.2 ?_, False.elim⟩
    rw [eq, eq]
    exact F.property.1.2.1 a.property b.property h.1
  have hsub : Subsingleton ↥(F.val : Set A) :=
    (SimpleGraph.connected_bot_iff.mp (hbot ▸ F.property.1.2.2)).1
  obtain ⟨g, hg⟩ := F.property.1.1
  have hF : F.val = {g} := by
    ext b
    rw [Finset.mem_singleton]
    exact ⟨fun hb => congrArg (fun q : ↥(F.val : Set A) => q.val) (hsub.elim ⟨b, hb⟩ ⟨g, hg⟩),
      fun he => he.symm ▸ hg⟩
  have hfull := F.property.2
  change Sos.EnlargedGas.mixedFamilyPattern win F.val = T at hfull
  rw [hF, Sos.EnlargedGas.mixedFamilyPattern, Finset.singleton_biUnion, eq] at hfull
  refine ⟨g, hF, hfull, ?_⟩
  rintro (x | ⟨m | x, k⟩) _
  · exact (noBlock.false x).elim
  · cases k
    exact ⟨m, rfl⟩
  · obtain ⟨x, _⟩ := k.property.1
    exact (noBlock.false x).elim

/-- The actual planar reference-mark occurrence, with its incident site. -/
def auxiliaryLiftFirstPlanarReferenceMarkEmbedding :
    AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T ↪ (H 0).Obj where
  toFun m := .inr ⟨.inl m, PUnit.unit⟩
  inj' := fun _ _ h => Sum.inl.inj (congrArg Sigma.fst (Sum.inr.inj h))

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]).
-- On the embedded lift of a vertically frozen matching, the exact
-- final-group terms are in weighted bijection with single connected
-- reference-mark configurations of the exact raw pattern.
theorem auxiliaryLiftFirst_planarFrozenSummand_equiv_referenceMarks
    {S : InterfaceMatchingSector} (h₃ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (root : P.liftSupport)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (t β : ℝ) (L : ℕ) (R : ℝ) :
    let E := auxiliaryLiftFirstPlanarReferenceMarkEmbedding U φ T
    let C := {c : AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T →₀ ℕ //
      IsGroup (H t).ov (c.embDomain E) ∧ (H t).pattern (c.embDomain E) = T}
    ∃ f : C ≃ AuxiliaryLiftFirstPlanarSummand U φ T t β L R,
      ∀ c, (∏ g ∈ (f c).val, (H t).weight g.val.val) = (H t).weight (c.val.embDomain E) := by
  intro E C
  have noBlock : IsEmpty (H 0).Comp := by
    have h := auxiliaryLiftFirst_planarNormalizedBlock_empty_of_vertical_count_zero h₃ P root hφ
    exact ⟨fun b => h.false ⟨b.val, fun C => hT ▸ b.property C⟩⟩
  let A := AuxiliaryLiftFirstPlanarEnlargedAtom U φ T t β L R
  let W := AuxiliaryLiftFirstPlanarSummand U φ T t β L R
  let win := auxiliaryLiftFirstPlanarEnlargedAtomTiles U φ T t β L R
  have valid (g : (H t).Config) : (H t).Valid g :=
    ⟨fun B => (noBlock.false B).elim, fun B => (noBlock.false B).elim,
      fun _ _ B => (noBlock.false B).elim⟩
  let atom (c : C) : A := by
    refine ⟨⟨c.val.embDomain E, valid _, c.property.1⟩, ?_⟩
    rw [frozenPlanarEnlargement U φ T noBlock t β L R, c.property.2]
  have hwin (c : C) : win (atom c) = T := by
    change T.filter (· ∈ auxiliaryLiftFirstPlanarEnlargement U φ T t β L R (c.val.embDomain E)) = T
    apply Finset.filter_true_of_mem
    intro q hq
    change q ∈ auxiliaryLiftFirstPlanarEnlargement U φ T t β L R (c.val.embDomain E)
    rw [frozenPlanarEnlargement U φ T noBlock t β L R, c.property.2]
    exact hq
  let singleton (c : C) : W := by
    refine ⟨{atom c}, ⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
    · intro a ha b hb hne
      exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
    · letI : Subsingleton ↥(({atom c} : Finset A) : Set A) :=
        ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.property).trans
          (Finset.mem_singleton.mp b.property).symm)⟩
      let _ : Nonempty ↥(({atom c} : Finset A) : Set A) := ⟨⟨atom c, Finset.mem_singleton_self _⟩⟩
      exact SimpleGraph.Connected.of_subsingleton
    · change Sos.EnlargedGas.mixedFamilyPattern win {atom c} = T
      rw [Sos.EnlargedGas.mixedFamilyPattern, Finset.singleton_biUnion, hwin]
  have inj : Function.Injective singleton := by
    intro a b he
    have hab : atom a = atom b := Finset.singleton_inj.mp (congrArg (fun w : W => w.val) he)
    exact Subtype.ext ((Finsupp.embDomain_injective E) (congrArg (fun g : A => g.val.val) hab))
  have surj : Function.Surjective singleton := by
    intro F
    obtain ⟨g, hF, hTg, hmarks⟩ :=
      auxiliaryLiftFirst_planarFinalGroups_referenceOnly_of_vertical_count_zero U φ T h₃ P root hφ hT
        t β L R F
    have hr : (g.val.val.support : Set (H t).Obj) ⊆ Set.range E := by
      intro o ho
      obtain ⟨m, hm⟩ := hmarks o ho
      exact ⟨m, hm.symm⟩
    let c := Finsupp.comapDomain E g.val.val E.injective.injOn
    have hc : c.embDomain E = g.val.val := Finsupp.embDomain_comapDomain hr
    let w : C := ⟨c, hc.symm ▸ g.val.property.2, hc.symm ▸ hTg⟩
    have hw : atom w = g := Subtype.ext (Subtype.ext hc)
    refine ⟨w, Subtype.ext ?_⟩
    change ({atom w} : Finset A) = F.val
    rw [hw, hF]
  refine ⟨Equiv.ofBijective singleton ⟨inj, surj⟩, fun c => ?_⟩
  change (∏ g ∈ ({atom c} : Finset A), (H t).weight g.val.val) = _
  rw [Finset.prod_singleton]

end
end TiltedIsing.Impl.RG

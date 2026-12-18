-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchRawGroups
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarEnvelopes
import TiltedIsing.Impl.Lozenge.GeometryTilingClosureTest
import TiltedIsing.Impl.Sos.PlanarHistoryReferenceEnlargement

/-! # The exact planar coefficient on aligned continuations -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

private theorem finalGroupFiber_reindex {A B X : Type} [DecidableEq X]
    (e : A ≃ B) (base win : A → Finset X) (base' win' : B → Finset X)
    (hb : ∀ a, base' (e a) = base a) (hw : ∀ a, win' (e a) = win a) (T : Finset X) :
    ∃ f : SummandFiber base win T ≃ SummandFiber base' win' T,
      ∀ w, (f w).val = w.val.map e.toEmbedding := by
  let F := e.finsetCongr
  have compat (W : Finset A) : Compatible base' (F W) ↔ Compatible base W := by
    constructor
    · intro h a ha b hbb hn
      have hh := h (Finset.mem_map_of_mem e.toEmbedding ha) (Finset.mem_map_of_mem e.toEmbedding hbb)
        (fun eq => hn (e.injective eq))
      change Disjoint (base' (e a)) (base' (e b)) at hh
      rwa [hb, hb] at hh
    · intro h a ha b hbb hn
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hbb
      change Disjoint (base' (e u)) (base' (e v))
      rw [hb, hb]
      exact h hu hv (fun eq => hn (congrArg e eq))
  have conn (W : Finset A) : ((overlapGraph win').induce (F W : Set B)).Connected ↔
      ((overlapGraph win).induce (W : Set A)).Connected := by
    let map (a : ↥(W : Set A)) : ↥(F W : Set B) := ⟨e a.val, Finset.mem_map_of_mem _ a.property⟩
    have surj : Function.Surjective map := by
      rintro ⟨b, hb⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      exact ⟨⟨a, ha⟩, rfl⟩
    let I : (overlapGraph win).induce (W : Set A) ≃g (overlapGraph win').induce (F W : Set B) :=
      { toEquiv := Equiv.ofBijective map
          ⟨fun a b h => Subtype.ext (e.injective (congrArg Subtype.val h)), surj⟩
        map_rel_iff' := by
          intro a b
          change (e a.val ≠ e b.val ∧ ¬ Disjoint (win' (e a.val)) (win' (e b.val))) ↔
            (a.val ≠ b.val ∧ ¬ Disjoint (win a.val) (win b.val))
          rw [hw, hw, e.injective.ne_iff] }
    exact I.connected_iff.symm
  have pattern (W : Finset A) : Sos.EnlargedGas.mixedFamilyPattern win' (F W) = Sos.EnlargedGas.mixedFamilyPattern win W := by
    ext q
    simp only [Sos.EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion, Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨b, hB, hq⟩
      obtain ⟨a, hA, rfl⟩ := Finset.mem_map.mp hB
      exact ⟨a, hA, hw a ▸ hq⟩
    · rintro ⟨a, ha, hq⟩
      exact ⟨e a, Finset.mem_map_of_mem _ ha, (hw a).symm ▸ hq⟩
  refine ⟨F.subtypeEquiv (fun W => ?_), fun _ => rfl⟩
  change (IsSummand base win W ∧ Sos.EnlargedGas.mixedFamilyPattern win W = T) ↔
    (IsSummand base' win' (F W) ∧ Sos.EnlargedGas.mixedFamilyPattern win' (F W) = T)
  rw [pattern]
  refine and_congr ?_ Iff.rfl
  exact and_congr Finset.map_nonempty.symm (and_congr (compat W).symm (conn W).symm)

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable (T : Finset (HexVertex × HexVertex)) (φ ψ : PlanarFootprintReference)

local notation "G" => auxiliaryLiftFirstPlanarWindowGas U φ T
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U ψ T

private theorem retainedEnlargement_of_subset (t : ℝ) (u : (G t).Config) (v : (H t).Config)
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (same : (H t).pattern v = (G t).pattern u) (L : ℕ) (R : ℝ)
    (S : AuxiliaryLiftFirstPlanarLongSlots U T t u L ≃ AuxiliaryLiftFirstPlanarLongSlots U T t v L)
    (slots : ∀ j, auxiliaryLiftFirstPlanarSlotTiles U T t v L (S j) =
      auxiliaryLiftFirstPlanarSlotTiles U T t u L j)
    (fit : auxiliaryLiftFirstPlanarRetainedEnlargement U T t u L R ⊆ (T : Set _)) :
    auxiliaryLiftFirstPlanarRetainedEnlargement U T t v L R =
      auxiliaryLiftFirstPlanarRetainedEnlargement U T t u L R := by
  let A (j : AuxiliaryLiftFirstPlanarLongSlots U T t u L) :=
    triangularBallUnion (lozengeCenter '' auxiliaryLiftFirstPlanarSlotTiles U T t u L j) R
  have ht (j : AuxiliaryLiftFirstPlanarLongSlots U T t u L) : tilingClosure φ.tiling (A j) ⊆ (T : Set _) :=
    fun _ h => fit (Or.inl (Set.mem_iUnion.mpr ⟨j, h⟩))
  have hu := Set.iUnion_congr_of_surjective S S.surjective slots
  have htubes :
      (⋃ j, tilingClosure ψ.tiling (triangularBallUnion
        (lozengeCenter '' auxiliaryLiftFirstPlanarSlotTiles U T t v L j) R)) =
        ⋃ j, tilingClosure φ.tiling (A j) := by
    symm
    apply Set.iUnion_congr_of_surjective S S.surjective
    intro j
    rw [slots]
    exact tilingClosure_eq_of_subset_commonPattern φ.tiling ψ.tiling φ.isPerfectMatching ψ.isPerfectMatching
      T hφ hψ (A j) (planarHistory_ballUnion_isOpen _ _) (ht j)
  unfold auxiliaryLiftFirstPlanarRetainedEnlargement
  rw [same, ← hu, htubes]

/-- A raw-group equivalence with exact costs and projected retained slots
induces an equivalence of the exact final one-group summands. -/
theorem auxiliaryLiftFirst_planarSummand_equiv_of_rawGroupEquiv
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (t β : ℝ) (L : ℕ) (R : ℝ)
    (e : {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g} ≃
      {g : (H t).Config // (H t).Valid g ∧ IsGroup (H t).ov g})
    (read : ∀ g, (H t).pattern (e g).val = (G t).pattern g.val ∧
      (H t).weight (e g).val = (G t).weight g.val ∧
      auxiliaryLiftFirstPlanarGasCost U ψ T (e g).val = auxiliaryLiftFirstPlanarGasCost U φ T g.val ∧
      ∀ L : ℕ, ∃ S : AuxiliaryLiftFirstPlanarLongSlots U T t g.val L ≃
        AuxiliaryLiftFirstPlanarLongSlots U T t (e g).val L,
        ∀ j, auxiliaryLiftFirstPlanarSlotTiles U T t (e g).val L (S j) =
          auxiliaryLiftFirstPlanarSlotTiles U T t g.val L j) :
    ∃ E : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃ AuxiliaryLiftFirstPlanarSummand U ψ T t β L R,
      ∀ w, (∏ g ∈ (E w).val, (H t).weight g.val.val) =
          (∏ g ∈ w.val, (G t).weight g.val.val) ∧
        auxiliaryLiftFirstPlanarHighCostMass U ψ T t β L R (E w) =
          auxiliaryLiftFirstPlanarHighCostMass U φ T t β L R w := by
  let A := AuxiliaryLiftFirstPlanarEnlargedAtom U φ T t β L R
  let B := AuxiliaryLiftFirstPlanarEnlargedAtom U ψ T t β L R
  let W := auxiliaryLiftFirstPlanarEnlargement U φ T t β L R
  let W' := auxiliaryLiftFirstPlanarEnlargement U ψ T t β L R
  let fit := fun g => W g ⊆ (T : Set _)
  have support (g : {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g}) :
      (fit g.val → W' (e g).val = W g.val) ∧
        (W' (e g).val ⊆ (T : Set _) → W g.val = W' (e g).val) := by
    obtain ⟨same, _, cost, slots⟩ := read g
    obtain ⟨S, hs⟩ := slots L
    unfold fit W W' auxiliaryLiftFirstPlanarEnlargement
    rw [same, cost]
    split
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨retainedEnlargement_of_subset U T φ ψ t g.val (e g).val hφ hψ same L R S hs,
        retainedEnlargement_of_subset U T ψ φ t (e g).val g.val hψ hφ same.symm L R S.symm
          (fun j => by rw [← hs (S.symm j), Equiv.apply_symm_apply])⟩
  let E : A ≃ B := e.subtypeEquiv (fun g => by
    change fit g.val ↔ W' (e g).val ⊆ (T : Set _)
    constructor
    · intro h
      rw [(support g).1 h]
      exact h
    · intro h
      change W g.val ⊆ (T : Set _)
      rw [(support g).2 h]
      exact h)
  let base (g : A) := (G t).pattern g.val.val
  let base' (g : B) := (H t).pattern g.val.val
  let win := auxiliaryLiftFirstPlanarEnlargedAtomTiles U φ T t β L R
  let win' := auxiliaryLiftFirstPlanarEnlargedAtomTiles U ψ T t β L R
  have hwin (g : A) : win' (E g) = win g :=
    congrArg (fun S : Set (HexVertex × HexVertex) => T.filter (· ∈ S)) ((support g.val).1 g.property)
  obtain ⟨F, hF⟩ := finalGroupFiber_reindex E base win base' win' (fun g => (read g.val).1) hwin T
  refine ⟨F, fun w => ⟨?_, ?_⟩⟩
  · rw [hF w, Finset.prod_map]
    exact Finset.prod_congr rfl (fun g _ => (read g.val).2.1)
  · unfold auxiliaryLiftFirstPlanarHighCostMass
    rw [hF w]
    dsimp only
    rw [Finset.filter_map, Finset.sum_map]
    change (∑ g ∈ w.val.filter (fun g =>
        ((H t).pattern (e g.val).val).card ≤ interfaceHistoryBudget β *
          auxiliaryLiftFirstPlanarGasCost U ψ T (e g.val).val),
        (((H t).pattern (e g.val).val).card : ℝ)) = _
    simp_rw [(fun g : A => (read g.val).1), (fun g : A => (read g.val).2.2.1)]

/-- An equivalence preserving the signed product and the high-cost mass
reindexes both absolute envelope filters simultaneously. -/
theorem auxiliaryLiftFirst_planarSplitEnvelope_eq_of_summandEquiv
    (t β : ℝ) (L : ℕ) (R : ℝ)
    (E : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃ AuxiliaryLiftFirstPlanarSummand U ψ T t β L R)
    (hE : ∀ w, (∏ g ∈ (E w).val, (H t).weight g.val.val) =
          (∏ g ∈ w.val, (G t).weight g.val.val) ∧
        auxiliaryLiftFirstPlanarHighCostMass U ψ T t β L R (E w) =
          auxiliaryLiftFirstPlanarHighCostMass U φ T t β L R w)
    (thin : Bool) :
    auxiliaryLiftFirstPlanarSplitEnvelope U φ T thin t β L R =
      auxiliaryLiftFirstPlanarSplitEnvelope U ψ T thin t β L R := by
  unfold auxiliaryLiftFirstPlanarSplitEnvelope
  rw [← E.tsum_eq]
  exact tsum_congr fun w => by rw [(hE w).1, (hE w).2]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Two proper references agreeing over a common physical planar patch
-- have a weight-preserving bijection of exact one-group summands.
-- The enlarged containment test is on the whole enlargement.
theorem auxiliaryLiftFirst_planarSummand_equiv_of_patch_agreement
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c)
    (t β : ℝ) (L : ℕ) (R : ℝ) :
    ∃ E : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃ AuxiliaryLiftFirstPlanarSummand U ψ T t β L R,
      ∀ w, (∏ g ∈ (E w).val, (H t).weight g.val.val) =
        ∏ g ∈ w.val, (G t).weight g.val.val := by
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarWindowGas_rawGroups_of_patch_agreement U T φ ψ hφ hψ agree t
  obtain ⟨E, hE⟩ := auxiliaryLiftFirst_planarSummand_equiv_of_rawGroupEquiv U T φ ψ hφ hψ t β L R e he
  exact ⟨E, fun w => (hE w).1⟩

/-- The actual planar split is identical on proper references that agree
throughout the patch. -/
theorem auxiliaryLiftFirst_planarSplitEnvelope_eq_of_patch_agreement
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c)
    (thin : Bool) (t β : ℝ) (L : ℕ) (R : ℝ) :
    auxiliaryLiftFirstPlanarSplitEnvelope U φ T thin t β L R =
      auxiliaryLiftFirstPlanarSplitEnvelope U ψ T thin t β L R := by
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarWindowGas_rawGroups_of_patch_agreement U T φ ψ hφ hψ agree t
  obtain ⟨E, hE⟩ := auxiliaryLiftFirst_planarSummand_equiv_of_rawGroupEquiv U T φ ψ hφ hψ t β L R e he
  exact auxiliaryLiftFirst_planarSplitEnvelope_eq_of_summandEquiv U T φ ψ t β L R E hE thin

/-- The signed coefficient and the absolute sum agree on any two
continuations of the same physically aligned planar window. -/
theorem auxiliaryLiftFirst_planarCoefficients_eq_of_patch_agreement
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c)
    (t β : ℝ) (L : ℕ) (R : ℝ) :
    auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
      auxiliaryLiftFirstPlanarCoefficient U ψ T t β L R ∧
    auxiliaryLiftFirstPlanarAbsoluteSum U φ T t β L R =
      auxiliaryLiftFirstPlanarAbsoluteSum U ψ T t β L R := by
  obtain ⟨E, hE⟩ := auxiliaryLiftFirst_planarSummand_equiv_of_patch_agreement U T φ ψ hφ hψ agree t β L R
  constructor
  · unfold auxiliaryLiftFirstPlanarCoefficient
    rw [← E.tsum_eq]
    exact tsum_congr (fun w => (hE w).symm)
  · unfold auxiliaryLiftFirstPlanarAbsoluteSum
    rw [← E.tsum_eq]
    exact tsum_congr (fun w => congrArg (fun x : ℝ => ENNReal.ofReal |x|) (hE w).symm)

end
end TiltedIsing.Impl.RG

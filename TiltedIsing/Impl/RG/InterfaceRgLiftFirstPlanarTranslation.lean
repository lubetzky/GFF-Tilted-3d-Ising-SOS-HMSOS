-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarEnvelopes
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarTranslatedEnlargement
import TiltedIsing.Impl.Lozenge.GeometryLatticeWitness

/-! # Translation of the actual one-group planar coefficients -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (φ : PlanarFootprintReference)
variable (T : Finset (HexVertex × HexVertex)) (v : Cube)

local notation "ψ" => latticeShiftReference v φ
local notation "δ" => -diagProj v
local notation "T₁" => translatedPattern δ T
local notation "G" => auxiliaryLiftFirstPlanarWindowGas U φ T
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U ψ T₁

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Translation carries one final overlap group with exact enlarged
-- pattern to one final group, preserving its weight and high-cost mass.
theorem auxiliaryLiftFirst_planarSummand_equiv_translate_withCost (t β : ℝ) (L : ℕ) (R : ℝ) :
    ∃ E : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃ AuxiliaryLiftFirstPlanarSummand U ψ T₁ t β L R,
      ∀ s, (∏ g ∈ (E s).val, (H t).weight g.val.val) =
          (∏ g ∈ s.val, (G t).weight g.val.val) ∧
        auxiliaryLiftFirstPlanarHighCostMass U ψ T₁ t β L R (E s) =
          auxiliaryLiftFirstPlanarHighCostMass U φ T t β L R s := by
  obtain ⟨blocks, owners, labels, decorations, req, data⟩ :=
    auxiliaryLiftFirst_planarWindowGas_objects_translate U T φ v
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarWindowGas_rawGroups_of_translatedObjects U T φ ψ
    T₁ δ t blocks labels decorations req (data t).1 (data t).2.1 (data t).2.2 owners
  let A := AuxiliaryLiftFirstPlanarEnlargedAtom U φ T t β L R
  let B := AuxiliaryLiftFirstPlanarEnlargedAtom U ψ T₁ t β L R
  let W := auxiliaryLiftFirstPlanarEnlargement U φ T t β L R
  let W' := auxiliaryLiftFirstPlanarEnlargement U ψ T₁ t β L R
  let f := edgeTranslationEquiv δ
  have enlarg (g : {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g}) (q : HexVertex × HexVertex) :
      f q ∈ W' (e g).val ↔ q ∈ W g.val := by
    obtain ⟨S, hs⟩ := (he g).2.2.2 L
    exact auxiliaryLiftFirst_planarEnlargement_translate_of_slotEquiv U φ T v t β L R
      g.val (e g).val (he g).1 (he g).2.2.1 S hs q
  let E : A ≃ B := e.subtypeEquiv (fun g => by
    change W g.val ⊆ (T : Set _) ↔ W' (e g).val ⊆ (T₁ : Set _)
    constructor
    · intro h p hp
      obtain ⟨q, rfl⟩ := f.surjective p
      exact (mem_translatedPattern δ T q).mpr (h ((enlarg g q).mp hp))
    · intro h q hq
      exact (mem_translatedPattern δ T q).mp (h ((enlarg g q).mpr hq)))
  let base (g : A) := (G t).pattern g.val.val
  let base' (g : B) := (H t).pattern g.val.val
  let win := auxiliaryLiftFirstPlanarEnlargedAtomTiles U φ T t β L R
  let win' := auxiliaryLiftFirstPlanarEnlargedAtomTiles U ψ T₁ t β L R
  have hbase (g : A) : base g ⊆ T := by
    intro q hq
    simp only [base, GasData.pattern, Finset.mem_biUnion] at hq
    obtain ⟨o, _, hq⟩ := hq
    cases o with
    | inl b => exact (Finset.mem_filter.mp hq).1
    | inr m =>
        obtain ⟨m, j⟩ := m
        exact (Finset.mem_filter.mp hq).1
  have hwin (g : A) : win g ⊆ T := Finset.filter_subset _ _
  have hwin' (g : A) : win' (E g) = translatedPattern δ (win g) := by
    ext p
    obtain ⟨q, rfl⟩ := f.surjective p
    change translatedEdge δ q ∈ (T₁).filter (· ∈ W' (e g.val).val) ↔
      translatedEdge δ q ∈ translatedPattern δ (T.filter (· ∈ W g.val.val))
    simp only [Finset.mem_filter, mem_translatedPattern]
    exact and_congr_right (fun _ => enlarg g.val q)
  have readBase (g : A) : base' (E g) = (base g).image f :=
    (he g.val).1.trans (Finset.map_eq_image _ _)
  have readWin (g : A) : win' (E g) = (win g).image f :=
    (hwin' g).trans (Finset.map_eq_image _ _)
  have hT : T.map f.toEmbedding = T.image f := Finset.map_eq_image _ _
  obtain ⟨F, hF⟩ := auxiliaryLiftFirst_summandFiber_equiv_on_window E f T f.injective.injOn
    base win base' win' hbase hwin readBase readWin
  let fiber := Sos.EnlargedGas.SummandFiber base' win'
  have cast_value {D E' : Finset (HexVertex × HexVertex)} (hDE : D = E') (j : fiber D) :
      (Equiv.cast (congrArg fiber hDE) j).val = j.val := by
    subst E'
    rfl
  let E' := Equiv.cast (congrArg fiber hT.symm)
  refine ⟨F.trans E', fun s => ⟨?_, ?_⟩⟩
  · change (∏ g ∈ (E' (F s)).val, (H t).weight g.val.val) = _
    rw [cast_value hT.symm (F s), hF s, Finset.prod_map]
    exact Finset.prod_congr rfl (fun g _ => (he g.val).2.1)
  · unfold auxiliaryLiftFirstPlanarHighCostMass
    change (∑ g ∈ (E' (F s)).val.filter _, _) = _
    rw [cast_value hT.symm (F s), hF s]
    dsimp only
    rw [Finset.filter_map, Finset.sum_map]
    have size (g : A) : ((H t).pattern (e g.val).val).card = ((G t).pattern g.val.val).card := by
      rw [(he g.val).1]
      exact Finset.card_map _
    change (∑ g ∈ s.val.filter (fun g =>
        ((H t).pattern (e g.val).val).card ≤ interfaceHistoryBudget β *
          auxiliaryLiftFirstPlanarGasCost U ψ T₁ (e g.val).val),
        (((H t).pattern (e g.val).val).card : ℝ)) = _
    simp_rw [size, (fun g : A => (he g.val).2.2.1)]

/-- Translation preserves the actual final group's signed summand. -/
theorem auxiliaryLiftFirst_planarSummand_equiv_translate (t β : ℝ) (L : ℕ) (R : ℝ) :
    ∃ E : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃ AuxiliaryLiftFirstPlanarSummand U ψ T₁ t β L R,
      ∀ s, (∏ g ∈ (E s).val, (H t).weight g.val.val) =
        ∏ g ∈ s.val, (G t).weight g.val.val := by
  obtain ⟨E, hE⟩ := auxiliaryLiftFirst_planarSummand_equiv_translate_withCost U φ T v t β L R
  exact ⟨E, fun s => (hE s).1⟩

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Translation-related RG planar patterns have equal actual lift-first
-- coefficients at every choice of the physical and enlargement scales.
theorem interfaceRgPlanarCoefficientLiftFirst_translation (t β : ℝ) (L : ℕ) (R : ℝ)
    (P Q : RGPlanarPattern) (h : rgPlanarTranslationRelated P Q) :
    interfaceRgPlanarCoefficientLiftFirst U t β L R P =
      interfaceRgPlanarCoefficientLiftFirst U t β L R Q := by
  obtain ⟨k, hk⟩ := h
  have hback : P.1.1 = rgTranslatePlanarEdge (-k) '' Q.1.1 := by
    rw [hk, Set.image_image]
    have hf : rgTranslatePlanarEdge (-k) ∘ rgTranslatePlanarEdge k = id := by
      funext e
      exact translatedEdge_inverse k e
    simpa only [Function.comp_def, Set.image_id] using
      (congrArg (fun f => f '' P.1.1) hf).symm
  by_cases hP : HmsosRgPlanarExtendable P
  · obtain ⟨φ, hφ⟩ := hP
    let z : Cube := (-k.1, -k.2, 0)
    have hz : -diagProj z = k := by ext <;> simp [z, diagProj]
    have hQ : Q.1.1 ⊆ (latticeShiftReference z φ).tiling := by
      rw [hk]
      rintro e ⟨f, hf, rfl⟩
      change translatedEdge k f ∈ _
      rw [← hz]
      exact (latticeShiftReference_tiling z φ f).mpr (hφ hf)
    have hp' : (hmsosRgPlanarEdges P : Set _) ⊆ φ.tiling := by
      simpa only [hmsosRgPlanarEdges_coe] using hφ
    have hq' : (hmsosRgPlanarEdges Q : Set _) ⊆ (latticeShiftReference z φ).tiling := by
      simpa only [hmsosRgPlanarEdges_coe] using hQ
    rw [interfaceRgPlanarCoefficientLiftFirst_eq_on_continuation U P φ hp',
      interfaceRgPlanarCoefficientLiftFirst_eq_on_continuation U Q _ hq',
      hmsosRgPlanarEdges_translation P Q k hk, ← hz]
    obtain ⟨E, hE⟩ :=
      auxiliaryLiftFirst_planarSummand_equiv_translate U φ (hmsosRgPlanarEdges P) z t β L R
    unfold auxiliaryLiftFirstPlanarCoefficient
    rw [← E.tsum_eq]
    exact tsum_congr (fun s => (hE s).symm)
  · have hQ : ¬ HmsosRgPlanarExtendable Q := fun hQ =>
      hP (hmsosRgPlanarExtendable_translate Q P (-k) hback hQ)
    have hr (A : RGPlanarPattern) (hA : ¬ HmsosRgPlanarExtendable A) :
        ¬ ∃ σ : PlanarFootprintReference, (hmsosRgPlanarEdges A : Set _) ⊆ σ.tiling := by
      rintro ⟨σ, hσ⟩
      apply hA
      exact ⟨σ, by simpa only [hmsosRgPlanarEdges_coe] using hσ⟩
    simp only [interfaceRgPlanarCoefficientLiftFirst, interfaceRgPlanarWindowValuesLiftFirst,
      dite_eq_right (hr P hP), dite_eq_right (hr Q hQ)]

/-- Translation preserves both absolute envelopes, including the high-cost filter. -/
theorem interfaceRgPlanarEnvelopeLiftFirst_translation (thin : Bool) (t β : ℝ) (L : ℕ) (R : ℝ)
    (P Q : RGPlanarPattern) (h : rgPlanarTranslationRelated P Q) :
    interfaceRgPlanarEnvelopeLiftFirst U thin t β L R P =
      interfaceRgPlanarEnvelopeLiftFirst U thin t β L R Q := by
  obtain ⟨k, hk⟩ := h
  have hback : P.1.1 = rgTranslatePlanarEdge (-k) '' Q.1.1 := by
    rw [hk, Set.image_image]
    have hf : rgTranslatePlanarEdge (-k) ∘ rgTranslatePlanarEdge k = id := by
      funext e
      exact translatedEdge_inverse k e
    simpa only [Function.comp_def, Set.image_id] using
      (congrArg (fun f => f '' P.1.1) hf).symm
  by_cases hP : HmsosRgPlanarExtendable P
  · obtain ⟨φ, hφ⟩ := hP
    let z : Cube := (-k.1, -k.2, 0)
    have hz : -diagProj z = k := by ext <;> simp [z, diagProj]
    have hQ : Q.1.1 ⊆ (latticeShiftReference z φ).tiling := by
      rw [hk]
      rintro e ⟨f, hf, rfl⟩
      change translatedEdge k f ∈ _
      rw [← hz]
      exact (latticeShiftReference_tiling z φ f).mpr (hφ hf)
    have hp' : (hmsosRgPlanarEdges P : Set _) ⊆ φ.tiling := by
      simpa only [hmsosRgPlanarEdges_coe] using hφ
    have hq' : (hmsosRgPlanarEdges Q : Set _) ⊆ (latticeShiftReference z φ).tiling := by
      simpa only [hmsosRgPlanarEdges_coe] using hQ
    rw [interfaceRgPlanarEnvelopeLiftFirst_eq_on_continuation U P φ hp',
      interfaceRgPlanarEnvelopeLiftFirst_eq_on_continuation U Q _ hq',
      hmsosRgPlanarEdges_translation P Q k hk, ← hz]
    obtain ⟨E, hE⟩ :=
      auxiliaryLiftFirst_planarSummand_equiv_translate_withCost U φ (hmsosRgPlanarEdges P) z t β L R
    unfold auxiliaryLiftFirstPlanarSplitEnvelope
    rw [← E.tsum_eq]
    apply tsum_congr
    intro w
    have hcard : (translatedPattern (-diagProj z) (hmsosRgPlanarEdges P)).card =
        (hmsosRgPlanarEdges P).card := Finset.card_map _
    rw [hcard, (hE w).1, (hE w).2]
  · have hQ : ¬ HmsosRgPlanarExtendable Q := fun hQ =>
      hP (hmsosRgPlanarExtendable_translate Q P (-k) hback hQ)
    have hr (A : RGPlanarPattern) (hA : ¬ HmsosRgPlanarExtendable A) :
        ¬ ∃ σ : PlanarFootprintReference, (hmsosRgPlanarEdges A : Set _) ⊆ σ.tiling := by
      rintro ⟨σ, hσ⟩
      apply hA
      exact ⟨σ, by simpa only [hmsosRgPlanarEdges_coe] using hσ⟩
    simp only [interfaceRgPlanarEnvelopeLiftFirst,
      dite_eq_right (hr P hP), dite_eq_right (hr Q hQ)]

end
end TiltedIsing.Impl.RG

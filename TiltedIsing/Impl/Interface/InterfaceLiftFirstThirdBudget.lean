-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstLowerBudget
import TiltedIsing.Impl.Interface.InterfacePerturbedCylThirdStagePred
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryProjection
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Third-stage summation using the revised lower window (the proof of Proposition 3.25 [`prop:interface-positive-budget`]) -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising
open scoped ENNReal Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
  {hφ : IsMonotoneSurface φ}

/-- Every face removed by the lower steps is covered by the revised
window. A face removed by the inner step that is still on the original
reference lies in the common-face part of the inner replacement window. -/
theorem CylLiftFirstLowerFootprintsIn.removed {h : CylTwoStepHistory P φ hφ}
    {W : Set (CylOrientedFace P)} (hw : CylLiftFirstLowerFootprintsIn h W)
    (hperφ : CylPeriodic P φ) :
    cylFaces P φ \ cylFaces P h.finalSurface ⊆ W := by
  obtain ⟨ho, hi⟩ := (cylLiftFirstLowerFootprintsIn_iff h W hperφ).mp hw
  rintro q ⟨hqφ, hqS⟩
  by_cases hqH : q ∈ cylFaces P h.intermediate
  · obtain ⟨r, hr, rfl⟩ := hqH
    have hremove : r ∈ orientedReferenceFaces h.intermediate \
        orientedReferenceFaces (combineCylAxisDefectFamily P 1 h.intermediate h.innerDefects
          h.innerSeparated) := by
      rw [← h.finalIsPatch]
      exact ⟨hr, fun hz => hqS ⟨r, hz, rfl⟩⟩
    obtain ⟨d, hd, hr⟩ := combineCylAxisDefectFamily_removed_face
      h.innerDefects h.innerSeparated r hremove
    have hm := hi ⟨d, hd⟩ ⟨r, cylLiftFirstDefectRemovedFaces_subset d hr, rfl⟩
    exact hm.elim And.left (fun hx => (hx.2 hqφ).elim)
  · exact cylLiftFirstOuterLayer_removed h.outerLayer (fun d hd => ho ⟨d, hd⟩) ⟨hqφ, hqH⟩

/-- An expanded-window restriction supplies both the revised lower test
and all the individual third-stage assigned footprints. -/
theorem CylCompleteHistory.LiftFirstExpandedFootprintsIn.assigned
    {X : CylCompleteHistory P φ hφ} {W : Set (CylOrientedFace P)}
    (hX : X.LiftFirstExpandedFootprintsIn W) :
    CylLiftFirstLowerFootprintsIn X.lower W ∧
      ∀ d ∈ X.verticalDefects, cylOrientedFace P '' cylLiftFirstFaces P 2 φ d.support ⊆ W := by
  have assigned (d : CylLiftFirstInterfaceBaseObject X.lower X.verticalDefects) :
      cylOrientedFace P '' cylLiftFirstInterfaceBaseAssignedFootprint X.lower X.verticalDefects d
        ⊆ W := by
    let C := (cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d
    refine (Set.image_mono ?_).trans (hX C)
    intro r hr
    have hbase : r ∈ (cylLiftFirstInterfaceBaseFootprintComponents X.lower X.verticalDefects C).1 :=
      Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hr⟩
    have hface : r ∈ orientedReferenceFaces φ := by
      rcases d with D | d
      · obtain ⟨e, _, he⟩ := Set.mem_iUnion₂.mp hr
        rcases e with a | g
        · obtain ⟨_, _, ha⟩ := Set.mem_iUnion₂.mp he
          exact ha.1
        · obtain ⟨q, _, hq⟩ := Set.mem_iUnion₂.mp he
          rcases hq with ⟨rfl, _, hφ⟩ | ⟨a, _, ha⟩
          · exact hφ
          · obtain ⟨_, _, hf⟩ := Set.mem_iUnion₂.mp ha
            exact hf.1
      · obtain ⟨_, _, hd⟩ := Set.mem_iUnion₂.mp hr
        exact hd.1
    let v := (plaquetteEdge r.1.1 r.1.2).1
    have hv := (mem_projectedPlaquetteTriangles_iff r.1 v).mpr (Or.inl rfl)
    exact ⟨hface, v, hv, Or.inl (Or.inl (Or.inl ⟨r, hbase,
      (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩))⟩
  exact ⟨fun C => assigned (.inl C), fun d hd => assigned (.inr ⟨d, hd⟩)⟩

/-- A lift-first third-stage footprint on the actual lower output is
contained in the replacement window whenever its assigned footprint on
the original reference lies in the starting window. -/
theorem cylLiftFirstThirdFootprint_subset_innerWindow
    {S : Cube → Bool} (hperφ : CylPeriodic P φ)
    (W : Set (CylOrientedFace P)) (D : Set (CylAxisSquareTorus P 2))
    (hW : cylOrientedFace P '' cylLiftFirstFaces P 2 φ D ⊆ W) :
    cylOrientedFace P '' cylLiftFirstFaces P 2 S D ⊆ cylInnerWindow P φ S W := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, hf⟩ := Set.mem_iUnion₂.mp hq
  have hS : cylOrientedFace P q ∈ cylFaces P S := ⟨q, hf.1, rfl⟩
  by_cases hφq : q ∈ orientedReferenceFaces φ
  · exact Or.inl ⟨hW ⟨q, Set.mem_iUnion₂.mpr ⟨r, hr, hφq, hf.2⟩, rfl⟩, hS⟩
  · exact Or.inr ⟨hS, fun he => hφq ((cylOrientedFace_mem_cylFaces_iff hperφ q).mp he)⟩

/-- The third step costs its collection rate at the replacement-window
size. Summing it shifts the inverse temperature of the revised two-step
history sum ( clarification (a), the proof of Proposition 3.25 [`prop:interface-positive-budget`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem cylLiftFirstHistorySum_le_lowerSum :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (hinj : CylNoVerticalPeriod P)
        (hfin : CylFiniteIndex P) (φ : Cube → Bool) (hφ : IsMonotoneSurface φ)
        (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ) (W : Finset (CylOrientedFace P)),
        (W : Set _) ⊆ cylFaces P φ → ∀ Ψ : CylTwoStepHistory P φ hφ → Prop,
        (∑' X : {X : CylCompleteHistory P φ hφ //
            X.LiftFirstExpandedFootprintsIn (W : Set _) ∧ Ψ X.lower},
            ENNReal.ofReal (Real.exp (-t * X.1.excess))) ≤
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) * W.card)) *
            cylLiftFirstLowerHistorySum (P := P) (W : Set _) (t - C * Real.exp (-t / 64)) Ψ := by
  obtain ⟨C, t₀, hC, hbound⟩ := liftFirstCollectionSum_uniform
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht Λ _ P hinj hfin φ hφ hperφ hendsφ W hWφ Ψ
  let A := {h : CylTwoStepHistory P φ hφ // CylLiftFirstLowerFootprintsIn h (W : Set _) ∧ Ψ h}
  let e := cylFaceEquiv hinj hfin
  let B (h : A) := (cylInnerWindow_finite_card hinj hfin h.val.finalPeriodic.1
    h.val.finalPeriodic.2 hperφ hendsφ (W : Set _) hWφ (h.2.1.removed hperφ)).1.toFinset.image e
  have hB (h : A) :
      (B h : Set _) = e '' cylInnerWindow P φ h.val.finalSurface (W : Set _) := by
    simp [B, Finset.coe_image]
  have hcard (h : A) : ((B h).card : ℝ) = (W.card : ℝ) + h.val.excess := by
    rw [← Set.ncard_coe_finset, hB, Set.ncard_image_of_injective _ e.injective]
    have hh := (cylInnerWindow_finite_card hinj hfin h.val.finalPeriodic.1
      h.val.finalPeriodic.2 hperφ hendsφ (W : Set _) hWφ (h.2.1.removed hperφ)).2
    rw [Set.ncard_coe_finset] at hh
    rw [hh]
    unfold CylTwoStepHistory.excess
    ring
  let allowed (h : A) (F : Finset (CylAxisDefect P 2 h.val.finalSurface)) :=
    CylLiftFirstVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) (B h : Set _) F
  let carrier := {X : CylCompleteHistory P φ hφ // X.LiftFirstExpandedFootprintsIn (W : Set _) ∧ Ψ X.lower}
  let f : carrier → Σ h : A, {F // allowed h F} := fun X =>
    let h : A := ⟨X.val.lower, X.2.1.assigned.1, X.2.2⟩
    ⟨h, ⟨X.val.verticalDefects, X.val.verticalNonempty, X.val.verticalSeparated, by
      intro d hd q hq
      obtain ⟨r, hr, rfl⟩ := hq
      rw [hB]
      exact ⟨cylOrientedFace P r, cylLiftFirstThirdFootprint_subset_innerWindow hperφ (W : Set _)
        d.support (X.2.1.assigned.2 d hd) ⟨r, hr, rfl⟩, cylFaceEquiv_cylOrientedFace hinj hfin r⟩⟩⟩
  have hf : Function.Injective f := by
    intro X Y hXY
    have hl : X.val.lower = Y.val.lower := congrArg (fun p => p.1.val) hXY
    have hv : HEq X.val.verticalDefects Y.val.verticalDefects :=
      sigma_subtype_heq (T := fun h : A => Finset (CylAxisDefect P 2 h.val.finalSurface))
        (p := allowed) hXY
    exact Subtype.ext (CylCompleteHistory.ext_of_lower_vertical hl hv)
  let w : (Σ h : A, {F // allowed h F}) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (-t * p.1.val.excess)) *
      ∏ d ∈ p.2.val, cylVerticalWeight t p.1.val.finalSurface d
  have hw : ∀ X : carrier, ENNReal.ofReal (Real.exp (-t * X.val.excess)) = w (f X) := by
    intro X
    change _ = ENNReal.ofReal (Real.exp (-t * X.val.lower.excess)) *
      ∏ d ∈ X.val.verticalDefects, cylVerticalWeight t X.val.lower.finalSurface d
    rw [CylCompleteHistory.excess_eq_sum hinj hfin X.val]
    unfold cylVerticalWeight
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_add]
    congr 2
    rw [← Finset.mul_sum]
    ring
  refine (le_of_eq (tsum_congr hw)).trans ((ENNReal.tsum_comp_le_tsum_of_injective hf w).trans ?_)
  rw [ENNReal.tsum_sigma', cylLiftFirstLowerHistorySum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun h => ?_
  have hb := (cylLiftFirstVerticalFamilySum_le_collectionSum h.val.finalPeriodic.1
    h.val.finalPeriodic.2 h.val.finalSos t (B h)).trans
    (hbound t ht _ _ (B h))
  rw [hcard] at hb
  change (∑' F : {F // allowed h F}, ENNReal.ofReal (Real.exp (-t * h.val.excess)) *
    ∏ d ∈ F.val, cylVerticalWeight t h.val.finalSurface d) ≤ _
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl hb).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end
end TiltedIsing.Impl.Interface

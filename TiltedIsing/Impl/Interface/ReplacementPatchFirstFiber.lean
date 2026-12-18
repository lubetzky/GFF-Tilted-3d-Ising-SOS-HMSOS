-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberPhysicalBudget

/-! # The first-fiber bound on each actual replacement patch

See the proof of Proposition 3.25 [`prop:interface-positive-budget`]. This discharges the first-fiber factor for every lower
history, with one common constant and threshold. Summing the shifted
lower histories and invoking their SOS collection budget are subsequent
obligations, not hypotheses of this result.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.val}

/-- The one-way comparison is valid for any intermediate reference,
without an assumption that the restrictions are equivalent. -/
theorem physicalFirstBudgetSupport_replacementContainment
    (σ : Cube → Bool)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (D : Finset (TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hD : D ∈ physicalFirstBudgetSupports (tiltedTorusQuotientCarrier n Θ₁ Θ₂) φ.val W) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      thirdStageFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂) σ (D : Set _) ⊆
        interfaceReplacementPatch n Θ₁ Θ₂ σ φ.val W := by
  have hfoot := physicalFirstBudgetSupports_footprint
    (tiltedTorusQuotientCarrier n Θ₁ Θ₂) φ.val W D hD
  rintro q ⟨r,hr,rfl⟩
  have hS : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
      interfaceQuotientFaces n Θ₁ Θ₂ σ := ⟨r,hr.1,rfl⟩
  by_cases hp : r ∈ orientedReferenceFaces φ.val
  · exact Or.inl ⟨hfoot ⟨r,⟨hp,hr.2⟩,rfl⟩,hS⟩
  · obtain ⟨M,hM⟩ := φ.property
    exact Or.inr ⟨hS,fun he => hp
      ((mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ M φ.val hM r).mp he)⟩

/-- Apply the comparison to the actual lower-history reference. -/
theorem interfaceReplacementPatch_supportContainment
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (D : Finset (TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hD : D ∈ physicalFirstBudgetSupports (tiltedTorusQuotientCarrier n Θ₁ Θ₂) φ.val W) :
    thirdStageQuotientFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceLowerHistoryReference h) (D : Set _) ⊆
        interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.val W := by
  rintro q ⟨r,hr,rfl⟩
  have he : orientedReferenceFaces (sosSpin (interfaceLowerHistoryReference h).val) =
      orientedReferenceFaces h.finalSurface :=
    congrArg orientedReferenceFaces (interfaceLowerHistoryReference_spin h)
  have hr' : r ∈ orientedReferenceFaces h.finalSurface := he ▸ hr.1
  exact physicalFirstBudgetSupport_replacementContainment (n := n) (Θ₁ := Θ₁)
    (Θ₂ := Θ₂) (φ := φ) h.finalSurface W D hD ⟨r,⟨hr',hr.2⟩,rfl⟩

/-- The finite replacement patch in the actual reference subtype, with
its source area bound. -/
theorem interfaceReplacementPatch_referencePatch
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.val)
    (hW : ∀ C : (historyOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint h C ⊆ (W : Set _)) :
    ∃ P : Finset (QuotientReferenceFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceLowerHistoryReference h)),
      (fun q : QuotientReferenceFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceLowerHistoryReference h) => q.val) '' (P : Set _) =
        interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.val (W : Set _) ∧
      (P.card : ℝ) ≤ (W.card : ℝ) + h.excess := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let S := interfaceLowerHistoryReference h
  have hspin : sosSpin S.val = h.finalSurface := interfaceLowerHistoryReference_spin h
  let U := interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.val (W : Set _)
  have hU := interfaceHistoryReplacementPatch_finite_card h (W : Set _) hWφ hW
  let B : Finset (QuotientOrientedFace Q) := hU.1.toFinset
  let P := physicalReferencePatch Q S B
  have hBS : (B : Set _) ⊆ quotientOrientedReferenceFaces Q S := by
    intro q hq
    have hqU : q ∈ U := hU.1.mem_toFinset.mp hq
    have hqS : q ∈ interfaceQuotientFaces n Θ₁ Θ₂ h.finalSurface := by
      rcases hqU with hqU | hqU
      · exact hqU.2
      · exact hqU.1
    change q ∈ quotientOrientedFace Q '' orientedReferenceFaces (sosSpin S.val)
    rw [hspin]
    exact hqS
  refine ⟨P,?_,?_⟩
  · rw [physicalReferencePatch_image Q S B hBS]
    exact hU.1.coe_toFinset
  · have hcard : ((B.card : ℕ) : ℝ) = (W.card : ℝ) + h.excess := by
      dsimp only [B]
      rw [← Set.ncard_eq_toFinset_card _ hU.1]
      simpa only [Set.ncard_coe_finset] using hU.2
    rw [← hcard]
    exact_mod_cast physicalReferencePatch_card_le Q S B

/-- Apply the uniform first-fiber estimate with the actual SOS reference
and the physical replacement patch. This is the first-fiber part of
the proof of Proposition 3.25 [`prop:interface-positive-budget`], not the complete replacement-patch collection estimate. -/
theorem interfaceReplacementPatch_firstFiber :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.val) (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
        (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.val →
      (∀ C : (historyOverlapGraph h).ConnectedComponent,
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyFootprint h C ⊆ (W : Set _)) →
      physicalFirstBudgetSum t (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceLowerHistoryReference h) φ.val (W : Set _) ≤
      ENNReal.ofReal (Real.exp
        ((C * Real.exp (-t / 64)) * ((W.card : ℝ) + h.excess))) := by
  obtain ⟨C,t₀,hC,hbound⟩ := interfacePositiveBudget_uniformFirstFiber
  refine ⟨C,t₀,hC,?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ h W hWφ hW
  obtain ⟨P,hP,hcard⟩ := interfaceReplacementPatch_referencePatch h W hWφ hW
  have hgas := physicalFirstBudgetSum_le_of_footprintContainment t
    (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (interfaceLowerHistoryReference h)
    φ.val (W : Set _) P (fun D hD => by
      rw [hP]
      exact interfaceReplacementPatch_supportContainment h (W : Set _) D hD)
  apply hgas.trans ((hbound t ht _ _ P).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hcard (by positivity)

end
end TiltedIsing.Impl.Interface

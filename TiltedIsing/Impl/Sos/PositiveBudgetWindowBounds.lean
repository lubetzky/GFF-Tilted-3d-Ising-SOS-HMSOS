-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerPlaquetteFootprint

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical

/-- A quotient incident dot or arrow projects into the actual sorting-axis footprint. This
applies to either step and does not change the reference window area. -/
theorem sosBudget_incident_physicalFace_mem
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (σ : Cube → Bool) (href : axisRotatedConfig i σ = sosSpin h.1)
    (D : Finset (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)))
    (q : QuotientReferencePlaquette (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h)
    (hq : quotientReferenceIncident (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h D q) :
    sosAxisReferencePlaquettePhysicalFace n Θ₁ Θ₂ i h q ∈
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        axisReferenceFootprint i σ
          (nbhd2 (axisSupportLift i (axisQuotientSetToAxisSupport (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i
          (D : Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)))))) := by
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let r := sosAxisReferencePlaquetteFace Q h q
  have hr := sosAxisReferencePlaquetteFace_mem_thirdStageFootprint Q h D q hq
  let c := axisUnrotateCube i r.1.1
  let j := sosAxisUnrotateDirection i r.1.2
  let f : OrientedReferenceFace := ((c, j), r.2)
  have hdir : axisUnrotateCube i (r.1.1 + TiltedIsing.unitVec r.1.2) =
      c + TiltedIsing.unitVec j := by
    dsimp [c, j]
    generalize r.1.1 = x
    generalize r.1.2 = k
    fin_cases i <;> fin_cases k <;>
      simp [axisUnrotateCube, sosAxisUnrotateDirection, TiltedIsing.unitVec, Prod.add_def]
  refine ⟨f, ?_, ?_⟩
  · have horient : r ∈ orientedReferenceFaces (axisRotatedConfig i σ) := by
      rw [href]
      exact hr.1
    have hface : f ∈ orientedReferenceFaces σ := by
      change (σ c ≠ σ (c + TiltedIsing.unitVec j)) ∧ σ c = r.2
      have hfo : (axisRotatedConfig i σ r.1.1 ≠
          axisRotatedConfig i σ (r.1.1 + TiltedIsing.unitVec r.1.2)) ∧
          axisRotatedConfig i σ r.1.1 = r.2 := horient
      simpa only [axisRotatedConfig, ← hdir] using hfo
    have hmask : squareOfCube r.1.1 ∈ nbhd2 (quotientSupportLift Q (D : Set _)) ∧
        squareOfCube (r.1.1 + TiltedIsing.unitVec r.1.2) ∈
          nbhd2 (quotientSupportLift Q (D : Set _)) := by
      have aux (r' : OrientedReferenceFace)
          (hm : r' ∈ physicalColumnFootprintMask (nbhd2 (quotientSupportLift Q (D : Set _)))) :
          squareOfCube r'.1.1 ∈ nbhd2 (quotientSupportLift Q (D : Set _)) ∧
          squareOfCube (r'.1.1 + TiltedIsing.unitVec r'.1.2) ∈
            nbhd2 (quotientSupportLift Q (D : Set _)) := by
        rcases r' with ⟨⟨x, k⟩, b⟩
        fin_cases k <;>
          simpa [physicalColumnFootprintMask, squareOfCube, TiltedIsing.unitVec,
            Prod.add_def] using hm
      exact aux r hr.2
    have hlift : axisSupportLift i (axisQuotientSetToAxisSupport (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i
          (D : Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)))) =
        quotientSupportLift Q (D : Set _) := by
      ext x
      change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i)
        (QuotientAddGroup.mk x) ∈ D ↔ (QuotientAddGroup.mk x : TransverseQuotientSites Q) ∈ D
      cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
      rfl
    have hp (x : Cube) : axisPlanePoint i (axisUnrotateCube i x) = squareOfCube x := by
      fin_cases i <;> rfl
    refine ⟨hface, ?_, ?_⟩
    · change axisPlanePoint i c ∈ _
      rw [hlift, show axisPlanePoint i c = squareOfCube r.1.1 from hp r.1.1]
      exact hmask.1
    · change axisPlanePoint i (c + TiltedIsing.unitVec j) ∈ _
      rw [hlift, ← hdir, hp]
      exact hmask.2
  · change sosAxisFaceOrbitMap n Θ₁ Θ₂ i (quotientOrientedFace Q r) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) f
    rfl

/-- Pull back a finite physical window to the reference dot/arrow carrier. The incident
plaquettes selected in this way have no larger cardinality than the physical window. -/
theorem sosBudget_physicalWindow_pullback_card
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : W.Finite) :
    (sosFirstFiberWindowFinset (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
      {q | sosAxisReferencePlaquettePhysicalFace n Θ₁ Θ₂ i h q ∈ W}).card ≤ W.ncard := by
  rw [sosFirstFiberWindowFinset_card]
  let f := sosAxisReferencePlaquettePhysicalFace n Θ₁ Θ₂ i h
  have hf : Function.Injective f := sosAxisReferencePlaquettePhysicalFace_injective n Θ₁ Θ₂ i h
  rw [← Set.ncard_image_of_injective _ hf]
  exact Set.ncard_le_ncard (by rintro q ⟨p, hp, rfl⟩; exact hp) hW

/-- Physical dot-and-wall footprint of a quotient support in sorting direction `i`
(Definition 3.14 [`def:history-footprint`]). -/
def sosBudgetAxisFootprint (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (σ : Cube → Bool)
    (D : Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))) :
    Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    axisReferenceFootprint i σ
      (nbhd2 (axisSupportLift i (axisQuotientSetToAxisSupport i D)))

/-- All nonempty connected supports whose physical footprints lie in the prescribed window. -/
noncomputable def sosBudgetAxisSupports (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (σ : Cube → Bool)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    Finset (Finset (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))) := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  exact (quotientBudgetSupports Q Finset.univ).filter fun D =>
    sosBudgetAxisFootprint n Θ₁ Θ₂ i σ (D : Set _) ⊆ W

/-- The source one-step budget applies to every physical sorting-axis window, with one
absolute constant and threshold for both stages. Incident dot/arrow plaquettes inject into
physical faces, so replacing the plaquette window by its physical pullback increases no area. -/
theorem sosBudget_axisSupportGas_bound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
      (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
      (σ : Cube → Bool), axisRotatedConfig i σ = sosSpin h.1 → t₀ ≤ t →
      ∀ W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)), W.Finite →
      (∑ F ∈ (sosBudgetAxisSupports n Θ₁ Θ₂ i σ W).powerset.filter
          QuotientActualSupportsCompatible,
        ∏ D ∈ F, quotientDefectActivity t (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
          h (D : Set _)) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.ncard : ℝ))) := by
  obtain ⟨C, t₀, hC, hbound⟩ := quotientReferenceBudget_positive
  refine ⟨C, t₀, hC, ?_⟩
  intro t n Θ₁ Θ₂ i h σ href ht W hW
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let V := sosFirstFiberWindowFinset Q h
    {q | sosAxisReferencePlaquettePhysicalFace n Θ₁ Θ₂ i h q ∈ W}
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  have hsub : sosBudgetAxisSupports n Θ₁ Θ₂ i σ W ⊆
      quotientReferenceBudgetSupports Q h V := by
    intro D hD
    obtain ⟨hb, hw⟩ := Finset.mem_filter.mp hD
    have hbase := (mem_quotientBudgetSupports Q Finset.univ D).mp hb
    have ha : IsQuotientReferenceBudgetSupport Q h V D := by
      refine ⟨hbase.2.1, hbase.2.2, ?_⟩
      intro q hq
      have hface := sosBudget_incident_physicalFace_mem n Θ₁ Θ₂ i h σ href D q hq
      have hqW := hw hface
      simpa [V, sosFirstFiberWindowFinset] using hqW
    exact (mem_quotientReferenceBudgetSupports Q h V D).mpr
      ⟨quotientReferenceBudgetSupport_subset_roots Q h V D ha, ha⟩
  have hsum :
      (∑ F ∈ (sosBudgetAxisSupports n Θ₁ Θ₂ i σ W).powerset.filter
          QuotientActualSupportsCompatible,
        ∏ D ∈ F, quotientDefectActivity t Q h (D : Set _)) ≤
      quotientReferenceBudgetSum t Q h V := by
    unfold quotientReferenceBudgetSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro F hF
      obtain ⟨hf, hc⟩ := Finset.mem_filter.mp hF
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hf).trans hsub), hc⟩
    · intro F hF hF'
      exact bot_le
  apply hsum.trans ((hbound Q h V t ht).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast sosBudget_physicalWindow_pullback_card n Θ₁ Θ₂ i h W hW

end TiltedIsing.Impl.Sos

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Nonempty assigned and component footprints

The nonemptiness clauses of Lemma 3.16 [`lem:sos-carried-components`].
These use actual reference dots on supported sorting columns. Connectedness
is a separate geometric assertion and is not assumed or claimed here.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- A decreasing sorting column with the prescribed ends has its reference dot. -/
theorem axisReferenceDot_exists (i : Fin 3) (σ : Cube → Bool)
    (hσ : AntitoneIn i σ) (hends : HasFiberEnds i σ) (v : Square) :
    ∃ c : Cube, axisPlanePoint i c = v ∧ σ c = true ∧
      σ (c + TiltedIsing.unitVec i) = false := by
  let b := axisDefectSupport.axisFiberBase i v
  let ω := fiber i σ b
  have hω : HasEnds ω := hends b
  have hanti : Antitone ω := antitone_int_of_succ_le (by
    intro k
    have hk := hσ (setCubeCoord b i k)
    fin_cases i <;> simpa [ω, fiber, stepCube, cubeCoord, setCubeCoord] using hk)
  have he := sorted_unique ω hω ω hω hanti rfl
  have ht : ω (charge ω - 1) = true :=
    (congrFun he _).trans (by simp [sorted])
  have hf : ω (charge ω) = false :=
    (congrFun he _).trans (by simp [sorted])
  refine ⟨setCubeCoord b i (charge ω - 1), ?_, ?_, ?_⟩
  · fin_cases i <;> simp [b, axisDefectSupport.axisFiberBase, axisPlanePoint, setCubeCoord]
  · exact ht
  · fin_cases i <;>
      simpa [ω, fiber, setCubeCoord, TiltedIsing.unitVec, Prod.add_def] using hf

/-- Every nonempty support has a nonempty reference footprint when the reference
is a graph along the sorting direction. -/
theorem axisReferenceFootprint_nonempty (i : Fin 3) (σ : Cube → Bool)
    (hσ : AntitoneIn i σ) (hends : HasFiberEnds i σ) (D : Set Square)
    (hD : D.Nonempty) : (axisReferenceFootprint i σ (nbhd2 D)).Nonempty := by
  obtain ⟨v, hv⟩ := hD
  obtain ⟨c, hc, ht, hf⟩ := axisReferenceDot_exists i σ hσ hends v
  have hvN : v ∈ nbhd2 D := mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist])
  have hstep : axisPlanePoint i (c + TiltedIsing.unitVec i) = axisPlanePoint i c := by
    fin_cases i <;> simp [axisPlanePoint, TiltedIsing.unitVec]
  refine ⟨((c, i), true), ?_⟩
  refine ⟨⟨?_, ht⟩, ?_, ?_⟩
  · change σ c ≠ σ (c + TiltedIsing.unitVec i)
    simp [ht, hf]
  · simpa [hc] using hvN
  · simpa [hstep, hc] using hvN

/-- Every nonempty quotient support has a nonempty lift. -/
theorem axisSupportLift_nonempty {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (hD : D.Nonempty) :
    (axisSupportLift i D).Nonempty := by
  obtain ⟨v, hv⟩ := hD
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  exact ⟨x, hv⟩

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Every outer assigned footprint contains a reference dot. -/
theorem historyOuterFootprint_nonempty (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a : HistoryOuterDefect h) : (historyOuterFootprint h a).Nonempty := by
  obtain ⟨M, hM⟩ := φ.property
  exact axisReferenceFootprint_nonempty 0 φ.1 hφ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM 0) _
    (axisSupportLift_nonempty 0 _ (h.outerSupportsNonempty a.val a.property))

/-- The intermediate HMSOS surface is decreasing in its inner sorting direction. -/
theorem historyIntermediate_antitone_inner (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    AntitoneIn 1 h.intermediate := by
  rintro ⟨x, y, z⟩
  change h.intermediate (x, y + 1, z) ≤ h.intermediate (x, y, z)
  rw [h.intermediateHmsos.1 (x, y + 1) z, h.intermediateHmsos.1 (x, y) z]
  by_cases hz : z < TiltedIsing.columnHeight h.intermediate (x, y + 1)
  · have hz' := lt_of_lt_of_le hz (h.intermediateHmsos.2 x y)
    simp [hz, hz']
  · simp [hz]

/-- The inner footprint before carrying contains a reference dot of the intermediate graph. -/
theorem historyInnerFootprint_nonempty (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect h) : (historyInnerFootprint h g).Nonempty := by
  obtain ⟨M, hM⟩ := h.intermediatePeriodic
  exact axisReferenceFootprint_nonempty 1 h.intermediate (historyIntermediate_antitone_inner h)
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M h.intermediate hM 1) _
    (axisSupportLift_nonempty 1 _ (h.innerSupportsNonempty g.val g.property))

/-- Every intermediate face has a nonempty carrier on the final reference. -/
theorem historyFaceCarrier_nonempty (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces h.intermediate) :
    (historyFaceCarrier h q).Nonempty := by
  classical
  by_cases hqφ : q ∈ orientedReferenceFaces φ.1
  · rw [historyFaceCarrier_eq_singleton h q ⟨hq, hqφ⟩]
    exact Set.singleton_nonempty _
  · obtain ⟨a, ha, _⟩ := history_unique_creator h q ⟨hq, hqφ⟩
    rw [historyFaceCarrier_eq_outerFootprint h q ⟨hq, hqφ⟩ a ha]
    exact historyOuterFootprint_nonempty h a

/-- Every inner carried footprint is nonempty, even if all its inner faces are new. -/
theorem historyCarriedFootprint_nonempty (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect h) : (historyCarriedFootprint h g).Nonempty := by
  obtain ⟨q, hq⟩ := historyInnerFootprint_nonempty h g
  obtain ⟨r, hr⟩ := historyFaceCarrier_nonempty h q hq.1
  exact ⟨r, Set.mem_iUnion₂.mpr ⟨q, hq, hr⟩⟩

/-- Nonemptiness clause for every assigned footprint of the actual history. -/
theorem historyAssignedFootprint_nonempty (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : HistoryDefect h) : (historyAssignedFootprint h d).Nonempty := by
  cases d with
  | inl a => exact historyOuterFootprint_nonempty h a
  | inr g => exact historyCarriedFootprint_nonempty h g

/-- Nonemptiness clause for every actual overlap component footprint. -/
theorem historyFootprint_nonempty (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) : (historyFootprint h C).Nonempty := by
  obtain ⟨d, hd⟩ := C.nonempty_supp
  obtain ⟨q, hq⟩ := historyAssignedFootprint_nonempty h d
  exact ⟨q, Set.mem_iUnion₂.mpr ⟨d, hd, hq⟩⟩

end TiltedIsing.Impl.Interface

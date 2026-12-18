-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryPatch

/-! # Well-defined carriers and nonfolding history footprints

§3.2 [`sec:sos`] on the common oriented lift. Creating-defect uniqueness is
proved from the patch construction, not assumed as an extra premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

/-- Any square at distance at most two from a supported square lies in its
source two-square neighborhood. -/
theorem mem_nbhd2_of_sqStarDist_le {D : Set Square} {a x : Square} (ha : a ∈ D)
    (hxa : sqStarDist x a ≤ 2) : x ∈ nbhd2 D := by
  change sInf ((fun z => (sqStarDist x z : WithTop ℕ)) '' D) ≤ 2
  have hs : sqStarDistToSet x D ≤ (sqStarDist x a : WithTop ℕ) :=
    sInf_le ⟨a, ha, rfl⟩
  exact hs.trans (WithTop.coe_le_coe.mpr hxa)

/-- A removed face lies in the actual dot-and-wall reference footprint. -/
theorem axisDefectRemovedFaces_subset {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    axisDefectRemovedFaces d ⊆
      axisReferenceFootprint i φ (nbhd2 (axisSupportLift i d.support)) := by
  intro q hq
  refine ⟨hq.1, ?_, ?_⟩
  all_goals
    have hd := axisDefect_changedFace_incident d q (Or.inr hq)
    have hrel := axisBondColumns_related i q.1
    have hself (x : Square) : sqStarDist x x ≤ 2 := by
      simp [sqStarDist_eq_supDist]
    have hneighbor {x y : Square} (hxy : x = y ∨ SqStarAdj x y) : sqStarDist x y ≤ 2 := by
      rcases hxy with rfl | hxy
      · exact hself _
      · rw [sqStarDist_eq_supDist, hxy.2]; decide
  · rcases hd with hd | hd
    · exact mem_nbhd2_of_sqStarDist_le hd (hself _)
    · exact mem_nbhd2_of_sqStarDist_le hd (hneighbor hrel)
  · rcases hd with hd | hd
    · exact mem_nbhd2_of_sqStarDist_le hd
        (hneighbor (hrel.imp Eq.symm fun h => sqStarGraph.adj_symm h))
    · exact mem_nbhd2_of_sqStarDist_le hd (hself _)

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Every newly present intermediate face has one actual outer creating defect. -/
theorem history_unique_creator (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces h.intermediate \ orientedReferenceFaces φ.1) :
    ∃! a : HistoryOuterDefect h, q ∈ axisDefectAddedFaces a.val := by
  rw [h.intermediateIsPatch] at hq
  obtain ⟨a, ha, hu⟩ := combineAxisDefectFamily_unique_creator
    h.outerDefects h.outerSeparated q hq
  refine ⟨⟨a, ha.1⟩, ha.2, ?_⟩
  intro b hb
  exact Subtype.ext (hu b.val ⟨b.property, hb⟩)

/-- For a common face the source carrier is exactly its singleton. -/
theorem historyFaceCarrier_eq_singleton (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces h.intermediate ∩ orientedReferenceFaces φ.1) :
    historyFaceCarrier h q = {q} := by
  ext r
  constructor
  · rintro (hr | ⟨a, ha, _⟩)
    · exact hr.1
    · exact False.elim (ha.2 hq.2)
  · intro hr
    exact Or.inl ⟨hr, hq⟩

/-- For a newly created face the carrier equals its unique creating defect's footprint. -/
theorem historyFaceCarrier_eq_outerFootprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces h.intermediate \ orientedReferenceFaces φ.1)
    (a : HistoryOuterDefect h) (ha : q ∈ axisDefectAddedFaces a.val) :
    historyFaceCarrier h q = historyOuterFootprint h a := by
  obtain ⟨b, hb, hu⟩ := history_unique_creator h q hq
  have hab : a = b := hu a ha
  ext r
  constructor
  · rintro (hr | ⟨c, hc, hr⟩)
    · exact False.elim (hq.2 hr.2.2)
    · have hca : c = a := (hu c hc).trans hab.symm
      simpa [hca] using hr
  · intro hr
    exact Or.inr ⟨a, ha, hr⟩

/-- An oriented disagreement face of a monotone reference is positively oriented. -/
theorem orientedReferenceFace_positive_of_monotone (σ : Cube → Bool)
    (hσ : IsMonotoneSurface σ) (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces σ) :
    q.2 = true ∧ IsSurfacePlaquette σ q.1.1 q.1.2 := by
  have hle : σ (q.1.1 + TiltedIsing.unitVec q.1.2) ≤ σ q.1.1 := by
    rcases q with ⟨⟨c, j⟩, b⟩
    fin_cases j
    · simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def] using hσ.1 c
    · simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def] using hσ.2.1 c
    · simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def] using hσ.2.2 c
  obtain ⟨hneq, hlabel⟩ := hq
  change σ q.1.1 ≠ σ (q.1.1 + TiltedIsing.unitVec q.1.2) at hneq
  cases h₀ : σ q.1.1 <;> cases h₁ : σ (q.1.1 + TiltedIsing.unitVec q.1.2) <;>
    simp_all [IsSurfacePlaquette]
  exact (by decide : ¬ ((true : Bool) ≤ false)) hle

/-- The common-lift oriented faces of a periodic monotone surface project injectively
to the honeycomb edges, so no history footprint folds under projection. -/
theorem orientedReferenceFaces_projection_injOn
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    Set.InjOn (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2)
      (orientedReferenceFaces φ.1) := by
  have hmono : Monotone3 φ.1 := by
    intro c i hc
    have hle : φ.1 c ≤ φ.1 (c - TiltedIsing.unitVec i) := by
      fin_cases i
      · simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec] using
          hφ.1 (c - TiltedIsing.unitVec 0)
      · simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec] using
          hφ.2.1 (c - TiltedIsing.unitVec 1)
      · simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec] using
          hφ.2.2 (c - TiltedIsing.unitVec 2)
    cases hv : φ.1 (c - TiltedIsing.unitVec i) with
    | true => rfl
    | false => exact False.elim ((by decide : ¬ ((true : Bool) ≤ false))
        (by simpa [hc, hv] using hle))
  obtain ⟨M, hM⟩ := φ.property
  have hinj := (monotoneSurface_isPerfectMatching φ.1 hmono
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM)).1
  intro q hq r hr he
  have hpq := orientedReferenceFace_positive_of_monotone φ.1 hφ q hq
  have hpr := orientedReferenceFace_positive_of_monotone φ.1 hφ r hr
  have he' : surfacePlaquetteEdge φ.1 ⟨q.1, hpq.2⟩ =
      surfacePlaquetteEdge φ.1 ⟨r.1, hpr.2⟩ := he
  have hb : q.1 = r.1 := congrArg Subtype.val (hinj he')
  exact Prod.ext hb (hpq.1.trans hpr.1.symm)

/-- `def:history-footprint#carrier-well-defined`, §3.2 [`sec:sos`]:
removed-face containment, unique creation, the exact two-case carrier, reference
containment, and injectivity of diagonal projection on every component footprint. -/
theorem historyFootprint_carrierWellDefined (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (∀ a : HistoryOuterDefect h, axisDefectRemovedFaces a.val ⊆ historyOuterFootprint h a) ∧
    (∀ q ∈ orientedReferenceFaces h.intermediate \ orientedReferenceFaces φ.1,
      ∃! a : HistoryOuterDefect h, q ∈ axisDefectAddedFaces a.val) ∧
    (∀ q ∈ orientedReferenceFaces h.intermediate ∩ orientedReferenceFaces φ.1,
      historyFaceCarrier h q = {q}) ∧
    (∀ q ∈ orientedReferenceFaces h.intermediate \ orientedReferenceFaces φ.1,
      ∀ a : HistoryOuterDefect h, q ∈ axisDefectAddedFaces a.val →
        historyFaceCarrier h q = historyOuterFootprint h a) ∧
    (∀ C : (historyOverlapGraph h).ConnectedComponent,
      historyFootprint h C ⊆ orientedReferenceFaces φ.1 ∧
        Set.InjOn (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2)
          (historyFootprint h C)) := by
  refine ⟨fun a => axisDefectRemovedFaces_subset a.val,
    history_unique_creator h, historyFaceCarrier_eq_singleton h,
    historyFaceCarrier_eq_outerFootprint h, ?_⟩
  intro C
  exact ⟨historyFootprint_subset h C,
    (orientedReferenceFaces_projection_injOn φ hφ).mono (historyFootprint_subset h C)⟩

end TiltedIsing.Impl.Interface

/-!
## `def:history-footprint#carrier-well-defined`

```lean
theorem historyFootprint_carrierWellDefined (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (∀ a : HistoryOuterDefect h, axisDefectRemovedFaces a.val ⊆ historyOuterFootprint h a) ∧
    (∀ q ∈ orientedReferenceFaces h.intermediate \ orientedReferenceFaces φ.1,
      ∃! a : HistoryOuterDefect h, q ∈ axisDefectAddedFaces a.val) ∧
    (∀ q ∈ orientedReferenceFaces h.intermediate ∩ orientedReferenceFaces φ.1,
      historyFaceCarrier h q = {q}) ∧
    (∀ q ∈ orientedReferenceFaces h.intermediate \ orientedReferenceFaces φ.1,
      ∀ a : HistoryOuterDefect h, q ∈ axisDefectAddedFaces a.val →
        historyFaceCarrier h q = historyOuterFootprint h a) ∧
    (∀ C : (historyOverlapGraph h).ConnectedComponent,
      historyFootprint h C ⊆ orientedReferenceFaces φ.1 ∧
        Set.InjOn (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2)
          (historyFootprint h C))
```

* Two-step history over a final monotone periodic reference: `h` and implicit `n Θ₁ Θ₂ φ hφ`.
* Every outer removed-face set lies in `P_α`: the first universal subset clause.
* Every intermediate face outside `φ` has exactly one creating outer defect: the `∃!` clause.
* The carrier of a common face is its singleton: the next universal equality.
* The carrier of a newly created face is `P_α`: the following equality, for its creating defect.
* Every component footprint lies in `φ`: the subset in the final universal clause.
* No folding under diagonal projection: `Set.InjOn` of the `plaquetteEdge` on that same footprint.
* The final reference projects to its honeycomb matching by `monotoneSurface_isPerfectMatching`; `orientedReferenceFace_positive_of_monotone` identifies its occupied-side labels.
* No extra carrier-uniqueness premise occurs: `history_unique_creator` proves it from patching and separated supports.
-/

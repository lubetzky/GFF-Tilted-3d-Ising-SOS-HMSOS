-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryContributingReference
import TiltedIsing.Impl.Interface.HistoryFootprintNonempty
import TiltedIsing.Impl.Sos.SmallLocalityFaceCarriers
import TiltedIsing.Impl.Tetris.Sorting

/-! # Charge identities for complete planar SOS history components -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

/-- A finite complete planar history supplies the two zero-charge
witnesses needed on the physical sorting lines (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosPlanarHistory_sortingLineCharges {φ : PlanarFootprintReference}
    (h : SosFinitePlanarHistory φ) (x : Cube) :
    (HasEnds (fiber 0 h.intermediate.1 x) ∧ HasEnds (fiber 0 φ.spin x) ∧
      charge (fiber 0 h.intermediate.1 x) = charge (fiber 0 φ.spin x)) ∧
    (HasEnds (fiber 1 h.finalState.1 x) ∧ HasEnds (fiber 1 h.intermediate.1 x) ∧
      charge (fiber 1 h.finalState.1 x) = charge (fiber 1 h.intermediate.1 x)) := by
  have h₀ := planarHistory_state_ends h.intermediate 0 (φ.ends 0)
  have h₁ := planarHistory_state_ends h.intermediate 1 (φ.ends 1)
  have h₂ := planarHistory_state_ends h.finalState 1 (φ.ends 1)
  have hc₀ := tetris_preserves_charge 0 h.intermediate.1 h₀ x
  have hc₁ := tetris_preserves_charge 1 h.finalState.1 h₂ x
  rw [h.spinConstraints.1] at hc₀
  rw [h.spinConstraints.2.1] at hc₁
  exact ⟨⟨h₀ x, φ.ends 0 x, hc₀.symm⟩, ⟨h₂ x, h₁ x, hc₁.symm⟩⟩

private theorem sortingDot_mem_footprint (i : Fin 3) (σ : Cube → Bool)
    (q : Cube) (A : Set Square) (hA : axisPlanePoint i q ∈ A)
    (hq : σ q = true) (hq' : σ (q + TiltedIsing.unitVec i) = false) :
    (((q,i),true) : OrientedReferenceFace) ∈ axisReferenceFootprint i σ (nbhd2 A) := by
  have he : axisPlanePoint i (q + TiltedIsing.unitVec i) = axisPlanePoint i q := by
    fin_cases i <;> simp [axisPlanePoint, TiltedIsing.unitVec, Prod.add_def]
  have hmem := mem_nbhd2_of_sqStarDist_le hA (show sqStarDist (axisPlanePoint i q)
    (axisPlanePoint i q) ≤ 2 by simp [sqStarDist_eq_supDist])
  exact ⟨⟨by simp [IsReferencePlaquette, hq, hq'], hq⟩, hmem, he.symm ▸ hmem⟩

/-- An outer sorting-line change forces the original sorting dot into
the complete component's enlarged pattern (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosPlanarOuterSortingDot_mem_pattern
    {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex)) (h : SosPlanarContributingHistory φ β P)
    (q c : Cube) (hqc : axisPlanePoint 0 q = axisPlanePoint 0 c)
    (hq : φ.spin q = true) (hq' : φ.spin (q + TiltedIsing.unitVec 0) = false)
    (hc : h.val.intermediate.val c ≠ φ.spin c) :
    SosFinitePlanarHistory.faceTile (((q,0),true) : OrientedReferenceFace) ∈ P := by
  have he : ∃ d ∈ h.val.outerDefects, axisPlanePoint 0 c ∈ axisDefectSupport 0 d.val.val φ.spin := by
    by_contra hn
    push_neg at hn
    exact hc (h.val.outerPatch.2 c hn)
  obtain ⟨d, hd, hs⟩ := he
  let D : h.val.Defect := .inl ⟨d,hd⟩
  have hfoot : (((q,0),true) : OrientedReferenceFace) ∈ h.val.assignedFootprint D :=
    sortingDot_mem_footprint 0 φ.spin q _ (hqc.symm ▸ hs) hq hq'
  exact (h.val.assignedFootprint_subset_of_summandIncluded β hR P h.property D hfoot).2

/-- Disjoint enlarged patterns cannot both change a fixed outer sorting
line on the common proper reference. The whole line has one dot. -/
theorem sosPlanarOuterSortingLine_disjoint
    {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (P Q : Finset (HexVertex × HexVertex))
    (h : SosPlanarContributingHistory φ β P) (g : SosPlanarContributingHistory φ β Q)
    (hdis : Disjoint P Q) (c e : Cube) (hce : axisPlanePoint 0 c = axisPlanePoint 0 e)
    (hc : h.val.intermediate.val c ≠ φ.spin c) (he : g.val.intermediate.val e ≠ φ.spin e) :
    False := by
  obtain ⟨q,hqc,hq,hq'⟩ := axisReferenceDot_exists 0 φ.spin
    (planarHistory_reference_orders φ).1 (φ.ends 0) (axisPlanePoint 0 c)
  exact (Finset.disjoint_left.mp hdis)
    (sosPlanarOuterSortingDot_mem_pattern hR P h q c hqc hq hq' hc)
    (sosPlanarOuterSortingDot_mem_pattern hR Q g q e (hqc.trans hce) hq hq' he)

/-- An inner sorting-line change retains all the carriers of its dot
in the actual intermediate. The definition of `faceCarrier` covers both
an unchanged dot and the full footprint of its creating outer defect
(§6.4 [`sec:sos-physical-limit`]). -/
theorem sosPlanarInnerSortingDot_carrier_mem_pattern
    {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex)) (h : SosPlanarContributingHistory φ β P)
    (q c : Cube) (hqc : axisPlanePoint 1 q = axisPlanePoint 1 c)
    (hq : h.val.intermediate.val q = true)
    (hq' : h.val.intermediate.val (q + TiltedIsing.unitVec 1) = false)
    (hc : h.val.finalState.val c ≠ h.val.intermediate.val c)
    (f : OrientedReferenceFace) (hf : f ∈ h.val.faceCarrier (((q,1),true) : OrientedReferenceFace)) :
    SosFinitePlanarHistory.faceTile f ∈ P := by
  have he : ∃ d ∈ h.val.innerDefects,
      axisPlanePoint 1 c ∈ axisDefectSupport 1 d.val.val h.val.intermediate.val := by
    by_contra hn
    push_neg at hn
    exact hc (h.val.innerPatch.2 c hn)
  obtain ⟨d, hd, hs⟩ := he
  let D : h.val.Defect := .inr ⟨d,hd⟩
  have hdot : (((q,1),true) : OrientedReferenceFace) ∈ h.val.innerFootprint ⟨d,hd⟩ :=
    sortingDot_mem_footprint 1 h.val.intermediate.val q _ (hqc.symm ▸ hs) hq hq'
  have hfoot : f ∈ h.val.assignedFootprint D := Set.mem_iUnion₂.mpr ⟨_,hdot,hf⟩
  exact (h.val.assignedFootprint_subset_of_summandIncluded β hR P h.property D hfoot).2

private theorem outerChange_at_referenceSecondDot
    {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex)) (h : SosPlanarContributingHistory φ β P)
    (q : Cube) (hq : φ.spin q = true) (hq' : φ.spin (q + TiltedIsing.unitVec 1) = false)
    (hdot : ¬ (h.val.intermediate.val q = true ∧
      h.val.intermediate.val (q + TiltedIsing.unitVec 1) = false)) :
    SosFinitePlanarHistory.faceTile (((q,1),true) : OrientedReferenceFace) ∈ P := by
  let q' := q + TiltedIsing.unitVec 1
  let f : OrientedReferenceFace := ((q,1),true)
  have hf : f ∈ orientedReferenceFaces φ.spin := ⟨by simp [f, IsReferencePlaquette, hq, hq'], hq⟩
  have hdiff : ∃ x : Cube, (x = q ∨ x = q') ∧ h.val.intermediate.val x ≠ φ.spin x := by
    by_cases he : h.val.intermediate.val q = true
    · exact ⟨q', Or.inr rfl, fun hz => hdot ⟨he, hz.trans hq'⟩⟩
    · exact ⟨q, Or.inl rfl, fun hz => he (hz.trans hq)⟩
  obtain ⟨x, hx, hchange⟩ := hdiff
  have he : ∃ d ∈ h.val.outerDefects, axisPlanePoint 0 x ∈
      axisDefectSupport 0 d.val.val φ.spin := by
    by_contra hn
    push_neg at hn
    exact hchange (h.val.outerPatch.2 x hn)
  obtain ⟨d,hd,hdx⟩ := he
  have hdist : sqStarDist (axisPlanePoint 0 q) (axisPlanePoint 0 q') ≤ 2 ∧
      sqStarDist (axisPlanePoint 0 q') (axisPlanePoint 0 q) ≤ 2 := by
    rcases q with ⟨u,v,w⟩
    have h₁ : v - (v+1) = -1 := by omega
    have h₂ : v+1-v = 1 := by omega
    simp [q', sqStarDist_eq_supDist, axisPlanePoint, TiltedIsing.unitVec, Prod.add_def, h₁, h₂]
  have hqD : axisPlanePoint 0 q ∈ nbhd2 (axisDefectSupport 0 d.val.val φ.spin) := by
    rcases hx with rfl | rfl
    · apply mem_nbhd2_of_sqStarDist_le hdx
      simp [sqStarDist_eq_supDist]
    · exact mem_nbhd2_of_sqStarDist_le hdx hdist.1
  have hq'D : axisPlanePoint 0 q' ∈ nbhd2 (axisDefectSupport 0 d.val.val φ.spin) := by
    rcases hx with rfl | rfl
    · exact mem_nbhd2_of_sqStarDist_le hdx hdist.2
    · apply mem_nbhd2_of_sqStarDist_le hdx
      simp [sqStarDist_eq_supDist]
  let D : h.val.Defect := .inl ⟨d,hd⟩
  have hfoot : f ∈ h.val.assignedFootprint D := ⟨hf, hqD, hq'D⟩
  exact (h.val.assignedFootprint_subset_of_summandIncluded β hR P h.property D hfoot).2

/-- The original reference dot of an inner sorting line is in the
enlarged pattern. If the intermediate dot has moved, an outer defect
changes one endpoint of the original dot and retains the whole face. -/
theorem sosPlanarInnerReferenceSortingDot_mem_pattern
    {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex)) (h : SosPlanarContributingHistory φ β P)
    (q c : Cube) (hqc : axisPlanePoint 1 q = axisPlanePoint 1 c)
    (hq : φ.spin q = true) (hq' : φ.spin (q + TiltedIsing.unitVec 1) = false)
    (hc : h.val.finalState.val c ≠ h.val.intermediate.val c) :
    SosFinitePlanarHistory.faceTile (((q,1),true) : OrientedReferenceFace) ∈ P := by
  let q' := q + TiltedIsing.unitVec 1
  let f : OrientedReferenceFace := ((q,1),true)
  have hf : f ∈ orientedReferenceFaces φ.spin := ⟨by simp [f, IsReferencePlaquette, hq, hq'], hq⟩
  by_cases hdot : h.val.intermediate.val q = true ∧ h.val.intermediate.val q' = false
  · apply sosPlanarInnerSortingDot_carrier_mem_pattern hR P h q c hqc hdot.1 hdot.2 hc f
    have hfi : f ∈ orientedReferenceFaces h.val.intermediate.val :=
      ⟨by simp [f, IsReferencePlaquette, hdot.1, ← show q' = q + TiltedIsing.unitVec 1 from rfl, hdot.2], hdot.1⟩
    exact Or.inl ⟨rfl,hfi,hf⟩
  · exact outerChange_at_referenceSecondDot hR P h q hq hq' hdot

/-- Disjoint enlarged patterns cannot both change an inner sorting line
on the same reference lift. -/
theorem sosPlanarInnerSortingLine_disjoint
    {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (P Q : Finset (HexVertex × HexVertex))
    (h : SosPlanarContributingHistory φ β P) (g : SosPlanarContributingHistory φ β Q)
    (hdis : Disjoint P Q) (c e : Cube) (hce : axisPlanePoint 1 c = axisPlanePoint 1 e)
    (hc : h.val.finalState.val c ≠ h.val.intermediate.val c)
    (he : g.val.finalState.val e ≠ g.val.intermediate.val e) :
    False := by
  obtain ⟨q,hqc,hq,hq'⟩ := axisReferenceDot_exists 1 φ.spin
    (planarHistory_reference_orders φ).2.1 (φ.ends 1) (axisPlanePoint 1 c)
  exact (Finset.disjoint_left.mp hdis)
    (sosPlanarInnerReferenceSortingDot_mem_pattern hR P h q c hqc hq hq' hc)
    (sosPlanarInnerReferenceSortingDot_mem_pattern hR Q g q e (hqc.trans hce) hq hq' he)

/-- An outer history that changes the intermediate on a second
sorting line also retains the original reference dot on that line.
The intermediate is antitone along the line, so a common dot would
force it to equal the reference everywhere on that line. -/
theorem sosPlanarOuterSecondSortingDot_mem_pattern
    {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex)) (h : SosPlanarContributingHistory φ β P)
    (q c : Cube) (hqc : axisPlanePoint 1 q = axisPlanePoint 1 c)
    (hq : φ.spin q = true) (hq' : φ.spin (q + TiltedIsing.unitVec 1) = false)
    (hc : h.val.intermediate.val c ≠ φ.spin c) :
    SosFinitePlanarHistory.faceTile (((q,1),true) : OrientedReferenceFace) ∈ P := by
  apply outerChange_at_referenceSecondDot hR P h q hq hq'
  rintro ⟨h₁,h₂⟩
  apply hc
  let g (σ : Cube → Bool) (k : ℤ) := σ (setCubeCoord q 1 k)
  have hag (σ : Cube → Bool) (hσ : AntitoneIn 1 σ) : Antitone (g σ) := by
    apply antitone_int_of_succ_le
    intro k
    exact hσ (setCubeCoord q 1 k)
  have heq₁ (σ : Cube → Bool) (hm : AntitoneIn 1 σ)
      (ha : σ q = true) (hb : σ (q + TiltedIsing.unitVec 1) = false) :
      g σ (cubeCoord c 1) = decide (cubeCoord c 1 ≤ cubeCoord q 1) := by
    have ha' : g σ (cubeCoord q 1) = true := ha
    have hb' : g σ (cubeCoord q 1 + 1) = false := by
      simpa [g, cubeCoord, setCubeCoord, TiltedIsing.unitVec, Prod.add_def] using hb
    by_cases hk : cubeCoord c 1 ≤ cubeCoord q 1
    · have hle := hag σ hm hk
      rw [ha'] at hle
      exact (le_antisymm (Bool.le_true _) hle).trans (by simp [hk])
    · have hle := hag σ hm (show cubeCoord q 1 + 1 ≤ cubeCoord c 1 by omega)
      rw [hb'] at hle
      exact (le_antisymm hle (Bool.false_le _)).trans (by simp [hk])
  have hr : setCubeCoord q 1 (cubeCoord c 1) = c := by
    change (q.1,q.2.2) = (c.1,c.2.2) at hqc
    have h₀ := congrArg Prod.fst hqc
    have h₁ := congrArg Prod.snd hqc
    exact Prod.ext h₀ (Prod.ext rfl h₁)
  rw [← hr]
  change g h.val.intermediate.val (cubeCoord c 1) = g φ.spin (cubeCoord c 1)
  rw [heq₁ _ h.val.spinConstraints.2.2.1 h₁ h₂,
    heq₁ _ (planarHistory_reference_orders φ).2.1 hq hq']

end TiltedIsing.Impl.Transfer

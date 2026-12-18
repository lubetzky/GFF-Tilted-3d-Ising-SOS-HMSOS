-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryCarrier

/-! # Patching separated defects at incident faces

The common-lift creating-defect assertion of §3.2 [`sec:sos`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- The patch equals a family member on its support. -/
theorem combineAxisDefectFamily_eq_on_support {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hd : d ∈ F) (c : Cube) (hc : axisPlanePoint i c ∈ axisSupportLift i d.support) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF c = d.configuration c := by
  classical
  have huniq : ∀ e, e ∈ F ∧
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ e.support →
      e = d := by
    intro e he
    by_contra hne
    exact hF e he.1 d hd hne _ he.2 _ hc (Or.inl rfl)
  have hu : ∃! e, e ∈ F ∧
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ e.support :=
    ⟨d, ⟨hd, hc⟩, huniq⟩
  unfold combineAxisDefectFamily
  dsimp only
  split
  · change (Classical.choose hu).configuration c = d.configuration c
    exact congrArg (fun e : AxisTorusDefect n Θ₁ Θ₂ i φ => e.configuration c)
      (huniq _ (Classical.choose_spec hu).1)
  · rename_i hn
    exact False.elim (hn ⟨d, hd, hc⟩)

/-- The patch is the reference outside all family supports. -/
theorem combineAxisDefectFamily_eq_off_support {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (c : Cube)
    (hc : ∀ d ∈ F, axisPlanePoint i c ∉ axisSupportLift i d.support) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF c = φ c := by
  classical
  unfold combineAxisDefectFamily
  dsimp only
  split
  · rename_i hh
    obtain ⟨d, hd, hdc⟩ := hh
    exact False.elim (hc d hd hdc)
  · rfl

/-- If every other defect avoids a column, the patch agrees with this defect there,
including when the column is outside its own support. -/
theorem combineAxisDefectFamily_eq_of_others_absent {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hd : d ∈ F) (c : Cube)
    (hc : ∀ e ∈ F, e ≠ d → axisPlanePoint i c ∉ axisSupportLift i e.support) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF c = d.configuration c := by
  classical
  by_cases hdc : axisPlanePoint i c ∈ axisSupportLift i d.support
  · exact combineAxisDefectFamily_eq_on_support F hF d hd c hdc
  · rw [combineAxisDefectFamily_eq_off_support F hF c]
    · exact (axisTorusDefect_eq_off_support d c hdc).symm
    · intro e he
      by_cases hed : e = d
      · simpa [hed] using hdc
      · exact hc e he hed

/-- When a defect touches one endpoint of a face, every other family member avoids
both endpoints. This is the actual separated-support argument of §3.2 [`sec:sos`]. -/
theorem separated_defects_avoid_incident_face {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (d e : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hd : d ∈ F) (he : e ∈ F) (hne : d ≠ e) (q : Bond)
    (hdq : axisPlanePoint i q.1 ∈ axisSupportLift i d.support ∨
      axisPlanePoint i (q.1 + TiltedIsing.unitVec q.2) ∈ axisSupportLift i d.support) :
    axisPlanePoint i q.1 ∉ axisSupportLift i e.support ∧
      axisPlanePoint i (q.1 + TiltedIsing.unitVec q.2) ∉ axisSupportLift i e.support := by
  have hsep := hF d hd e he hne
  have hrel := axisBondColumns_related i q
  have forbid {x y : Square} (hx : x ∈ axisSupportLift i d.support)
      (hy : y ∈ axisSupportLift i e.support) (hxy : x = y ∨ SqStarAdj x y) : False := by
    apply hsep (QuotientAddGroup.mk x) hx (QuotientAddGroup.mk y) hy
    rcases hxy with rfl | hxy
    · exact Or.inl rfl
    · exact Or.inr ⟨x, y, rfl, rfl, hxy⟩
  constructor
  · intro heq
    rcases hdq with hdq | hdq
    · exact forbid hdq heq (Or.inl rfl)
    · exact forbid hdq heq (hrel.imp Eq.symm fun h => sqStarGraph.adj_symm h)
  · intro heq
    rcases hdq with hdq | hdq
    · exact forbid hdq heq hrel
    · exact forbid hdq heq (Or.inl rfl)

/-- A family member and the patched configuration give exactly the same oriented face
when the member touches that face. -/
theorem combineAxisDefectFamily_face_congr {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hd : d ∈ F) (q : OrientedReferenceFace)
    (hdq : axisPlanePoint i q.1.1 ∈ axisSupportLift i d.support ∨
      axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ axisSupportLift i d.support) :
    q ∈ orientedReferenceFaces (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) ↔
      q ∈ orientedReferenceFaces d.configuration := by
  apply orientedReferenceFaces_mem_congr
  · apply combineAxisDefectFamily_eq_of_others_absent F hF d hd
    intro e he hne
    exact (separated_defects_avoid_incident_face F hF d e hd he hne.symm q.1 hdq).1
  · apply combineAxisDefectFamily_eq_of_others_absent F hF d hd
    intro e he hne
    exact (separated_defects_avoid_incident_face F hF d e hd he hne.symm q.1 hdq).2

/-- Every oriented face newly present in the patched surface has a unique creating
defect; the claim also applies to supports wrapping or exhausting the transverse torus. -/
theorem combineAxisDefectFamily_unique_creator {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) \
      orientedReferenceFaces φ) : ∃! d, d ∈ F ∧ q ∈ axisDefectAddedFaces d := by
  classical
  have hinc : (∃ d ∈ F, axisPlanePoint i q.1.1 ∈ axisSupportLift i d.support) ∨
      (∃ d ∈ F, axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈
        axisSupportLift i d.support) := by
    by_contra hn
    push Not at hn
    have hf := orientedReferenceFaces_mem_congr
      (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) φ q
      (combineAxisDefectFamily_eq_off_support F hF _ hn.1)
      (combineAxisDefectFamily_eq_off_support F hF _ hn.2)
    exact hq.2 (hf.mp hq.1)
  obtain ⟨d, hd, htouch⟩ : ∃ d ∈ F,
      axisPlanePoint i q.1.1 ∈ axisSupportLift i d.support ∨
      axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ axisSupportLift i d.support := by
    rcases hinc with ⟨d, hd, hc⟩ | ⟨d, hd, hc⟩
    · exact ⟨d, hd, Or.inl hc⟩
    · exact ⟨d, hd, Or.inr hc⟩
  have hdq : q ∈ axisDefectAddedFaces d :=
    ⟨(combineAxisDefectFamily_face_congr F hF d hd q htouch).mp hq.1, hq.2⟩
  refine ⟨d, ⟨hd, hdq⟩, ?_⟩
  intro e he
  by_contra hne
  exact axisDefect_changedFaces_disjoint F hF e d he.1 hd hne q
    (Or.inl he.2) (Or.inl hdq)

end TiltedIsing.Impl.Interface

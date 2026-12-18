-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryFootprint

/-! # Creating defects and the common-lift face carrier

§3.2 [`sec:sos`]. The argument uses actual changed columns and separated
supports of the two-step history; no uniqueness premise is added.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- A spin disagreement forces a disagreement of its entire sorting fiber. -/
theorem axisDefectSupport_of_spin_ne (i : Fin 3) (σ τ : Cube → Bool) (c : Cube)
    (hne : σ c ≠ τ c) : axisPlanePoint i c ∈ axisDefectSupport i σ τ := by
  intro heq
  have he := congrFun heq (cubeCoord c i)
  apply hne
  fin_cases i <;>
    simpa [axisDefectSupport.axisFiber, axisDefectSupport.axisFiberBase,
      axisPlanePoint, cubeCoord, fiber, setCubeCoord] using he

/-- Outside the specified lifted support a defect agrees with its reference. -/
theorem axisTorusDefect_eq_off_support {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) (c : Cube)
    (hc : axisPlanePoint i c ∉ axisSupportLift i d.support) : d.configuration c = φ c := by
  by_contra hne
  exact hc (d.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hne)

/-- The transverse columns incident to a physical bond coincide or are star-neighbors. -/
theorem axisBondColumns_related (i : Fin 3) (q : Bond) :
    axisPlanePoint i q.1 = axisPlanePoint i (q.1 + TiltedIsing.unitVec q.2) ∨
      SqStarAdj (axisPlanePoint i q.1) (axisPlanePoint i (q.1 + TiltedIsing.unitVec q.2)) := by
  rcases q with ⟨c, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [axisPlanePoint, TiltedIsing.unitVec, SqStarAdj, Prod.ext_iff]

/-- Equality of the endpoint spins preserves an oriented face, including its side label. -/
theorem orientedReferenceFaces_mem_congr (σ τ : Cube → Bool) (q : OrientedReferenceFace)
    (h₀ : σ q.1.1 = τ q.1.1)
    (h₁ : σ (q.1.1 + TiltedIsing.unitVec q.1.2) =
      τ (q.1.1 + TiltedIsing.unitVec q.1.2)) :
    q ∈ orientedReferenceFaces σ ↔ q ∈ orientedReferenceFaces τ := by
  simp only [orientedReferenceFaces, Set.mem_ofPred_eq, IsReferencePlaquette, h₀, h₁]

/-- An added or removed oriented face meets a changed column of that defect. -/
theorem axisDefect_changedFace_incident {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) (q : OrientedReferenceFace)
    (hq : q ∈ axisDefectAddedFaces d ∨ q ∈ axisDefectRemovedFaces d) :
    axisPlanePoint i q.1.1 ∈ axisSupportLift i d.support ∨
      axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ axisSupportLift i d.support := by
  by_contra h
  push Not at h
  have he := orientedReferenceFaces_mem_congr d.configuration φ q
    (axisTorusDefect_eq_off_support d _ h.1) (axisTorusDefect_eq_off_support d _ h.2)
  rcases hq with hq | hq
  · exact hq.2 (he.mp hq.1)
  · exact hq.2 (he.mpr hq.1)

/-- Distinct separated defects cannot both change the same oriented face. -/
theorem axisDefect_changedFaces_disjoint {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (d e : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hd : d ∈ F) (he : e ∈ F) (hne : d ≠ e)
    (q : OrientedReferenceFace)
    (hdq : q ∈ axisDefectAddedFaces d ∨ q ∈ axisDefectRemovedFaces d)
    (heq : q ∈ axisDefectAddedFaces e ∨ q ∈ axisDefectRemovedFaces e) : False := by
  have hsep := hF d hd e he hne
  let x := axisPlanePoint i q.1.1
  let y := axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2)
  have hxy : ∀ a ∈ ({x, y} : Set Square), ∀ b ∈ ({x, y} : Set Square),
      a = b ∨ SqStarAdj a b := by
    intro a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Or.inl rfl
    · rcases Set.mem_singleton_iff.mp hb with rfl
      exact axisBondColumns_related i q.1
    · rcases Set.mem_singleton_iff.mp ha with rfl
      exact (axisBondColumns_related i q.1).imp Eq.symm (fun h => sqStarGraph.adj_symm h)
    · exact Or.inl ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
  have hd := axisDefect_changedFace_incident d q hdq
  have he := axisDefect_changedFace_incident e q heq
  obtain ⟨a, ha, had⟩ : ∃ a ∈ ({x, y} : Set Square), a ∈ axisSupportLift i d.support := by
    rcases hd with hd | hd
    · exact ⟨x, Or.inl rfl, hd⟩
    · exact ⟨y, Or.inr rfl, hd⟩
  obtain ⟨b, hb, hbe⟩ : ∃ b ∈ ({x, y} : Set Square), b ∈ axisSupportLift i e.support := by
    rcases he with he | he
    · exact ⟨x, Or.inl rfl, he⟩
    · exact ⟨y, Or.inr rfl, he⟩
  apply hsep (QuotientAddGroup.mk a) had (QuotientAddGroup.mk b) hbe
  rcases hxy a ha b hb with hab | hab
  · exact Or.inl (congrArg QuotientAddGroup.mk hab)
  · exact Or.inr ⟨a, b, rfl, rfl, hab⟩

end TiltedIsing.Impl.Interface

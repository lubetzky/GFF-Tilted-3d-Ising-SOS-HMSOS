-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ExpandedFootprint

/-! # Coverage and reconstruction identities for expanded footprints

Geometric consequences of the definition at §3.3.6 [`sec:interface-perturbed-projected-history`].
These do not replace the independent-deletion or excess-counting nodes.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Every elementary triangle of the region belongs to a lozenge in its
reference tiling closure. Coverage is derived from the actual monotone
surface-to-perfect-matching theorem, with no coverage premise. -/
theorem interfaceReferenceTilingClosure_covers (hφ : IsMonotoneSurface φ.1) (S : Set HexVertex) :
    S ⊆ projectedFootprintTriangleSupport (interfaceReferenceTilingClosure φ.1 S) := by
  obtain ⟨M, hM⟩ := φ.property
  have hm := (monotoneSurface_isPerfectMatching φ.1 (periodicReference_monotone3 φ hφ)
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM)).2
  intro v hvS
  obtain ⟨e, ⟨⟨q, rfl⟩, hv⟩, _⟩ := hm.2 v
  have hq : (q.1, true) ∈ orientedReferenceFaces φ.1 := by
    refine ⟨?_, q.property.1⟩
    change φ.1 q.1.1 ≠ φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2)
    rw [q.property.1, q.property.2]
    decide
  have hvq : v ∈ projectedPlaquetteTriangles q.1 := by
    simpa [projectedPlaquetteTriangles, surfacePlaquetteEdge] using hv
  exact ⟨(q.1, true), ⟨hq, v, hvq, hvS⟩, hv⟩

/-- All three isolated changed-cube projections are covered by the
expanded footprint (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem interfaceExpandedFootprint_covers_changes
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    let keep := fun D => D = C
    projectCubeSet {c | interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
      projectCubeSet {c | interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
      projectCubeSet {c | interfaceRestrictedInterface X keep c ≠ φ.1 c} ⊆
        projectedFootprintTriangleSupport (interfaceExpandedFootprint X C) := by
  apply Set.Subset.trans ?_ (interfaceReferenceTilingClosure_covers hφ _)
  intro v hv
  rcases hv with (hv | hv) | hv
  · exact Or.inl (Or.inl (Or.inr hv))
  · exact Or.inl (Or.inr hv)
  · exact Or.inr hv

/-- Retaining all base groups retains every actual outer state. -/
@[simp] theorem interfaceRetainedOuterDefects_all
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRetainedOuterDefects X.lower X.verticalDefects (fun _ => True) =
      X.lower.outerDefects := by
  ext d
  simp [interfaceRetainedOuterDefects]

/-- Retaining all base groups retains every actual inner state. -/
@[simp] theorem interfaceRetainedInnerDefects_all
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRetainedInnerDefects X.lower X.verticalDefects (fun _ => True) =
      X.lower.innerDefects := by
  ext d
  simp [interfaceRetainedInnerDefects]

/-- Retaining all base groups retains every actual vertical state. -/
@[simp] theorem interfaceRetainedVerticalDefects_all
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRetainedVerticalDefects X (fun _ => True) = X.verticalDefects := by
  ext d
  simp [interfaceRetainedVerticalDefects]

/-- The raw intermediate reconstruction recovers the actual intermediate
configuration when every group is retained. -/
@[simp] theorem interfaceRestrictedIntermediate_all
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRestrictedIntermediate X.lower X.verticalDefects (fun _ => True) =
      X.lower.intermediate := by
  unfold interfaceRestrictedIntermediate
  rw [X.lower.intermediateIsPatch]
  congr 1
  exact interfaceRetainedOuterDefects_all X

/-- The raw inner reconstruction recovers the actual lower output
when every group is retained. -/
@[simp] theorem interfaceRestrictedOutput_all
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRestrictedOutput X.lower X.verticalDefects (fun _ => True) =
      X.lower.finalSurface := by
  unfold interfaceRestrictedOutput
  rw [interfaceRestrictedIntermediate_all X]
  funext c
  rw [rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ _ rfl]
  rw [X.lower.finalIsPatch]
  congr 1
  exact interfaceRetainedInnerDefects_all X

/-- The raw third-stage reconstruction recovers the actual interface
when every group is retained. -/
@[simp] theorem interfaceRestrictedInterface_all
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRestrictedInterface X (fun _ => True) = X.interface := by
  unfold interfaceRestrictedInterface
  rw [interfaceRestrictedOutput_all X]
  funext c
  rw [rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ _ rfl]
  rw [X.interfaceIsPatch]
  congr 1
  exact interfaceRetainedVerticalDefects_all X

end
end TiltedIsing.Impl.Interface

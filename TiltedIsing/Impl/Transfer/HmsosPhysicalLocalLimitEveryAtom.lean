-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSectionFaithful
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPeriodizedObservation
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPeriodicMarkRigidity

/-! # Determinacy on every complete finite-volume atom

§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Both branches recover the same
whole periodic list before any physical window is decoded.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Equal faithful observations determine equal complete lists,
whether the observed value is planar or period labelled. -/
theorem hmsosCommonObservationFaithful_list_eq {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) (L : HmsosCommonMarkedList)
    (hσ : HmsosCommonObservationFaithful φ σ A L)
    (hτ : HmsosCommonObservationFaithful φ τ A L) :
    hmsosDefectList φ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ =
      hmsosDefectList φ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) τ := by
  cases L with
  | inl L =>
    obtain ⟨S,hS,hL⟩ := hσ
    obtain ⟨T,hT,hM⟩ := hτ
    rw [← hmsosPeriodizePlanarList_actual φ σ A S hS,
      ← hmsosPeriodizePlanarList_actual φ τ A T hT,← hL,← hM]
  | inr L =>
    have hh := hσ.2.symm.trans hτ.2
    have h1 := eq_of_heq (Sigma.mk.inj hh).2
    have h2 := eq_of_heq (Sigma.mk.inj h1).2
    exact eq_of_heq (Sigma.mk.inj h2).2

/-- A list containing the query's reference dot records its actual spin
change, with no embedding or defect-size requirement. -/
theorem hmsosDefectList_change_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (c : Cube)
    (hA : (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (φ.dot (squareOfCube c)))).1 ∈ A) :
    (∃ d ∈ hmsosDefectListRepresentative φ A σ, d.spinChange c = true) ↔
      σ.val c ≠ φ.sortSpin c := by
  constructor
  · rintro ⟨d,hd,hc⟩
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hd
    change hmsosIsolatedSpinChange φ σ D c = true at hc
    unfold hmsosIsolatedSpinChange at hc
    split_ifs at hc with hm
    · simpa only [φ.quotientHeight_spin] using of_decide_eq_true hc
  · intro hc
    have hc' : σ.val c ≠ sosSpin φ.quotientHeight.val c := by
      simpa only [φ.quotientHeight_spin] using hc
    obtain ⟨D,hD,hcD⟩ := hmsosPeriodicChangedCube_component φ σ c hc'
    refine ⟨⟨D,hmsosIsolatedSpinChange φ σ D⟩,?_,?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨D,Finset.mem_filter.mpr ⟨hD,?_⟩,rfl⟩
      exact ⟨_,hmsosPeriodicReferenceDot_mem φ D _ hcD,Or.inl hA⟩
    · change hmsosIsolatedSpinChange φ σ D c = true
      simp [hmsosIsolatedSpinChange,hc']
      exact hcD

/-- The entire faithful observation system determines the actual physical
fiber over a fixed reference, on every atom and in both branches. -/
theorem hmsosCommonObservationFaithful_fiber_eq {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hσ : HMSOSLocalMonotonicity σ.val) (hτ : HMSOSLocalMonotonicity τ.val)
    (D : HmsosCommonDecoration)
    (hoσ : ∀ A, HmsosCommonObservationFaithful φ σ A (D A))
    (hoτ : ∀ A, HmsosCommonObservationFaithful φ τ A (D A)) : σ = τ := by
  apply Subtype.ext
  funext c
  let A : Finset HexVertex := {(planarFootprintDot (hmsosPeriodicPlanarReference φ).spin
    (squareOfCube c)).1}
  have hA : (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (φ.dot (squareOfCube c)))).1 ∈
        A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) := by
    rw [hmsosPeriodicReferenceDot_projection]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩
  have hq := hmsosCommonObservationFaithful_list_eq φ σ τ A (D A) (hoσ A) (hoτ A)
  have hh := hmsosDefectList_change_iff_of_eq φ σ τ hσ hτ _ hq c
  rw [hmsosDefectList_change_iff φ σ _ c hA,hmsosDefectList_change_iff φ τ _ c hA] at hh
  cases h₁ : σ.val c <;> cases h₂ : τ.val c <;> cases h₃ : φ.sortSpin c <;> simp_all

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosCommonObservationFaithful_list_eq`

```lean
theorem hmsosCommonObservationFaithful_list_eq {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: Finset HexVertex) (L: HmsosCommonMarkedList)
 (hσ : HmsosCommonObservationFaithful φ σ A L)
 (hτ : HmsosCommonObservationFaithful φ τ A L):
 hmsosDefectList φ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ =
 hmsosDefectList φ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) τ
```

### `hmsosDefectList_change_iff`

```lean
theorem hmsosDefectList_change_iff {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: HmsosReferenceWindow n Θ₁ Θ₂) (c: Cube)
 (hA: (projectPeriodicTile n Θ₁ Θ₂
 (surfacePlaquetteEdge φ.spin (φ.dot (squareOfCube c)))).1 ∈ A):
 (∃ d ∈ hmsosDefectListRepresentative φ A σ, d.spinChange c = true) ↔
 σ.val c ≠ φ.sortSpin c
```

### `hmsosCommonObservationFaithful_fiber_eq`

```lean
theorem hmsosCommonObservationFaithful_fiber_eq {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (hσ : HMSOSLocalMonotonicity σ.val) (hτ : HMSOSLocalMonotonicity τ.val)
 (D: HmsosCommonDecoration)
 (hoσ : ∀ A, HmsosCommonObservationFaithful φ σ A (D A))
 (hoτ : ∀ A, HmsosCommonObservationFaithful φ τ A (D A)): σ = τ
```

-/

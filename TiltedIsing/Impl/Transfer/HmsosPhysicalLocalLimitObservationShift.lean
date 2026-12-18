-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointStatement
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityShift

/-! # Common-lift transport of complete finite-volume observations

Construction helpers for §6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

private theorem fiberCast_val {Q : FiniteTransverseQuotient}
    {h g : QuotientPeriodicHeight Q} (e : h = g) (σ : QuotientOneStepFiber Q h) :
    (e ▸ σ).val = σ.val := by
  cases e
  rfl

private theorem fiberCast_support {Q : FiniteTransverseQuotient}
    {h g : QuotientPeriodicHeight Q} (e : h = g) (σ : QuotientOneStepFiber Q h) :
    quotientFiberDefectSupportFinset Q g (e ▸ σ) =
      quotientFiberDefectSupportFinset Q h σ := by
  cases e
  rfl

/-- The transported fiber has the actual diagonally shifted spin. -/
theorem hmsosDiagonalShiftFiberState_val {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
    (hmsosDiagonalShiftFiberState φ k σ).val = diagonalShiftSpin k σ.val := by
  unfold hmsosDiagonalShiftFiberState
  rw [fiberCast_val]
  rfl

/-- The footprint-selected support family, before encoding any marks. -/
def hmsosObservedSupports {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) :=
  (quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
    (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ)).filter fun D => ∃ t ∈ periodicFootprintPattern φ D,
      t.1 ∈ A ∨ quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈ A

/-- Full periodic footprints are unchanged when reference and support
are transported together, including wrapping supports. -/
theorem hmsosShiftReference_footprint {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicFootprintPattern (hmsosShiftReference φ k) (hmsosTranslateDefectSupport k D) =
      periodicFootprintPattern φ D := by
  have ht : periodicLocalitySupportTranslation (-k) D = hmsosTranslateDefectSupport k D := by
    ext v
    simp [periodicLocalitySupportTranslation, finsetImageEquiv,
      periodicLocalityColumnTranslation, hmsosTranslateDefectSupport,
      sub_eq_add_neg, ← QuotientAddGroup.mk_neg]
  rw [← ht]
  apply periodicReference_footprintPattern_translate_of_localHeight
  intro x hx
  rw [hmsosShiftReference_height]
  simp [diagonalShiftHeight, Prod.add_def, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
/-- The entire component family shifts; no component is discarded. -/
theorem hmsosDiagonalShiftFiberState_supports {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    hmsosObservedSupports (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ) A =
      (hmsosObservedSupports φ σ A).image (hmsosTranslateDefectSupport k) := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  have hs : quotientFiberDefectSupportFinset Q (hmsosShiftReference φ k).quotientHeight
      (hmsosDiagonalShiftFiberState φ k σ) =
      (quotientFiberDefectSupportFinset Q φ.quotientHeight σ).image
        (fun v => v - QuotientAddGroup.mk (k,k)) := by
    unfold hmsosDiagonalShiftFiberState
    rw [fiberCast_support]
    exact hmsosQuotientFiberDefectSupportFinset_shift Q k φ.quotientHeight σ
  have hf := hmsosQuotientSupportComponentFamily_translate Q (-k)
    (quotientFiberDefectSupportFinset Q φ.quotientHeight σ)
  have hf' : quotientSupportComponentFamily Q
      ((quotientFiberDefectSupportFinset Q φ.quotientHeight σ).image
        (fun v => v - QuotientAddGroup.mk (k,k))) =
      (quotientSupportComponentFamily Q
        (quotientFiberDefectSupportFinset Q φ.quotientHeight σ)).image
          (hmsosTranslateDefectSupport k) := by
    unfold hmsosTranslateDefectSupport
    simp only [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, Prod.neg_mk] at hf ⊢
    rw [← hf]
    apply Finset.image_congr
    intro D hD
    ext v
    simp only [Finset.mem_image]
    rfl
  unfold hmsosObservedSupports
  rw [hs, hf']
  ext D
  constructor
  · intro hD
    obtain ⟨hD, hfoot⟩ := Finset.mem_filter.mp hD
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr
      ⟨hE, by simpa only [hmsosShiftReference_footprint] using hfoot⟩, rfl⟩
  · intro hD
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hE, hfoot⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨E, hE, rfl⟩,
      by simpa only [hmsosShiftReference_footprint] using hfoot⟩

/-- Membership in the shifted whole support. -/
theorem hmsosTranslateDefectSupport_mem {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (x : TransverseTorus n Θ₁ Θ₂) :
    x ∈ hmsosTranslateDefectSupport k D ↔ x + QuotientAddGroup.mk (k,k) ∈ D := by
  simp only [hmsosTranslateDefectSupport, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨_, hx, add_sub_cancel_right _ _⟩

/-- The full isolated spin-change function shifts with its reference. -/
theorem hmsosIsolatedSpinChange_shift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    hmsosIsolatedSpinChange (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ)
      (hmsosTranslateDefectSupport k D) =
      hmsosTranslateSpinChange k (hmsosIsolatedSpinChange φ σ D) := by
  funext c
  simp only [hmsosIsolatedSpinChange, hmsosTranslateDefectSupport_mem,
    Finset.mem_coe, hmsosTranslateSpinChange, hmsosDiagonalShiftFiberState_val,
    PeriodicFootprintReference.quotientHeight_spin, hmsosShiftReference_sortSpin,
    diagonalShiftSpin]
  have hq : (QuotientAddGroup.mk (squareOfCube (c + (k,k,k))) : TransverseTorus n Θ₁ Θ₂) =
      QuotientAddGroup.mk (squareOfCube c) + QuotientAddGroup.mk (k,k) := by
    rw [← QuotientAddGroup.mk_add]
    rfl
  rw [hq]

/-- Exact transport of the complete representative list. -/
theorem hmsosDefectListRepresentative_shift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    hmsosDefectListRepresentative (hmsosShiftReference φ k) A
      (hmsosDiagonalShiftFiberState φ k σ) =
      hmsosTranslateDefectList k (hmsosDefectListRepresentative φ A σ) := by
  change (hmsosObservedSupports _ _ A).image _ =
    hmsosTranslateDefectList k ((hmsosObservedSupports φ σ A).image _)
  rw [hmsosDiagonalShiftFiberState_supports]
  simp only [hmsosTranslateDefectList, Finset.image_image]
  apply Finset.image_congr
  intro D hD
  simp only [Function.comp_apply, hmsosTranslateDefectDatum, hmsosIsolatedSpinChange_shift]

/-- The quotient full list is invariant under change of common lift. -/
theorem hmsosDefectList_shift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    hmsosDefectList (hmsosShiftReference φ k) A (hmsosDiagonalShiftFiberState φ k σ) =
      hmsosDefectList φ A σ := by
  apply Quotient.sound
  refine ⟨-k, ?_⟩
  rw [hmsosDefectListRepresentative_shift, hmsosTranslateDefectList_add]
  simp [hmsosTranslateDefectList_zero]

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

### `hmsosDiagonalShiftFiberState_val`

```lean
theorem hmsosDiagonalShiftFiberState_val {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight):
 (hmsosDiagonalShiftFiberState φ k σ).val = diagonalShiftSpin k σ.val
```

### `hmsosShiftReference_footprint`

```lean
theorem hmsosShiftReference_footprint {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)):
 periodicFootprintPattern (hmsosShiftReference φ k) (hmsosTranslateDefectSupport k D) =
 periodicFootprintPattern φ D
```

### `hmsosDiagonalShiftFiberState_supports`

```lean
theorem hmsosDiagonalShiftFiberState_supports {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: HmsosReferenceWindow n Θ₁ Θ₂):
 hmsosObservedSupports (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ) A =
 (hmsosObservedSupports φ σ A).image (hmsosTranslateDefectSupport k)
```

### `hmsosTranslateDefectSupport_mem`

```lean
theorem hmsosTranslateDefectSupport_mem {n Θ₁ Θ₂ : ℕ+} (k: ℤ)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)) (x: TransverseTorus n Θ₁ Θ₂):
 x ∈ hmsosTranslateDefectSupport k D ↔ x + QuotientAddGroup.mk (k,k) ∈ D
```

### `hmsosIsolatedSpinChange_shift`

```lean
theorem hmsosIsolatedSpinChange_shift {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)):
 hmsosIsolatedSpinChange (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ)
 (hmsosTranslateDefectSupport k D) =
 hmsosTranslateSpinChange k (hmsosIsolatedSpinChange φ σ D)
```

### `hmsosDefectListRepresentative_shift`

```lean
theorem hmsosDefectListRepresentative_shift {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: HmsosReferenceWindow n Θ₁ Θ₂):
 hmsosDefectListRepresentative (hmsosShiftReference φ k) A
 (hmsosDiagonalShiftFiberState φ k σ) =
 hmsosTranslateDefectList k (hmsosDefectListRepresentative φ A σ)
```

### `hmsosDefectList_shift`

```lean
theorem hmsosDefectList_shift {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: HmsosReferenceWindow n Θ₁ Θ₂):
 hmsosDefectList (hmsosShiftReference φ k) A (hmsosDiagonalShiftFiberState φ k σ) =
 hmsosDefectList φ A σ
```

-/

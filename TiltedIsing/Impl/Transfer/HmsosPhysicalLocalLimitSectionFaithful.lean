-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitObservationSheets
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCommonRootAtoms

/-! # Faithfulness at the actual common-root atom

§6.2.3 [`sec:hmsos-rooting`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The change of representative uses
one integer for the actual height, sorted reference, sheet and complete list.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- A physical common translation carries the actual reference by the same lift. -/
theorem hmsosPhysicalReference_commonShift {n Θ₁ Θ₂ : ℕ+}
    (H K : PhysicalHmsosHeightClass n Θ₁ Θ₂) (k : ℤ)
    (h : rootingT1Config K.val = physicalHmsosCubeTranslate (k,k,k) (rootingT1Config H.val)) :
    physicalHmsosReferenceOfHeight K = hmsosShiftReference (physicalHmsosReferenceOfHeight H) (-k) := by
  have hext (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (hs : φ.spin = ψ.spin) : φ = ψ := by
    cases φ
    cases ψ
    cases hs
    rfl
  apply hext
  change rootingT1Config K.val = diagonalShiftSpin (-k) (rootingT1Config H.val)
  rw [h]
  funext c
  simp [physicalHmsosCubeTranslate, diagonalShiftSpin, sub_eq_add_neg]

/-- The retained fiber state is transported as an actual spin function,
not just as a list class. -/
theorem hmsosPhysicalFiber_commonShift {n Θ₁ Θ₂ : ℕ+}
    (H K : PhysicalHmsosHeightClass n Θ₁ Θ₂) (k : ℤ)
    (hh : K.val = physicalHmsosTranslate (k,k,k) H.val)
    (hr : rootingT1Config K.val = physicalHmsosCubeTranslate (k,k,k) (rootingT1Config H.val)) :
    (hmsosPhysicalReference_commonShift H K k hr ▸
      (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight K) ⟨K,rfl⟩).val) =
      hmsosDiagonalShiftFiberState (physicalHmsosReferenceOfHeight H) (-k)
        (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight H) ⟨H,rfl⟩).val := by
  apply Subtype.ext
  have hc {φ ψ : PeriodicFootprintReference n Θ₁ Θ₂} (e : φ = ψ)
      (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
      (e ▸ τ).val = τ.val := by
    cases e
    rfl
  rw [hc, hmsosDiagonalShiftFiberState_val]
  change axisRotatedConfig 0 (occupiedCubeConfiguration K.val) =
    diagonalShiftSpin (-k) (axisRotatedConfig 0 (occupiedCubeConfiguration H.val))
  rw [hh]
  funext c
  simp [axisRotatedConfig, occupiedCubeConfiguration, physicalHmsosTranslate,
    diagonalShiftSpin, axisUnrotateCube, sub_eq_add_neg, Prod.add_def]

/-- Every finite-window observation is faithful at the atom's own
reference, including the full period-labelled wrapping branch. -/
theorem hmsosPalmSection_observation_faithful
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe) {n Θ₁ Θ₂ : ℕ+}
    (K : PhysicalPalmSection n Θ₁ Θ₂) (A : Finset HexVertex) :
    HmsosCommonObservationFaithful (physicalHmsosReferenceOfHeight K.val)
      (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight K.val)
        ⟨K.val,rfl⟩).val A (observe n Θ₁ Θ₂ (Quotient.mk _ K.val) A) := by
  let q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ := Quotient.mk _ K.val
  obtain ⟨k, hh, _, hr⟩ := hmsosPalmSection_out_commonShift K
  have hq := ho n Θ₁ Θ₂ q A
  have hs := hmsosCommonObservationFaithful_shift (physicalHmsosReferenceOfHeight q.out) (-k)
    (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight q.out)
      ⟨q.out,rfl⟩).val A (observe n Θ₁ Θ₂ q A) hq
  have htransport {φ ψ : PeriodicFootprintReference n Θ₁ Θ₂} (e : φ = ψ)
      (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
      (L : HmsosCommonMarkedList) :
      HmsosCommonObservationFaithful ψ (e ▸ τ) A L → HmsosCommonObservationFaithful φ τ A L := by
    cases e
    exact id
  apply htransport (hmsosPhysicalReference_commonShift q.out K.val k hr)
  rw [hmsosPhysicalFiber_commonShift q.out K.val k hh hr]
  exact hs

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

### `hmsosPhysicalReference_commonShift`

```lean
theorem hmsosPhysicalReference_commonShift {n Θ₁ Θ₂ : ℕ+}
 (H K: PhysicalHmsosHeightClass n Θ₁ Θ₂) (k: ℤ)
 (h: rootingT1Config K.val = physicalHmsosCubeTranslate (k,k,k) (rootingT1Config H.val)):
 physicalHmsosReferenceOfHeight K = hmsosShiftReference (physicalHmsosReferenceOfHeight H) (-k)
```

### `hmsosPhysicalFiber_commonShift`

```lean
theorem hmsosPhysicalFiber_commonShift {n Θ₁ Θ₂ : ℕ+}
 (H K: PhysicalHmsosHeightClass n Θ₁ Θ₂) (k: ℤ)
 (hh: K.val = physicalHmsosTranslate (k,k,k) H.val)
 (hr: rootingT1Config K.val = physicalHmsosCubeTranslate (k,k,k) (rootingT1Config H.val)):
 (hmsosPhysicalReference_commonShift H K k hr ▸
 (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight K) ⟨K,rfl⟩).val) =
 hmsosDiagonalShiftFiberState (physicalHmsosReferenceOfHeight H) (-k)
 (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight H) ⟨H,rfl⟩).val
```

### `hmsosPalmSection_observation_faithful`

```lean
theorem hmsosPalmSection_observation_faithful
 (observe: ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (ho: HmsosCommonObservationSystemFaithful observe) {n Θ₁ Θ₂ : ℕ+}
 (K: PhysicalPalmSection n Θ₁ Θ₂) (A: Finset HexVertex):
 HmsosCommonObservationFaithful (physicalHmsosReferenceOfHeight K.val)
 (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight K.val)
 ⟨K.val,rfl⟩).val A (observe n Θ₁ Θ₂ (Quotient.mk _ K.val) A)
```

-/

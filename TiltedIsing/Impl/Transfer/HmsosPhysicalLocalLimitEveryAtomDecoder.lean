-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAtomInversion
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMeasurableDecoder

/-! # Total finite-volume decoding, including wrapping atoms

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Invert the full faithful observation on its countable
image. Outside that image use the certified decoder, so the total
extension can satisfy agreement on every point of each patch cylinder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The same finite physical observation for both height coordinates. -/
def hmsosPhysicalPairWindow (F : Finset HexCoord)
    (p : (HexCoord → ℤ) × (HexCoord → ℤ)) : {z : HexCoord // z ∈ F} → ℤ × ℤ :=
  fun z => (p.1 z.val,p.2 z.val)

theorem hmsosPhysicalPairWindow_continuous (F : Finset HexCoord) :
    Continuous (hmsosPhysicalPairWindow F) := by
  apply continuous_pi
  intro z
  exact ((continuous_apply z.val).comp continuous_fst).prodMk
    ((continuous_apply z.val).comp continuous_snd)

/-- On-image values are the actual physical window of a complete atom.
The complement uses the certified extension, independently of atom choices. -/
def hmsosEveryAtomDecoder {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (F : Finset HexCoord) (ω : HmsosCommonDiagonalData) : {z : HexCoord // z ∈ F} → ℤ × ℤ :=
  if h : ∃ K : PhysicalPalmSection n Θ₁ Θ₂,
      hmsosPalmSectionDiagonalObservation observe K = ω then
    hmsosPhysicalPairWindow F (hmsosPalmSectionPhysicalPair h.choose)
  else hmsosCertifiedDecoder F ω

/-- Countability of the atom image makes the total extension measurable. -/
theorem hmsosEveryAtomDecoder_measurable {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (F : Finset HexCoord) : Measurable (hmsosEveryAtomDecoder observe F) := by
  letI := hmsosPhysicalPalmSection_countable n Θ₁ Θ₂
  apply (hmsosCertifiedDecoder_measurable F).measurable_of_countable_ne
  apply (Set.countable_range (hmsosPalmSectionDiagonalObservation observe)).mono
  intro ω hω
  by_contra hn
  have hh : ¬ ∃ K : PhysicalPalmSection n Θ₁ Θ₂,
      hmsosPalmSectionDiagonalObservation observe K = ω := hn
  exact hω (by simp [hmsosEveryAtomDecoder,hh])

/-- The decoder is correct on every atom, without a small-defect or
nonwrapping restriction. -/
theorem hmsosEveryAtomDecoder_atom
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe) {n Θ₁ Θ₂ : ℕ+}
    (F : Finset HexCoord) (K : PhysicalPalmSection n Θ₁ Θ₂) :
    hmsosEveryAtomDecoder (observe n Θ₁ Θ₂) F
        (hmsosPalmSectionDiagonalObservation (observe n Θ₁ Θ₂) K) =
      hmsosPhysicalPairWindow F (hmsosPalmSectionPhysicalPair K) := by
  unfold hmsosEveryAtomDecoder
  split_ifs with h
  · have hh := hmsosPalmSectionDiagonalObservation_injective observe ho n Θ₁ Θ₂ h.choose_spec
    rw [hh]
  · exact (h ⟨K,rfl⟩).elim

/-- The exact full finite-volume law is represented by the total decoder.
This identity includes every positive-mass wrapping atom. -/
theorem hmsosEveryAtomDecoder_finiteVolumeRepresentation
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe) (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) (F : Finset HexCoord) :
    (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map (hmsosPhysicalPairWindow F) =
      (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ (observe n Θ₁ Θ₂))
        (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData).map
          (hmsosEveryAtomDecoder (observe n Θ₁ Θ₂) F) := by
  letI := hmsosPhysicalPalmSection_countable n Θ₁ Θ₂
  rw [← hmsosPalmSectionMeasure_map_pair β n Θ₁ Θ₂,
    ← hmsosPalmSectionMeasure_map_observation β hβ (observe n Θ₁ Θ₂)]
  rw [Measure.map_map (hmsosPhysicalPairWindow_continuous F).measurable (measurable_of_countable _),
    Measure.map_map (hmsosEveryAtomDecoder_measurable _ F) (measurable_of_countable _)]
  congr 1
  funext K
  exact (hmsosEveryAtomDecoder_atom observe ho F K).symm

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

### `hmsosPhysicalPairWindow_continuous`

```lean
theorem hmsosPhysicalPairWindow_continuous (F: Finset HexCoord):
 Continuous (hmsosPhysicalPairWindow F)
```

### `hmsosEveryAtomDecoder_measurable`

```lean
theorem hmsosEveryAtomDecoder_measurable {n Θ₁ Θ₂ : ℕ+}
 (observe: PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (F: Finset HexCoord): Measurable (hmsosEveryAtomDecoder observe F)
```

### `hmsosEveryAtomDecoder_atom`

```lean
theorem hmsosEveryAtomDecoder_atom
 (observe: ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (ho: HmsosCommonObservationSystemFaithful observe) {n Θ₁ Θ₂ : ℕ+}
 (F: Finset HexCoord) (K: PhysicalPalmSection n Θ₁ Θ₂):
 hmsosEveryAtomDecoder (observe n Θ₁ Θ₂) F
 (hmsosPalmSectionDiagonalObservation (observe n Θ₁ Θ₂) K) =
 hmsosPhysicalPairWindow F (hmsosPalmSectionPhysicalPair K)
```

### `hmsosEveryAtomDecoder_finiteVolumeRepresentation`

```lean
theorem hmsosEveryAtomDecoder_finiteVolumeRepresentation
 (observe: ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (ho: HmsosCommonObservationSystemFaithful observe) (β : ℝ) (hβ : 0 < β)
 (n Θ₁ Θ₂ : ℕ+) (F: Finset HexCoord):
 (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map (hmsosPhysicalPairWindow F) =
 (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ (observe n Θ₁ Θ₂))
 (physicalPalmCylinder HmsosCommonDecoration): Measure HmsosCommonDiagonalData).map
 (hmsosEveryAtomDecoder (observe n Θ₁ Θ₂) F)
```

-/

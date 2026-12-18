-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitFiniteVolume
public import TiltedIsing.Impl.Transfer.PhysicalPalmCompanions

/-! # Transport of complete Palm atoms

§6.2.3 [`sec:hmsos-rooting`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Common rooting is a measurable
equivalence of the complete countable physical carriers. The observation
still uses the original orbit representative `q.out`; no new choice of
decoration, fiber state, or observation sheet is made by this transport.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open scoped Classical
noncomputable section

/-- Complete physical atoms are countable. Summability of their strictly
positive Gibbs weights proves this without any truncation (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem hmsosPhysicalRoot_countable (n Θ₁ Θ₂ : ℕ+) :
    Countable (PhysicalHmsosRoot n Θ₁ Θ₂) := by
  have hs := (physicalHmsos_partition_finiteness 1 (by norm_num) n Θ₁ Θ₂).2
  have hc := hs.countable_support
  have he : Function.support (physicalHmsosAtomWeight 1 n Θ₁ Θ₂) = Set.univ := by
    ext H
    simp [Function.support, physicalHmsosAtomWeight, Real.exp_ne_zero]
  change (Function.support (physicalHmsosAtomWeight 1 n Θ₁ Θ₂)).Countable at hc
  rw [he] at hc
  exact Set.countable_univ_iff.mp hc

/-- The common-root section is the same countable collection of complete
physical states, reindexed by its reference-face normalization. -/
theorem hmsosPhysicalPalmSection_countable (n Θ₁ Θ₂ : ℕ+) :
    Countable (PhysicalPalmSection n Θ₁ Θ₂) := by
  letI := hmsosPhysicalRoot_countable n Θ₁ Θ₂
  exact (physicalPalmSectionEquiv n Θ₁ Θ₂).symm.injective.countable

/-- Common rooting and its inverse are measurable on the natural height
sigma algebras, §6.2.3 [`sec:hmsos-rooting`]. -/
def hmsosPhysicalPalmSectionMeasurableEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosRoot n Θ₁ Θ₂ ≃ᵐ PhysicalPalmSection n Θ₁ Θ₂ := by
  letI := hmsosPhysicalRoot_countable n Θ₁ Θ₂
  letI := hmsosPhysicalPalmSection_countable n Θ₁ Θ₂
  exact { physicalPalmSectionEquiv n Θ₁ Θ₂ with
    measurable_toFun := measurable_of_countable _
    measurable_invFun := measurable_of_countable _ }

/-- The original `q.out` observation transported to the complete common-root
section. In particular the decoration is evaluated at exactly the same orbit. -/
def hmsosPalmSectionDiagonalObservation {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (K : PhysicalPalmSection n Θ₁ Θ₂) : HmsosCommonDiagonalData :=
  physicalPalmDiagonalObservation observe (Quotient.mk _ K.val)

theorem hmsosPalmSectionDiagonalObservation_measurable {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    Measurable (hmsosPalmSectionDiagonalObservation observe) := by
  letI := hmsosPhysicalPalmSection_countable n Θ₁ Θ₂
  exact measurable_of_countable _

/-- The full raw observation, including all list coordinates, commutes with
the common-root bijection. This does not replace `q.out` by a different list. -/
theorem hmsosPalmSectionDiagonalObservation_commonRoot {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    hmsosPalmSectionDiagonalObservation observe
        (hmsosPhysicalPalmSectionMeasurableEquiv n Θ₁ Θ₂ H) =
      hmsosPhysicalRootDiagonalObservation observe H := rfl

/-- The pair of actual heights of a complete reference-rooted atom. -/
def hmsosPalmSectionPhysicalPair {n Θ₁ Θ₂ : ℕ+}
    (K : PhysicalPalmSection n Θ₁ Θ₂) : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) :=
  (rootingT1Height K.val.val, K.val.val)

/-- The unaltered complete Gibbs sum on the common-root section. -/
def hmsosPalmSectionMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Measure (PhysicalPalmSection n Θ₁ Θ₂) :=
  (ENNReal.ofReal (physicalHmsosAtomPartition β n Θ₁ Θ₂))⁻¹ •
    Measure.sum (fun K : PhysicalPalmSection n Θ₁ Θ₂ =>
      ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ K.val) •
        Measure.dirac K)

/-- Reindexing the common-root atoms recovers the entire conditioned raw
diagonal law, preserving every correlation and every wrapping component. -/
theorem hmsosPalmSectionMeasure_map_observation
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (hmsosPalmSectionMeasure β n Θ₁ Θ₂).map
        (hmsosPalmSectionDiagonalObservation observe) =
      (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ observe)
        (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData) := by
  rw [hmsosPhysicalLocalLimit_finiteVolumePalmRepresentation]
  have hm := hmsosPalmSectionDiagonalObservation_measurable observe
  simp only [hmsosPalmSectionMeasure, Measure.map_smul _ hm.aemeasurable,
    Measure.map_sum hm.aemeasurable, Measure.map_dirac' hm,
    hmsosPhysicalRootDiagonalMeasure]
  congr 1
  ext E hE
  simp only [Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul]
  rw [← (physicalPalmSectionEquiv n Θ₁ Θ₂).tsum_eq]
  apply tsum_congr
  intro H
  change ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂
    (physicalPalmCommonRoot H).val) * _ = _
  rw [physicalPalmCommonRoot_weight]
  rfl

/-- The same reindexing recovers the actual common-root physical Gibbs law. -/
theorem hmsosPalmSectionMeasure_map_pair (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    (hmsosPalmSectionMeasure β n Θ₁ Θ₂).map hmsosPalmSectionPhysicalPair =
      hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂ := by
  letI := hmsosPhysicalPalmSection_countable n Θ₁ Θ₂
  have hm : Measurable (@hmsosPalmSectionPhysicalPair n Θ₁ Θ₂) := measurable_of_countable _
  simp only [hmsosPalmSectionMeasure, Measure.map_smul _ hm.aemeasurable,
    Measure.map_sum hm.aemeasurable, Measure.map_dirac' hm,
    hmsosPhysicalCommonRootMeasure]
  congr 1
  ext E hE
  simp only [Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul]
  rw [← (physicalPalmSectionEquiv n Θ₁ Θ₂).tsum_eq]
  apply tsum_congr
  intro H
  change ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂
    (physicalPalmCommonRoot H).val) * _ = _
  rw [physicalPalmCommonRoot_weight]
  rfl

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These are construction helpers for §6.2.3 [`sec:hmsos-rooting`]; §6.3.2 [`sec:physical-local-limit`]. No physical-local-limit or GFF parent is registered here.

* Complete atoms and their weights are the actual full physical Gibbs
  carriers and partition functions. The section reindexing retains the
  original `q.out` observation and every decoration coordinate.
* Periods, finite windows, patches, and winding sequences have exactly
  the types and quantifier order displayed below. A fixed-patch
  embedding threshold is not a cutoff on the sampled defects.
* Raw support and marginal hypotheses `hvalid`, `hmarg` are explicit
  conclusions to be supplied by the joint and reference statements.
  No independent physical coupling is assumed. `hpos` is the source's
  positive horizontal-face probability.
* Reference comparison `href`, actual fiber monotonicity `hmono`,
  observation faithfulness `ho`, and quotient embedding `hinj`, where
  displayed, remain explicit deterministic comparison conditions.
  In particular this module does not assert faithfulness after a change
  of orbit representative without proving that geometric transport.
* Certificates quantify over every extension of their finite raw input.
  Their realizing matching and compatible family are auxiliary evidence;
  the observed codes still have a countable carrier.
* Each conclusion is exactly the final type below: measurable transport,
  measure equality, clopen cover, pathwise window identity, or normalized
  decoded coupling. Candidate couplings are not asserted to be physical
  local limits or stationary ergodic laws by definition.

### `hmsosPhysicalRoot_countable`

```lean
theorem hmsosPhysicalRoot_countable (n Θ₁ Θ₂ : ℕ+) :
    Countable (PhysicalHmsosRoot n Θ₁ Θ₂)
```

### `hmsosPhysicalPalmSection_countable`

```lean
theorem hmsosPhysicalPalmSection_countable (n Θ₁ Θ₂ : ℕ+) :
    Countable (PhysicalPalmSection n Θ₁ Θ₂)
```

### `hmsosPhysicalPalmSectionMeasurableEquiv`

```lean
def hmsosPhysicalPalmSectionMeasurableEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosRoot n Θ₁ Θ₂ ≃ᵐ PhysicalPalmSection n Θ₁ Θ₂
```

### `hmsosPalmSectionDiagonalObservation`

```lean
def hmsosPalmSectionDiagonalObservation {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (K : PhysicalPalmSection n Θ₁ Θ₂) : HmsosCommonDiagonalData
```

### `hmsosPalmSectionDiagonalObservation_measurable`

```lean
theorem hmsosPalmSectionDiagonalObservation_measurable {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    Measurable (hmsosPalmSectionDiagonalObservation observe)
```

### `hmsosPalmSectionDiagonalObservation_commonRoot`

```lean
theorem hmsosPalmSectionDiagonalObservation_commonRoot {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    hmsosPalmSectionDiagonalObservation observe
        (hmsosPhysicalPalmSectionMeasurableEquiv n Θ₁ Θ₂ H) =
      hmsosPhysicalRootDiagonalObservation observe H
```

### `hmsosPalmSectionPhysicalPair`

```lean
def hmsosPalmSectionPhysicalPair {n Θ₁ Θ₂ : ℕ+}
    (K : PhysicalPalmSection n Θ₁ Θ₂) : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)
```

### `hmsosPalmSectionMeasure`

```lean
def hmsosPalmSectionMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Measure (PhysicalPalmSection n Θ₁ Θ₂)
```

### `hmsosPalmSectionMeasure_map_observation`

```lean
theorem hmsosPalmSectionMeasure_map_observation
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (hmsosPalmSectionMeasure β n Θ₁ Θ₂).map
        (hmsosPalmSectionDiagonalObservation observe) =
      (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ observe)
        (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData)
```

### `hmsosPalmSectionMeasure_map_pair`

```lean
theorem hmsosPalmSectionMeasure_map_pair (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    (hmsosPalmSectionMeasure β n Θ₁ Θ₂).map hmsosPalmSectionPhysicalPair =
      hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂
```
-/

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAtomTransport
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEmbeddedWindowAgreement

/-! # Complete finite-volume common-root coupling

§6.2.3 [`sec:hmsos-rooting`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The two marginals are obtained
from one complete atom. The original orbit observation and the physical
pair are never sampled independently.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- One common integer carries the chosen orbit representative to the
actual Palm section, simultaneously for both heights and the reference
spin (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem hmsosPalmSection_out_commonShift {n Θ₁ Θ₂ : ℕ+}
    (K : PhysicalPalmSection n Θ₁ Θ₂) :
    let q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ := Quotient.mk _ K.val
    ∃ k : ℤ,
      K.val.val = physicalHmsosTranslate (k, k, k) q.out.val ∧
      rootingT1Height K.val.val =
        physicalHmsosTranslate (k, k, k) (rootingT1Height q.out.val) ∧
      rootingT1Config K.val.val =
        physicalHmsosCubeTranslate (k, k, k) (rootingT1Config q.out.val) := by
  dsimp only
  let q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ := Quotient.mk _ K.val
  obtain ⟨k, hk⟩ := Quotient.exact q.out_eq
  refine ⟨k, hk, ?_, ?_⟩
  · rw [hk, physicalPalm_reference_translate q.out]
  · rw [hk]
    exact ((physicalHmsos_class_identification n Θ₁ Θ₂ q.out.val).2 (k, k, k)
      (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ q.out.property)).2

/-- The `q.out` edge observation is exactly the common-root reference
edge observation, while its entire decoration is unchanged. -/
theorem hmsosPalmSectionDiagonalObservation_eq {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (K : PhysicalPalmSection n Θ₁ Θ₂) :
    hmsosPalmSectionDiagonalObservation observe K =
      (fun e => decide (e ∈ surfacePlaquetteImage (rootingT1Config K.val.val)),
        observe (Quotient.mk _ K.val)) := by
  apply Prod.ext
  · exact physicalPalmDiagonalObservation_representative observe _ K.val rfl
  · rfl

/-- The common-root section Gibbs measure has total mass one. -/
theorem hmsosPalmSectionMeasure_probability (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) : IsProbabilityMeasure (hmsosPalmSectionMeasure β n Θ₁ Θ₂) := by
  letI := hmsosPhysicalPalmSection_countable n Θ₁ Θ₂
  have hm : Measurable (@hmsosPalmSectionPhysicalPair n Θ₁ Θ₂) := measurable_of_countable _
  have hp := hmsosPhysicalCommonRootMeasure_probability β hβ n Θ₁ Θ₂
  rw [isProbabilityMeasure_iff]
  have h := congrArg (fun μ : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)) => μ Set.univ)
    (hmsosPalmSectionMeasure_map_pair β n Θ₁ Θ₂)
  simpa only [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    measure_univ] using h

/-- The actual finite-volume joint coupling of raw data and physical
heights. Both coordinates come from the same complete reference-rooted atom. -/
def hmsosPalmSectionJointMeasure (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    Measure (HmsosCommonDiagonalData × ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))) :=
  (hmsosPalmSectionMeasure β n Θ₁ Θ₂).map
    (fun K => (hmsosPalmSectionDiagonalObservation observe K, hmsosPalmSectionPhysicalPair K))

/-- The raw marginal is the exact conditioned diagonal Gibbs law. -/
theorem hmsosPalmSectionJointMeasure_fst (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (hmsosPalmSectionJointMeasure β observe).map Prod.fst =
      (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ observe)
        (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData) := by
  letI := hmsosPhysicalPalmSection_countable n Θ₁ Θ₂
  rw [hmsosPalmSectionJointMeasure, Measure.map_map measurable_fst (measurable_of_countable _)]
  exact hmsosPalmSectionMeasure_map_observation β hβ observe

/-- The physical marginal is the complete common-root physical Gibbs law. -/
theorem hmsosPalmSectionJointMeasure_snd (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (hmsosPalmSectionJointMeasure β observe).map Prod.snd =
      hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂ := by
  letI := hmsosPhysicalPalmSection_countable n Θ₁ Θ₂
  rw [hmsosPalmSectionJointMeasure, Measure.map_map measurable_snd (measurable_of_countable _)]
  exact hmsosPalmSectionMeasure_map_pair β n Θ₁ Θ₂

/-- Every almost-sure property of complete atoms transfers to their joint
coupling; this is the precise route for pathwise decoder identities. -/
theorem hmsosPalmSectionJointMeasure_ae_iff (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (P : HmsosCommonDiagonalData × ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)) → Prop)
    (hP : MeasurableSet {x | P x}) :
    (∀ᵐ x ∂hmsosPalmSectionJointMeasure β observe, P x) ↔
      ∀ᵐ K ∂hmsosPalmSectionMeasure β n Θ₁ Θ₂,
        P (hmsosPalmSectionDiagonalObservation observe K, hmsosPalmSectionPhysicalPair K) := by
  letI := hmsosPhysicalPalmSection_countable n Θ₁ Θ₂
  exact ae_map_iff (measurable_of_countable _).aemeasurable hP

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

### `hmsosPalmSection_out_commonShift`

```lean
theorem hmsosPalmSection_out_commonShift {n Θ₁ Θ₂ : ℕ+}
    (K : PhysicalPalmSection n Θ₁ Θ₂) :
    let q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ := Quotient.mk _ K.val
    ∃ k : ℤ,
      K.val.val = physicalHmsosTranslate (k, k, k) q.out.val ∧
      rootingT1Height K.val.val =
        physicalHmsosTranslate (k, k, k) (rootingT1Height q.out.val) ∧
      rootingT1Config K.val.val =
        physicalHmsosCubeTranslate (k, k, k) (rootingT1Config q.out.val)
```

### `hmsosPalmSectionDiagonalObservation_eq`

```lean
theorem hmsosPalmSectionDiagonalObservation_eq {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (K : PhysicalPalmSection n Θ₁ Θ₂) :
    hmsosPalmSectionDiagonalObservation observe K =
      (fun e => decide (e ∈ surfacePlaquetteImage (rootingT1Config K.val.val)),
        observe (Quotient.mk _ K.val))
```

### `hmsosPalmSectionMeasure_probability`

```lean
theorem hmsosPalmSectionMeasure_probability (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) : IsProbabilityMeasure (hmsosPalmSectionMeasure β n Θ₁ Θ₂)
```

### `hmsosPalmSectionJointMeasure`

```lean
def hmsosPalmSectionJointMeasure (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    Measure (HmsosCommonDiagonalData × ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))
```

### `hmsosPalmSectionJointMeasure_fst`

```lean
theorem hmsosPalmSectionJointMeasure_fst (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (hmsosPalmSectionJointMeasure β observe).map Prod.fst =
      (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ observe)
        (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData)
```

### `hmsosPalmSectionJointMeasure_snd`

```lean
theorem hmsosPalmSectionJointMeasure_snd (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (hmsosPalmSectionJointMeasure β observe).map Prod.snd =
      hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂
```

### `hmsosPalmSectionJointMeasure_ae_iff`

```lean
theorem hmsosPalmSectionJointMeasure_ae_iff (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (P : HmsosCommonDiagonalData × ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)) → Prop)
    (hP : MeasurableSet {x | P x}) :
    (∀ᵐ x ∂hmsosPalmSectionJointMeasure β observe, P x) ↔
      ∀ᵐ K ∂hmsosPalmSectionMeasure β n Θ₁ Θ₂,
        P (hmsosPalmSectionDiagonalObservation observe K, hmsosPalmSectionPhysicalPair K)
```
-/

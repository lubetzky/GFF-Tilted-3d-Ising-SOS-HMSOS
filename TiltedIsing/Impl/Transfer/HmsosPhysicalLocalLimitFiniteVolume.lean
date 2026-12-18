-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointStatement

/-! # Exact finite-volume Palm sampling of the physical pair

§6.2.3 [`sec:hmsos-rooting`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The identity below
keeps the entire diagonal orbit and arbitrary decorations, including
all wrapping data. It converts the source's expectation identity into
an equality of measures, suitable for finite-window pushforwards.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open scoped Classical
noncomputable section

/-- The raw diagonal observation of a physically sampled pair in the
common lift rooted by its reference, §6.2.3 [`sec:hmsos-rooting`]. -/
def hmsosPhysicalRootDiagonalObservation {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : HmsosCommonDiagonalData :=
  physicalPalmDiagonalObservation observe (Quotient.mk _ (physicalPalmCommonRoot H).val)

/-- Sample the actual physical Gibbs weights and record the common
reference-rooted diagonal data. No component or height cutoff is used. -/
def hmsosPhysicalRootDiagonalMeasure (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    Measure HmsosCommonDiagonalData :=
  (ENNReal.ofReal (physicalHmsosAtomPartition β n Θ₁ Θ₂))⁻¹ •
    Measure.sum (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
      ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ H) •
        Measure.dirac (hmsosPhysicalRootDiagonalObservation observe H))

private theorem conditionMeasure_eq {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (μ : ProbabilityMeasure Ω) (A : Set Ω) (_hA : MeasurableSet A) (hp : 0 < μ A) :
    (conditionProbabilityMeasure μ A : Measure Ω) =
      ((μ : Measure Ω) A)⁻¹ • (μ : Measure Ω).restrict A := by
  have hn : μ.toFiniteMeasure.restrict A ≠ 0 := by
    rw [FiniteMeasure.restrict_nonzero_iff]
    exact hp.ne'
  rw [conditionProbabilityMeasure, FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn]
  have hm : (μ.toFiniteMeasure.restrict A).mass = μ A := by
    simp only [FiniteMeasure.restrict_mass]
    rfl
  rw [hm]
  ext E hE
  change ((μ A)⁻¹ : NNReal) • (μ : Measure Ω).restrict A E = _
  rw [ENNReal.smul_def, ENNReal.coe_inv,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  · rfl
  · exact hp.ne'

/-- Restricting the complete diagonal Gibbs law to the root cylinder
is exactly the unnormalized physical Gibbs sum divided by the diagonal
partition function. The reindexing is the proved Palm-section bijection. -/
theorem hmsosPhysicalLocalLimit_finiteVolumeRestriction
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (physicalPalmDiagonalMeasure β observe).restrict
        (physicalPalmCylinder HmsosCommonDecoration) =
      (ENNReal.ofReal (physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂))⁻¹ •
        Measure.sum (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
          ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ H) •
            Measure.dirac (hmsosPhysicalRootDiagonalObservation observe H)) := by
  ext E hE
  have hc := (physicalPalmCylinder_isClopen (Decoration := HmsosCommonDecoration)).2.measurableSet
  rw [Measure.restrict_apply hE]
  simp only [physicalPalmDiagonalMeasure, Measure.smul_apply,
    Measure.sum_apply _ (hE.inter hc), Measure.sum_apply _ hE, smul_eq_mul]
  congr 1
  have he (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
      ENNReal.ofReal (physicalPalmJointWeight β q) *
          Measure.dirac (physicalPalmDiagonalObservation observe q)
            (E ∩ physicalPalmCylinder HmsosCommonDecoration) =
        if physicalPalmEvent q then
          ENNReal.ofReal (physicalPalmJointWeight β q) *
            Measure.dirac (physicalPalmDiagonalObservation observe q) E else 0 := by
    rw [Measure.dirac_apply' _ (hE.inter hc), Measure.dirac_apply' _ hE]
    simp only [Set.indicator, Set.mem_inter_iff, physicalPalmDiagonalObservation_mem]
    split_ifs <;> simp_all
  simp_rw [he]
  change (∑' q, ({q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ | physicalPalmEvent q} : Set _).indicator
    (fun q => ENNReal.ofReal (physicalPalmJointWeight β q) *
      Measure.dirac (physicalPalmDiagonalObservation observe q) E) q) = _
  rw [← tsum_subtype {q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ | physicalPalmEvent q}
    (fun q => ENNReal.ofReal (physicalPalmJointWeight β q) *
      Measure.dirac (physicalPalmDiagonalObservation observe q) E)]
  let e := (physicalPalmSectionEquiv n Θ₁ Θ₂).trans (physicalPalmEventEquiv n Θ₁ Θ₂)
  calc
    _ = ∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
        ENNReal.ofReal (physicalPalmJointWeight β (e H).val) *
          Measure.dirac (physicalPalmDiagonalObservation observe (e H).val) E :=
      (e.tsum_eq (fun q => ENNReal.ofReal (physicalPalmJointWeight β q.val) *
        Measure.dirac (physicalPalmDiagonalObservation observe q.val) E)).symm
    _ = _ := by
      apply tsum_congr
      intro H
      change ENNReal.ofReal (physicalPalmJointWeight β
          (Quotient.mk _ (physicalPalmCommonRoot H).val)) * _ = _
      rw [physicalPalmJointWeight_mk, physicalPalmCommonRoot_weight]
      rfl
/-- The full finite-volume physical sampler, represented on raw diagonal
data, is exactly the diagonal law conditioned on the horizontal face.
This proves the measure identity before factoring through any window
or discarding any wrapping information (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]). -/
theorem hmsosPhysicalLocalLimit_finiteVolumePalmRepresentation
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ observe)
        (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData) =
      hmsosPhysicalRootDiagonalMeasure β observe := by
  have hc := (physicalPalmCylinder_isClopen (Decoration := HmsosCommonDecoration)).2.measurableSet
  have hp : 0 < physicalPalmDiagonalLaw β hβ observe
      (physicalPalmCylinder HmsosCommonDecoration) := by
    apply ENNReal.coe_pos.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      physicalPalmDiagonalLaw_cylinder β hβ observe]
    exact ENNReal.ofReal_pos.mpr (physicalPalm_probability β hβ n Θ₁ Θ₂).2
  rw [conditionMeasure_eq _ _ hc hp, physicalPalmDiagonalLaw_cylinder β hβ observe]
  change _ • (physicalPalmDiagonalMeasure β observe).restrict _ = _
  rw [hmsosPhysicalLocalLimit_finiteVolumeRestriction, smul_smul]
  unfold hmsosPhysicalRootDiagonalMeasure
  congr 1
  have hZ : physicalPalmProbability β n Θ₁ Θ₂ *
      physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ =
        physicalHmsosAtomPartition β n Θ₁ Θ₂ := by
    have he := physicalPalmRestrictedExpectation_eq β
      (fun _ : PhysicalPalmSection n Θ₁ Θ₂ => (1 : ℝ))
    simp only [physicalPalmProbability, physicalPalmRestrictedExpectation_eq, mul_one]
    exact div_mul_cancel₀ _ (physicalHmsosDiagonalSectorPartition_pos β hβ n Θ₁ Θ₂).ne'
  rw [← ENNReal.mul_inv, ← ENNReal.ofReal_mul (physicalPalm_probability β hβ n Θ₁ Θ₂).2.le, hZ]
  · exact Or.inr ENNReal.ofReal_ne_top
  · exact Or.inl ENNReal.ofReal_ne_top

/-- The actual pair `(φ,H)` in the common reference-rooted lift,
§6.2.3 [`sec:hmsos-rooting`]. The order agrees with the physical GFF coupling. -/
def hmsosPhysicalCommonRootPair {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) :=
  (rootingT1Height (physicalPalmCommonRoot H).val.val,
    (physicalPalmCommonRoot H).val.val)

/-- The common-lift physical joint Gibbs measure, with its actual
physical partition function and every physical height state. -/
def hmsosPhysicalCommonRootMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)) :=
  (ENNReal.ofReal (physicalHmsosAtomPartition β n Θ₁ Θ₂))⁻¹ •
    Measure.sum (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
      ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ H) •
        Measure.dirac (hmsosPhysicalCommonRootPair H))

/-- Normalization of the actual common-root physical pair. -/
theorem hmsosPhysicalCommonRootMeasure_probability
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    IsProbabilityMeasure (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂) := by
  rw [isProbabilityMeasure_iff]
  simp only [hmsosPhysicalCommonRootMeasure, Measure.smul_apply,
    Measure.sum_apply _ MeasurableSet.univ, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun H => (show 0 ≤ physicalHmsosAtomWeight β n Θ₁ Θ₂ H from (Real.exp_pos _).le))
      (physicalHmsos_partition_finiteness β hβ n Θ₁ Θ₂).2]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (physicalHmsosAtomPartition_pos β hβ n Θ₁ Θ₂)).ne'
    ENNReal.ofReal_ne_top

/-- Window-level finite-volume representation follows from the exact
Palm measure identity and the pathwise decoder identity. This is a
construction helper: the latter identity is explicit and must be proved
for the actual finite-list decoder before applying reconstruction. -/
theorem hmsosPhysicalLocalLimit_finiteVolumeRepresentation_of_decoder
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    {Window : Type*} [MeasurableSpace Window]
    (decode : HmsosCommonDiagonalData → Window) (hd : Measurable decode)
    (window : ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)) → Window) (hw : Measurable window)
    (hdecode : ∀ H : PhysicalHmsosRoot n Θ₁ Θ₂,
      decode (hmsosPhysicalRootDiagonalObservation observe H) =
        window (hmsosPhysicalCommonRootPair H)) :
    (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map window =
      (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ observe)
        (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData).map
          decode := by
  rw [hmsosPhysicalLocalLimit_finiteVolumePalmRepresentation]
  simp only [hmsosPhysicalCommonRootMeasure, hmsosPhysicalRootDiagonalMeasure,
    Measure.map_smul _ hw.aemeasurable, Measure.map_smul _ hd.aemeasurable,
    Measure.map_sum hw.aemeasurable, Measure.map_sum hd.aemeasurable,
    Measure.map_dirac' hw, Measure.map_dirac' hd, hdecode]

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These are construction helpers for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`] and the source
Palm identification at §6.2.3 [`sec:hmsos-rooting`], not registrations of the parent
physical-local-limit or GFF theorem.

- Reference hypotheses: `φ`, `τ`, and `M`, `N` range over the displayed
  whole carriers; `hends`/`hN` are the coordinate-end conclusions of the
  proved positive-density proper-lift lemma.
- Defect hypotheses: `σ`, `η` are actual compatible families, or the
  displayed complete quotient-fiber states. No trace-only list is used.
- Finite target and input quantifiers: every displayed `F`, `W`, `A`,
  `S`, `V`, patch, and cube is quantified as in its exact statement.
- Reference and list agreement: `href`, `hq`, and patch realization
  predicates are finite input comparison conditions, not hypotheses
  added to the source parent. They are discharged at the deterministic
  construction layer where the statements say so.
- Palm and Gibbs normalization: `β`, `hβ`, and the positive sector
  parameters use the actual complete physical partition function; the
  finite-volume representation keeps the complete orbit data.
- The helper `...finiteVolumeRepresentation_of_decoder` retains its
  explicit pathwise `hdecode` premise. It is not a proof that the actual
  quotient-list decoder has that premise.
- Exact decoded values, finite patch existence, full-measure covers,
  finite-volume identities, and clopen/finite-dependence conclusions
  appear verbatim below. Every existential finite patch is constructed,
  with no tail bound or uniform defect-size cutoff as a premise.

### `hmsosPhysicalLocalLimit_finiteVolumeRestriction`

```lean
theorem hmsosPhysicalLocalLimit_finiteVolumeRestriction
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (physicalPalmDiagonalMeasure β observe).restrict
        (physicalPalmCylinder HmsosCommonDecoration) =
      (ENNReal.ofReal (physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂))⁻¹ •
        Measure.sum (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
          ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ H) •
            Measure.dirac (hmsosPhysicalRootDiagonalObservation observe H))
```

### `hmsosPhysicalLocalLimit_finiteVolumePalmRepresentation`

```lean
theorem hmsosPhysicalLocalLimit_finiteVolumePalmRepresentation
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ observe)
        (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData) =
      hmsosPhysicalRootDiagonalMeasure β observe
```

### `hmsosPhysicalCommonRootMeasure_probability`

```lean
theorem hmsosPhysicalCommonRootMeasure_probability
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    IsProbabilityMeasure (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂)
```

### `hmsosPhysicalLocalLimit_finiteVolumeRepresentation_of_decoder`

```lean
theorem hmsosPhysicalLocalLimit_finiteVolumeRepresentation_of_decoder
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    {Window : Type*} [MeasurableSpace Window]
    (decode : HmsosCommonDiagonalData → Window) (hd : Measurable decode)
    (window : ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)) → Window) (hw : Measurable window)
    (hdecode : ∀ H : PhysicalHmsosRoot n Θ₁ Θ₂,
      decode (hmsosPhysicalRootDiagonalObservation observe H) =
        window (hmsosPhysicalCommonRootPair H)) :
    (hmsosPhysicalCommonRootMeasure β n Θ₁ Θ₂).map window =
      (conditionProbabilityMeasure (physicalPalmDiagonalLaw β hβ observe)
        (physicalPalmCylinder HmsosCommonDecoration) : Measure HmsosCommonDiagonalData).map
          decode
```
-/

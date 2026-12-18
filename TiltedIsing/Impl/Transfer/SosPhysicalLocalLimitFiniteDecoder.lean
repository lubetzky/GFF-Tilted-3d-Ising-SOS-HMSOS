-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitPalm

/-! # Complete-atom representation of the SOS decoder

§6.4 [`sec:sos-physical-limit`]. After conditioning on the source
horizontal-face cylinder, diagonal and physical observations have the
same normalized weights on the full physical height atoms.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped ENNReal

noncomputable section

private theorem sosPalmPartition_mul (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    physicalSosPalmProbability β n Θ₁ Θ₂ * physicalSosDiagonalPartition β n Θ₁ Θ₂ =
      physicalSosAtomPartition β n Θ₁ Θ₂ := by
  rw [(physicalSosPalm_probability β hβ n Θ₁ Θ₂).1,
    ← (physicalSos_strip_ratio β hβ n Θ₁ Θ₂).2]

/-- The conditioned diagonal observation written using the physical
normalizer and every physical Gibbs atom. -/
theorem sosPhysicalConditionedDiagonalMeasure_eq
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    {Decoration : Type*} [TopologicalSpace Decoration]
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [Nonempty (PhysicalPalmDiagonalData Decoration)]
    (observe : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    (conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβ observe)
        (physicalPalmCylinder Decoration) : Measure (PhysicalPalmDiagonalData Decoration)) =
      (ENNReal.ofReal (physicalSosAtomPartition β n Θ₁ Θ₂))⁻¹ •
        Measure.sum (fun S : PhysicalSosRoot n Θ₁ Θ₂ =>
          ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂ S) •
            Measure.dirac (sosPhysicalRootDiagonalObservation observe S)) := by
  let μ := sosPhysicalDiagonalLaw β hβ observe
  let A := physicalPalmCylinder Decoration
  have hm : (μ : Measure _) A = ENNReal.ofReal (physicalSosPalmProbability β n Θ₁ Θ₂) :=
    sosPhysicalDiagonalMeasure_palm_mass β hβ observe
  have hp : 0 < physicalSosPalmProbability β n Θ₁ Θ₂ :=
    (physicalSosPalm_probability β hβ n Θ₁ Θ₂).2
  have hA : 0 < μ A := by
    apply ENNReal.coe_pos.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hm]
    exact ENNReal.ofReal_pos.mpr hp
  have hn : μ.toFiniteMeasure.restrict A ≠ 0 := by
    rw [FiniteMeasure.restrict_nonzero_iff]
    exact hA.ne'
  change ((μ.toFiniteMeasure.restrict A).normalize :
    Measure (PhysicalPalmDiagonalData Decoration)) = _
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn]
  have hmass : ((μ.toFiniteMeasure.restrict A).mass : ENNReal) = (μ : Measure _) A := by
    rw [FiniteMeasure.restrict_mass, ProbabilityMeasure.toFiniteMeasure_apply,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [ENNReal.smul_def, ENNReal.coe_inv ((FiniteMeasure.mass_nonzero_iff _).mpr hn), hmass, hm]
  change _ • (sosPhysicalDiagonalMeasure β observe).restrict A = _
  rw [sosPhysicalDiagonalMeasure_palm_restrict, smul_smul, ← ENNReal.mul_inv,
    ← ENNReal.ofReal_mul hp.le, sosPalmPartition_mul β hβ]
  · exact Or.inr ENNReal.ofReal_ne_top
  · exact Or.inl ENNReal.ofReal_ne_top

/-- An every-atom decoder gives the exact finite-volume law identity
required. The pathwise hypothesis includes every wrapping atom. -/
theorem sosPhysicalWindowLaw_eq_map_of_atomDecoder
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    {Decoration : Type*} [TopologicalSpace Decoration]
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [Nonempty (PhysicalPalmDiagonalData Decoration)]
    (observe : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration) (F : Finset HexCoord)
    (decode : PhysicalPalmDiagonalData Decoration → ({z : HexCoord // z ∈ F} → ℤ × ℤ × ℤ))
    (hd : Measurable decode)
    (hdecode : ∀ S : PhysicalSosRoot n Θ₁ Θ₂,
      decode (sosPhysicalRootDiagonalObservation observe S) =
        sosPhysicalTripleWindow F (sosPhysicalTripleOfAtom S)) :
    ((sosPhysicalTripleLaw β hβ n Θ₁ Θ₂).map (sosPhysicalTripleWindow F) : Measure _) =
      (conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβ observe)
        (physicalPalmCylinder Decoration) : Measure (PhysicalPalmDiagonalData Decoration)).map decode := by
  rw [ProbabilityMeasure.toMeasure_map, sosPhysicalConditionedDiagonalMeasure_eq]
  simp only [Measure.map_smul _ hd.aemeasurable, Measure.map_sum hd.aemeasurable,
    Measure.map_dirac' hd, hdecode]
  change (sosPhysicalTripleMeasure β n Θ₁ Θ₂).map _ = _
  unfold sosPhysicalTripleMeasure TiltedIsing.gibbsLaw
  have hw := (sosPhysicalTripleWindow_continuous F).measurable
  simp only [Measure.map_smul _ hw.aemeasurable, Measure.map_sum hw.aemeasurable,
    Measure.map_dirac' hw]
  change (∑' S : PhysicalSosRoot n Θ₁ Θ₂,
    ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂ S))⁻¹ • _ = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun S : PhysicalSosRoot n Θ₁ Θ₂ =>
    (show 0 ≤ physicalSosAtomWeight β n Θ₁ Θ₂ S from (Real.exp_pos _).le))
    (physicalSos_partition_summable β hβ n Θ₁ Θ₂)]
  rfl

/-- Full physical SOS atoms are countable by positive Gibbs summability. -/
theorem sosPhysicalRoot_countable (n Θ₁ Θ₂ : ℕ+) : Countable (PhysicalSosRoot n Θ₁ Θ₂) := by
  have hs := physicalSos_partition_summable 1 (by norm_num) n Θ₁ Θ₂
  change Summable (physicalSosAtomWeight 1 n Θ₁ Θ₂) at hs
  have he : Function.support (physicalSosAtomWeight 1 n Θ₁ Θ₂) = Set.univ := by
    ext S
    simp [Function.support, physicalSosAtomWeight, Real.exp_ne_zero]
  exact Set.countable_univ_iff.mp (he ▸ hs.countable_support)

/-- Extend an atomwise consistent finite observation by a measurable
background decoder, as needed on the cylinder patches. -/
theorem sosPhysicalWindowDecoder_exists_of_atom_consistency
    {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [MeasurableSingletonClass (PhysicalPalmDiagonalData Decoration)]
    (observe : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration) (F : Finset HexCoord)
    (background : PhysicalPalmDiagonalData Decoration → ({z : HexCoord // z ∈ F} → ℤ × ℤ × ℤ))
    (hb : Measurable background)
    (hconsistent : ∀ S T : PhysicalSosRoot n Θ₁ Θ₂,
      sosPhysicalRootDiagonalObservation observe S = sosPhysicalRootDiagonalObservation observe T →
        sosPhysicalTripleWindow F (sosPhysicalTripleOfAtom S) =
          sosPhysicalTripleWindow F (sosPhysicalTripleOfAtom T)) :
    ∃ decode : PhysicalPalmDiagonalData Decoration → ({z : HexCoord // z ∈ F} → ℤ × ℤ × ℤ),
      Measurable decode ∧ ∀ S : PhysicalSosRoot n Θ₁ Θ₂,
        decode (sosPhysicalRootDiagonalObservation observe S) =
          sosPhysicalTripleWindow F (sosPhysicalTripleOfAtom S) := by
  classical
  letI := sosPhysicalRoot_countable n Θ₁ Θ₂
  let obs := sosPhysicalRootDiagonalObservation observe
  let decode (ω : PhysicalPalmDiagonalData Decoration) :=
    if h : ∃ S, obs S = ω then sosPhysicalTripleWindow F (sosPhysicalTripleOfAtom h.choose)
    else background ω
  refine ⟨decode, hb.measurable_of_countable_ne ((Set.countable_range obs).mono ?_), ?_⟩
  · intro ω hω
    by_contra hn
    have h : ¬ ∃ S, obs S = ω := hn
    change background ω ≠ decode ω at hω
    exact hω (by unfold decode; rw [dif_neg h])
  · intro S
    have h : ∃ T, obs T = obs S := ⟨S, rfl⟩
    exact (dif_pos h).trans (hconsistent h.choose S h.choose_spec)

end
end TiltedIsing.Impl.Transfer
end

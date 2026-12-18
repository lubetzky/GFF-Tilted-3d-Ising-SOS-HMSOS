-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalDiagonalLaw
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionConditioning

/-! # SOS finite-volume Palm representation

§6.4 [`sec:sos-physical-limit`]. The conditional law on the
horizontal-face cylinder is the original physical Gibbs sum observed
on diagonal data. The section equivalence reindexes the entire atoms.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- Observation of a physical SOS atom in its common reference lift. -/
def sosPhysicalRootDiagonalObservation {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    (observe : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (S : PhysicalSosRoot n Θ₁ Θ₂) : PhysicalPalmDiagonalData Decoration :=
  sosPhysicalDiagonalObservation observe (Quotient.mk _ (physicalSosPalmCommonRoot S).1)

/-- Conditioning on the horizontal face keeps exactly the physical
atoms with the common reference rerooting. -/
theorem sosPhysicalDiagonalMeasure_palm_restrict
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*} [TopologicalSpace Decoration]
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (observe : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    (sosPhysicalDiagonalMeasure β observe).restrict (physicalPalmCylinder Decoration) =
      (ENNReal.ofReal (physicalSosDiagonalPartition β n Θ₁ Θ₂))⁻¹ •
        Measure.sum (fun S : PhysicalSosRoot n Θ₁ Θ₂ =>
          ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂ S) •
            Measure.dirac (sosPhysicalRootDiagonalObservation observe S)) := by
  ext E hE
  have hc := (physicalPalmCylinder_isClopen (Decoration := Decoration)).2.measurableSet
  rw [Measure.restrict_apply hE]
  simp only [sosPhysicalDiagonalMeasure, Measure.smul_apply, Measure.sum_apply _ (hE.inter hc),
    Measure.sum_apply _ hE, smul_eq_mul]
  congr 1
  have he (q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂) :
      ENNReal.ofReal (physicalSosDiagonalWeight β q) *
          Measure.dirac (sosPhysicalDiagonalObservation observe q)
            (E ∩ physicalPalmCylinder Decoration) =
        if physicalSosPalmEvent q then
          ENNReal.ofReal (physicalSosDiagonalWeight β q) *
            Measure.dirac (sosPhysicalDiagonalObservation observe q) E else 0 := by
    rw [Measure.dirac_apply' _ (hE.inter hc), Measure.dirac_apply' _ hE]
    simp only [Set.indicator, Set.mem_inter_iff, sosPhysicalDiagonalObservation_mem_palm]
    split_ifs <;> simp_all
  simp_rw [he]
  change (∑' q, ({q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ | physicalSosPalmEvent q} : Set _).indicator
    (fun q => ENNReal.ofReal (physicalSosDiagonalWeight β q) *
      Measure.dirac (sosPhysicalDiagonalObservation observe q) E) q) = _
  rw [← tsum_subtype {q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ | physicalSosPalmEvent q}
    (fun q => ENNReal.ofReal (physicalSosDiagonalWeight β q) *
      Measure.dirac (sosPhysicalDiagonalObservation observe q) E)]
  let e := (physicalSosPalmSectionEquiv n Θ₁ Θ₂).trans (physicalSosPalmEventEquiv n Θ₁ Θ₂)
  calc
    _ = ∑' S : PhysicalSosRoot n Θ₁ Θ₂,
        ENNReal.ofReal (physicalSosDiagonalWeight β (e S).val) *
          Measure.dirac (sosPhysicalDiagonalObservation observe (e S).val) E :=
      (e.tsum_eq (fun q => ENNReal.ofReal (physicalSosDiagonalWeight β q.val) *
        Measure.dirac (sosPhysicalDiagonalObservation observe q.val) E)).symm
    _ = _ := by
      apply tsum_congr
      intro S
      change ENNReal.ofReal (physicalSosDiagonalWeight β
          (Quotient.mk _ (physicalSosPalmCommonRoot S).1)) * _ = _
      rw [physicalSosDiagonalWeight_mk, physicalSosPalmCommonRoot_weight]
      rfl

/-- The Palm cylinder has its exact finite-volume mass `n² / N₀`. -/
theorem sosPhysicalDiagonalMeasure_palm_mass (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*} [TopologicalSpace Decoration]
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (observe : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    sosPhysicalDiagonalMeasure β observe (physicalPalmCylinder Decoration) =
      ENNReal.ofReal (physicalSosPalmProbability β n Θ₁ Θ₂) := by
  rw [← Measure.restrict_apply_univ, sosPhysicalDiagonalMeasure_palm_restrict]
  simp only [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun S =>
    (show 0 ≤ physicalSosAtomWeight β n Θ₁ Θ₂ S from (Real.exp_pos _).le))
    (physicalSos_partition_summable β hβ n Θ₁ Θ₂)]
  unfold physicalSosPalmProbability
  rw [physicalSosPalmRestrictedExpectation_eq]
  simp only [mul_one]
  change _ = ENNReal.ofReal (physicalSosAtomPartition β n Θ₁ Θ₂ /
    physicalSosDiagonalPartition β n Θ₁ Θ₂)
  have hp := physicalSos_partition_pos β hβ n Θ₁ Θ₂
  have hs := (physicalSos_strip_ratio β hβ n Θ₁ Θ₂).2
  rw [hs] at hp
  have hz := (mul_pos_iff.mp hp).resolve_right (fun h => (not_lt_of_ge (by positivity)) h.1) |>.2
  rw [ENNReal.ofReal_div_of_pos hz, div_eq_mul_inv, mul_comm]
  rfl

/-- Pull a diagonal event bound back to a physical event using the
horizontal-face weight and a pathwise inclusion on every SOS atom.
The diagonal event is evaluated before conditioning. -/
theorem sosPhysicalTripleMeasure_event_le_of_palm
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    {Decoration : Type*} [TopologicalSpace Decoration]
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (observe : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (E : Set SosPhysicalTriple) (hE : MeasurableSet E)
    (D : Set (PhysicalPalmDiagonalData Decoration)) (hD : MeasurableSet D)
    (hsub : ∀ S : PhysicalSosRoot n Θ₁ Θ₂, sosPhysicalTripleOfAtom S ∈ E →
      sosPhysicalRootDiagonalObservation observe S ∈ D) :
    sosPhysicalTripleMeasure β n Θ₁ Θ₂ E ≤
      (ENNReal.ofReal (physicalSosPalmProbability β n Θ₁ Θ₂))⁻¹ *
        sosPhysicalDiagonalMeasure β observe D := by
  let w (S : PhysicalSosRoot n Θ₁ Θ₂) := ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂ S)
  let Z := ENNReal.ofReal (physicalSosAtomPartition β n Θ₁ Θ₂)
  let Z' := ENNReal.ofReal (physicalSosDiagonalPartition β n Θ₁ Θ₂)
  let P := ENNReal.ofReal (physicalSosPalmProbability β n Θ₁ Θ₂)
  have hP : 0 < physicalSosPalmProbability β n Θ₁ Θ₂ :=
    (physicalSosPalm_probability β hβ n Θ₁ Θ₂).2
  have hZ : P * Z' = Z := by
    have h := physicalSosPalm_probability β hβ n Θ₁ Θ₂
    dsimp [P, Z', Z]
    rw [← ENNReal.ofReal_mul hP.le, h.1, ← (physicalSos_strip_ratio β hβ n Θ₁ Θ₂).2]
  have hnormal : Z⁻¹ = P⁻¹ * Z'⁻¹ := by
    rw [← hZ, ENNReal.mul_inv]
    · exact Or.inr ENNReal.ofReal_ne_top
    · exact Or.inl ENNReal.ofReal_ne_top
  have hphys : sosPhysicalTripleMeasure β n Θ₁ Θ₂ E =
      Z⁻¹ * ∑' S : PhysicalSosRoot n Θ₁ Θ₂,
        w S * Measure.dirac (sosPhysicalTripleOfAtom S) E := by
    unfold sosPhysicalTripleMeasure TiltedIsing.gibbsLaw
    simp only [Measure.smul_apply, Measure.sum_apply _ hE, smul_eq_mul]
    change (∑' S, w S)⁻¹ * _ = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun S =>
      (show 0 ≤ physicalSosAtomWeight β n Θ₁ Θ₂ S from (Real.exp_pos _).le))
      (physicalSos_partition_summable β hβ n Θ₁ Θ₂)]
    rfl
  have hrest :
      (sosPhysicalDiagonalMeasure β observe).restrict (physicalPalmCylinder Decoration) D =
      Z'⁻¹ * ∑' S : PhysicalSosRoot n Θ₁ Θ₂,
        w S * Measure.dirac (sosPhysicalRootDiagonalObservation observe S) D := by
    rw [sosPhysicalDiagonalMeasure_palm_restrict]
    simp only [Measure.smul_apply, Measure.sum_apply _ hD, smul_eq_mul]
    rfl
  calc
    _ ≤ P⁻¹ * (sosPhysicalDiagonalMeasure β observe).restrict (physicalPalmCylinder Decoration) D := by
      rw [hphys, hnormal, hrest, mul_assoc]
      gcongr with S
      rw [Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hD]
      by_cases he : sosPhysicalTripleOfAtom S ∈ E
      · simp [he, hsub S he]
      · simp [he]
    _ ≤ _ := mul_le_mul_right (Measure.restrict_le_self D) _

end
end TiltedIsing.Impl.Transfer
end

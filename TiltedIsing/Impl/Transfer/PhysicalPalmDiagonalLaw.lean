-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalPalmCylinder
public import TiltedIsing.Impl.Transfer.PhysicalPalmSlopeProbability
public import TiltedIsing.Impl.Transfer.PhysicalHmsosLawNode

/-! # The actual decorated diagonal Gibbs law
§6.2.3 [`sec:hmsos-rooting`]. The measure below samples the complete diagonal orbit
with its Boltzmann weight and records its reference matching and decoration.
No positivity of a limiting cylinder is assumed. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge Filter MeasureTheory Topology
noncomputable section
open scoped Classical

/-- The matching coordinates of the reference and any decoration of the
complete diagonal orbit (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalPalmDiagonalObservation {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    (decorate : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) : PhysicalPalmDiagonalData Decoration :=
  (fun e => decide (e ∈ surfacePlaquetteImage (rootingT1Config q.out.1)), decorate q)

/-- Recording the reference matching identifies the actual horizontal-face
event with the clopen origin cylinder (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalPalmDiagonalObservation_mem {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    (decorate : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    physicalPalmDiagonalObservation decorate q ∈ physicalPalmCylinder Decoration ↔
      physicalPalmEvent q := by
  simp only [physicalPalmDiagonalObservation, physicalPalmCylinder, Set.mem_setOf_eq,
    decide_eq_true_eq]
  rw [← physicalPalmEvent_iff_projectedFace, Quotient.out_eq]

/-- The joint law `Q_{β,Γ}` evaluated on decorated diagonal configurations,
§6.2.3 [`sec:hmsos-rooting`]. The sum includes every complete-fiber state. -/
def physicalPalmDiagonalMeasure (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (decorate : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    Measure (PhysicalPalmDiagonalData Decoration) :=
  (ENNReal.ofReal (physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂))⁻¹ •
    Measure.sum (fun q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ =>
      ENNReal.ofReal (physicalPalmJointWeight β q) •
        Measure.dirac (physicalPalmDiagonalObservation decorate q))

/-- The complete diagonal normalizer is positive (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosDiagonalSectorPartition_pos (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) : 0 < physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
  have h := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.2.2
  have hp := physicalHmsosAtomPartition_pos β hβ n Θ₁ Θ₂
  rw [h] at hp
  have hc : 0 < (physicalHmsosVerticalVolumePeriod n : ℝ) /
      (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ) := by
    dsimp [physicalHmsosVerticalVolumePeriod,physicalHmsosDiagonalVolumePeriod]
    positivity
  exact (mul_pos_iff.mp hp).resolve_right (fun h => (not_lt_of_ge hc.le) h.1) |>.2

/-- The actual decorated joint Gibbs law is normalized, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalmDiagonalMeasure_probability (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (decorate : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    IsProbabilityMeasure (physicalPalmDiagonalMeasure β decorate) := by
  rw [isProbabilityMeasure_iff]
  simp only [physicalPalmDiagonalMeasure, Measure.smul_apply,
    Measure.sum_apply _ MeasurableSet.univ, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by
    rw [← Quotient.out_eq q,physicalPalmJointWeight_mk]
    exact (Real.exp_pos _).le) (physicalPalmJointWeight_sum β hβ n Θ₁ Θ₂).1,
    (physicalPalmJointWeight_sum β hβ n Θ₁ Θ₂).2]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (physicalHmsosDiagonalSectorPartition_pos β hβ n Θ₁ Θ₂)).ne'
    ENNReal.ofReal_ne_top

/-- `Q_{β,Γ}` as a probability measure, with its actual complete-fiber weights
and arbitrary recorded decoration (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalPalmDiagonalLaw (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (decorate : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    ProbabilityMeasure (PhysicalPalmDiagonalData Decoration) :=
  ⟨physicalPalmDiagonalMeasure β decorate,physicalPalmDiagonalMeasure_probability β hβ decorate⟩

/-- The cylinder marginal of the actual joint law is the Palm probability
computed from physical root counting, eq. (6.12) [`eq:physical-palm-probability`]. -/
theorem physicalPalmDiagonalLaw_cylinder (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*} [TopologicalSpace Decoration]
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (decorate : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    (physicalPalmDiagonalLaw β hβ decorate : Measure _)
        (physicalPalmCylinder Decoration) =
      ENNReal.ofReal (physicalPalmProbability β n Θ₁ Θ₂) := by
  have hm := physicalPalmCylinder_isClopen (Decoration := Decoration) |>.2.measurableSet
  change (physicalPalmDiagonalMeasure β decorate) _ = _
  simp only [physicalPalmDiagonalMeasure,Measure.smul_apply,Measure.sum_apply _ hm,
    smul_eq_mul]
  have he (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
      ENNReal.ofReal (physicalPalmJointWeight β q) *
        Measure.dirac (physicalPalmDiagonalObservation decorate q) (physicalPalmCylinder Decoration) =
      if physicalPalmEvent q then ENNReal.ofReal (physicalPalmJointWeight β q) else 0 := by
    rw [Measure.dirac_apply' _ hm]
    simp only [Set.indicator, physicalPalmDiagonalObservation_mem]
    split_ifs <;> simp_all
  simp_rw [he]
  change _ * (∑' q, ({q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ | physicalPalmEvent q} : Set _).indicator
    (fun q => ENNReal.ofReal (physicalPalmJointWeight β q)) q) = _
  rw [← tsum_subtype {q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ | physicalPalmEvent q}
    (fun q => ENNReal.ofReal (physicalPalmJointWeight β q))]
  have hs := (physicalPalmJointWeight_sum β hβ n Θ₁ Θ₂).1.subtype
    (physicalPalmEvent (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))
  have hsum : ENNReal.ofReal (∑' q : {q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ //
      physicalPalmEvent q}, physicalPalmJointWeight β q.1) =
      ∑' q : {q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ // physicalPalmEvent q},
        ENNReal.ofReal (physicalPalmJointWeight β q.1) := by
    apply ENNReal.ofReal_tsum_of_nonneg
    · intro q
      rw [← Quotient.out_eq q.1,physicalPalmJointWeight_mk]
      exact (Real.exp_pos _).le
    · exact hs
  trans (ENNReal.ofReal (physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂))⁻¹ *
    ENNReal.ofReal (∑' q : {q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ //
      physicalPalmEvent q}, physicalPalmJointWeight β q.1)
  · exact congrArg (fun x => (ENNReal.ofReal
      (physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂))⁻¹ * x) hsum.symm
  unfold physicalPalmProbability physicalPalmRestrictedExpectation
  simp only [mul_one]
  rw [ENNReal.ofReal_div_of_pos (physicalHmsosDiagonalSectorPartition_pos β hβ n Θ₁ Θ₂),
    div_eq_mul_inv,mul_comm]

end
end TiltedIsing.Impl.Transfer

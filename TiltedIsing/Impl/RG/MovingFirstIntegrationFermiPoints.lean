-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGeometry
public import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity
import Mathlib.Tactic

/-! # Moving Fermi points for the first-step interaction

Lemma 5.27 [`lem:moving-first-integration`]. The first-step kernel uses the same pair of Fermi
points as the dressed dispersion in the exact Gaussian substitution.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The paired chart centers of the source moving fast family. -/
@[expose] noncomputable def movingFirstStepFermiPoints
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar) (ω : Fin 2) : ℝ × ℝ :=
  Complex.equivRealProd (physicalDispersionPoint (sourceFastSetup F y) ω)

private theorem movingFirstStepFermiPoints_chart
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar) :
    movingFirstStepFermiPoints F y 0 = Complex.equivRealProd
      (dressedDispersionFamilyChartPoint F.toSmall.source.chart F.toSmall.s₀ y.val) ∧
    movingFirstStepFermiPoints F y 1 = Complex.equivRealProd
      (-dressedDispersionFamilyChartPoint F.toSmall.source.chart F.toSmall.s₀ y.val) := by
  constructor <;> simp [movingFirstStepFermiPoints, sourceFastSetup, physicalDispersionPoint,
    physicalDispersionPlusPoint, dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
    dressedDispersionFamilyChartPoint, DressedDispersionSourceFastFamily.toSmall,
    DressedDispersionSourceFamilySmall.toSourceFamily, DressedDispersionSourceFamilySmall.sourceParameter]

/-- For each flavor the literal chart center is continuous in the
moving physical parameter. -/
theorem movingFirstStepFermiPoints_continuous
    (F : DressedDispersionSourceFastFamily) (ω : Fin 2) :
    Continuous fun y => movingFirstStepFermiPoints F y ω := by
  have he : Continuous (Complex.equivRealProd : ℂ → ℝ × ℝ) :=
    Complex.continuous_re.prodMk Complex.continuous_im
  fin_cases ω
  · change Continuous (fun y => movingFirstStepFermiPoints F y 0)
    simp_rw [(movingFirstStepFermiPoints_chart F _).1]
    exact he.comp F.toSmall.plusPoint_continuous
  · change Continuous (fun y => movingFirstStepFermiPoints F y 1)
    simp_rw [(movingFirstStepFermiPoints_chart F _).2]
    exact he.comp F.toSmall.minusPoint_continuous

private theorem movingFirstStep_torusDistance_symm (q p : ℝ × ℝ) :
    momentumTorusDistance q p = momentumTorusDistance p q := by
  unfold momentumTorusDistance
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨m, n, rfl⟩ <;>
    refine ⟨-m, -n, ?_⟩ <;>
    push_cast <;> unfold momentumNorm <;> congr 1 <;> ring

/-- One positive chart radius keeps the two moving Fermi
balls separated at every parameter of the first-step family. -/
theorem movingFirstStepFermiPoints_separated
    (F : DressedDispersionSourceFastFamily) :
    ∃ r : {r : ℝ // 0 < r}, ∀ y ω ω', ω ≠ ω' →
      2 * r.val < momentumTorusDistance (movingFirstStepFermiPoints F y ω)
        (movingFirstStepFermiPoints F y ω') := by
  obtain ⟨δ, hδ, hsep⟩ := F.toSmall.uniformZeroSeparation
  refine ⟨⟨δ/4, by positivity⟩, ?_⟩
  intro y ω ω' hne
  have h := hsep y
  rw [← (movingFirstStepFermiPoints_chart F y).1,
    ← (movingFirstStepFermiPoints_chart F y).2] at h
  fin_cases ω <;> fin_cases ω'
  · exact (hne rfl).elim
  · exact (show 2 * (δ/4) < δ by linarith).trans_le h
  · rw [movingFirstStep_torusDistance_symm]
    exact (show 2 * (δ/4) < δ by linarith).trans_le h
  · exact (hne rfl).elim

/-- The minus chart center is the reflection of the plus center. -/
theorem movingFirstStepFermiPoints_neg (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar) :
    movingFirstStepFermiPoints F y 1 = -movingFirstStepFermiPoints F y 0 := by
  rw [(movingFirstStepFermiPoints_chart F y).1, (movingFirstStepFermiPoints_chart F y).2]
  ext <;> simp [Complex.equivRealProd]

end TiltedIsing.Impl.RG

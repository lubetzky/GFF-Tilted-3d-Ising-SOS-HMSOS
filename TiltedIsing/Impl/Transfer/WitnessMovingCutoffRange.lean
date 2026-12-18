-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynMoving
import TiltedIsing.Impl.RG.DressedDispersionFamilyFastTorusZero
import Mathlib.Tactic

/-! # Range of the matched moving cutoff on the momentum torus -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem minusAdaptedCutoff_eq (B : DressedDispersionFamilyChartData)
    (s : {x : ℝ // 0 < x}) (z : PhysicalChartParameter) (q : ℝ × ℝ) :
    dressedDispersionFamilyMinusAdaptedCutoff B s z q =
      dressedDispersionFamilyAdaptedCutoff B s z q := by
  let ell := dressedDispersionFamilyChartCoefficient B s z
  let plus := dressedChartMatrixApply (dressedChartCoordinateMatrix ell) q
  let minus := dressedChartMatrixApply
    (dressedChartCoordinateMatrix (-star ell.1, -star ell.2)) q
  have hm : minus = (-plus.1, plus.2) := by
    ext <;> simp [minus, plus, dressedChartMatrixApply, dressedChartCoordinateMatrix,
      Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring
  apply B.chi_radial
  change momentumNorm (minus.1 / s.1, minus.2 / s.1) =
    momentumNorm (plus.1 / s.1, plus.2 / s.1)
  rw [hm]
  unfold momentumNorm
  congr 1 <;> ring

private theorem fixedChart_of_addPeriod (B : DressedDispersionFamilyChartData)
    (ω : Fin 2) (ρ : ℝ) (k : ℝ × ℝ) (m n : ℤ)
    (hk : k ∈ dressedDispersionFamilyFixedTorusChart B ω ρ) :
    k + dressedDispersionFamilyPeriod m n ∈ dressedDispersionFamilyFixedTorusChart B ω ρ := by
  obtain ⟨a, b, h⟩ := hk
  refine ⟨a + m, b + n, ?_⟩
  convert h using 2
  ext <;> simp [dressedDispersionFamilyPeriod, Int.cast_add] <;> ring

/-- The two chart terms of the source's cutoff at eq. (5.21) [`eq:physical-dispersion`] cannot
both be nonzero, even when a chart crosses the torus seam. -/
theorem witnessMovingCutoff_chartDisjoint (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (p : ℝ × ℝ) :
    let P := sourceFastSetup F z
    let q := fun ω : Fin 2 => physicalTorusChartDifference p (physicalDispersionPointCoordinates P ω)
    physicalDispersionAdaptedCutoff P (q 0) = 0 ∨
      physicalDispersionAdaptedCutoff P (q 1) = 0 := by
  dsimp only
  let S := F.toSmall
  let P := sourceFastSetup F z
  let C := dressedSourceChartControl F.source
  let k := fun ω => physicalDispersionPointCoordinates P ω
  let q := fun ω => physicalTorusChartDifference p (k ω)
  have hscale := (dressedDispersionSourceSmallScale_spec F.source).2.1.trans
    (dressedSourceContinuityEpsilon_spec F.source).2.1
  have hs : S.s₀.1 ≤ C.scaleBound := S.s₀_small.trans hscale
  have hb : S.bStar ≤ C.scaleBound := S.bStar_small.trans hscale
  have hcut (v : ℝ × ℝ) : physicalDispersionAdaptedCutoff P v =
      dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ z.1 v :=
    dressedDispersionSourceFamilySetup_cutoff_eq S.toSourceFamily (S.sourceParameter z) v
  have htransport (ω : Fin 2)
      (h : k ω + q ω ∈ dressedDispersionFamilyFixedTorusChart F.source.chart ω
        C.fixedChartRadius) :
      p ∈ dressedDispersionFamilyFixedTorusChart F.source.chart ω C.fixedChartRadius := by
    obtain ⟨m, n, hm⟩ := physicalTorusChartDifference_reconstruct_shell p (k ω)
    change p = k ω + q ω + dressedDispersionFamilyPeriod m n at hm
    rw [hm]
    exact fixedChart_of_addPeriod _ _ _ _ _ _ h
  by_contra! h
  change physicalDispersionAdaptedCutoff P (q 0) ≠ 0 ∧
    physicalDispersionAdaptedCutoff P (q 1) ≠ 0 at h
  rw [hcut, hcut, ← minusAdaptedCutoff_eq F.source.chart S.s₀ z.1 (q 1)] at h
  have hp := C.plusSupportInFixedChart S.s₀.1 S.s₀.2 hs
    S.bStar S.bStar_pos hb z.1 z.2 (q 0) h.1
  have hm := C.minusSupportInFixedChart S.s₀.1 S.s₀.2 hs
    S.bStar S.bStar_pos hb z.1 z.2 (q 1) h.2
  exact (Set.disjoint_left.mp C.fixedChartsDisjoint) (htransport 0 hp) (htransport 1 hm)

/-- Consequently the full moving cutoff is a valid Gaussian convolution
fraction, including at all boundary-character shifted grid points. -/
theorem witnessMovingCutoff_mem_Icc (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (p : ℝ × ℝ) :
    physicalDispersionCutoff (sourceFastSetup F z) p ∈ Set.Icc (0 : ℝ) 1 := by
  let P := sourceFastSetup F z
  let q := fun ω : Fin 2 => physicalTorusChartDifference p (physicalDispersionPointCoordinates P ω)
  have h (ω : Fin 2) : physicalDispersionAdaptedCutoff P (q ω) ∈ Set.Icc (0 : ℝ) 1 :=
    dressedDispersionSourceData_cutoff_bounds F.source _
  change physicalDispersionAdaptedCutoff P (q 0) + physicalDispersionAdaptedCutoff P (q 1) ∈ _
  rcases witnessMovingCutoff_chartDisjoint F z p with h₀ | h₁
  · rw [show physicalDispersionAdaptedCutoff P (q 0) = 0 from h₀, zero_add]
    exact h 1
  · rw [show physicalDispersionAdaptedCutoff P (q 1) = 0 from h₁, add_zero]
    exact h 0

end TiltedIsing.Impl.Transfer


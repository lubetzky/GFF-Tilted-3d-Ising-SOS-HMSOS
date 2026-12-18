-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowGeometry
public import TiltedIsing.Impl.RG.CoefficientRgStatementsTuning
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import TiltedIsing.Impl.Sector.FreeCentralSectorWeightCoordinates
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! # A compact density chart for the canonical dressed zeros -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Set Weak51

private noncomputable def momentumDensity (q : ℝ × ℝ) (i : Fin 3) : ℝ :=
  ![1 - q.1 / Real.pi, 1 + q.2 / Real.pi, (q.1 - q.2) / Real.pi - 1] i

private theorem momentumDensity_continuous :
    Continuous (momentumDensity : ℝ × ℝ → Fin 3 → ℝ) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [momentumDensity] <;> fun_prop

private theorem momentumDensity_sum (q : ℝ × ℝ) : ∑ i, momentumDensity q i = 1 := by
  rw [Fin.sum_univ_three]
  change (1 - q.1 / Real.pi) + (1 + q.2 / Real.pi) + ((q.1 - q.2) / Real.pi - 1) = 1
  ring

private def densityMomentumDomain : Set (ℝ × ℝ) :=
  {q | ∀ i, 0 < momentumDensity q i}

private theorem isOpen_densityMomentumDomain : IsOpen densityMomentumDomain := by
  rw [show densityMomentumDomain = ⋂ i : Fin 3, {q : ℝ × ℝ | 0 < momentumDensity q i} by
    ext q
    simp only [densityMomentumDomain, mem_ofPred_eq, mem_iInter]]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt continuous_const ((continuous_apply i).comp momentumDensity_continuous)

private noncomputable def densityOfMomentum (q : densityMomentumDomain) : OpenDensitySimplex :=
  ⟨momentumDensity q.val, q.property, momentumDensity_sum q.val⟩

private theorem continuous_densityOfMomentum : Continuous densityOfMomentum :=
  (momentumDensity_continuous.comp continuous_subtype_val).subtype_mk _

private theorem densityOfMomentum_point (q : densityMomentumDomain) :
    coefficientRgOrientedFermiMomentum (densityOfMomentum q) = q.val := by
  apply Prod.ext
  · change Real.pi * (1 - (1 - q.val.1 / Real.pi)) = _
    field_simp
    ring
  · change -Real.pi * (1 - (1 + q.val.2 / Real.pi)) = _
    field_simp
    ring

/-- All momenta in a fixed neighborhood of the bare positive zeros of a
compact liquid weight set correspond to densities in one compact subset of
the open simplex. The neighborhood is chosen before the matching parameter
and the temperature (Theorem 5.39 [`thm:canonical-local-limit`]; Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgCanonicalDensityChart_of_compactWeights
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ (K : Set OpenDensitySimplex) (τ : ℝ), IsCompact K ∧ 0 < τ ∧
      ∀ (i : W.weights) (q : ℝ × ℝ), ‖q - liquidRootPlus i.val‖ ≤ τ →
        ∃ ρ ∈ K, coefficientRgOrientedFermiMomentum ρ = q := by
  let Wc := coefficientRgLiquidWeightCoordinates '' W.weights
  let p (v : Fin 3 → ℝ) := (kasteleynCoordinateAngle₁ v, -kasteleynCoordinateAngle₂ v)
  have hp : ContinuousOn p Wc :=
    (kasteleynCoordinateAngle₁_continuousOn W).prodMk (kasteleynCoordinateAngle₂_continuousOn W).neg
  have hplus (w : LiquidHoneycombWeights) :
      p (coefficientRgLiquidWeightCoordinates w) = liquidRootPlus w := by
    rw [show p (coefficientRgLiquidWeightCoordinates w) =
      (kasteleynCoordinateAngle₁ (coefficientRgLiquidWeightCoordinates w),
        -kasteleynCoordinateAngle₂ (coefficientRgLiquidWeightCoordinates w)) from rfl,
      kasteleynCoordinateAngle₁_coordinates, kasteleynCoordinateAngle₂_coordinates]
    rfl
  let A := p '' Wc
  have hA : IsCompact A := W.coordinates_compact.image_of_continuousOn hp
  have hsub : A ⊆ densityMomentumDomain := by
    rintro q ⟨v, ⟨w, hw, rfl⟩, rfl⟩
    rw [hplus]
    intro i
    have hθ := liquidRootAngles_mem_Ioo w
    fin_cases i
    · change 0 < 1 - liquidRootAngle₁ w / Real.pi
      linarith [(div_lt_one₀ Real.pi_pos).mpr hθ.1.2]
    · change 0 < 1 + -liquidRootAngle₂ w / Real.pi
      rw [neg_div]
      linarith [(div_lt_one₀ Real.pi_pos).mpr hθ.2.2]
    · change 0 < (liquidRootAngle₁ w - -liquidRootAngle₂ w) / Real.pi - 1
      rw [sub_neg_eq_add]
      exact sub_pos.mpr ((one_lt_div Real.pi_pos).mpr (freeSectorLiquidRootAngles_add_gt_pi w))
  obtain ⟨τ, hτ, hthick⟩ := hA.exists_cthickening_subset_open isOpen_densityMomentumDomain hsub
  let B := Metric.cthickening τ A
  have hB : IsCompact B := hA.cthickening
  let emb : B → densityMomentumDomain := fun q => ⟨q.val, hthick q.property⟩
  have hemb : Continuous emb := continuous_subtype_val.subtype_mk _
  let K := range (densityOfMomentum ∘ emb)
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  refine ⟨K, τ, isCompact_range (continuous_densityOfMomentum.comp hemb), hτ, ?_⟩
  intro i q hq
  have hi : liquidRootPlus i.val ∈ A :=
    ⟨coefficientRgLiquidWeightCoordinates i.val, ⟨i.val, i.property, rfl⟩, hplus i.val⟩
  have hqB : q ∈ B :=
    Metric.closedBall_subset_cthickening hi τ (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hq)
  let q' : B := ⟨q, hqB⟩
  exact ⟨densityOfMomentum (emb q'), mem_range_self q', densityOfMomentum_point (emb q')⟩

/-- The dressed positive zero of the selected canonical packet member stays
in the common interior density chart as soon as the matching jet is small.
The statement uses the actual fast setup that enters the native vacuum
normalization (Theorem 5.39 [`thm:canonical-local-limit`]; Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_canonicalDressedPoint_on_member (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ (K : Set OpenDensitySimplex) (S d : ℝ), IsCompact K ∧ 0 < S ∧ 0 < d ∧
      ∀ {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S → b ≤ 1 →
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        physicalChartParameterNorm y.val ≤ d →
        ∃ ρ ∈ K, physicalDispersionPlusPoint (sourceFastSetup (P.fast i) y) =
          physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ) := by
  obtain ⟨K, τ, hK, hτ, hchart⟩ := coefficientRgCanonicalDensityChart_of_compactWeights W
  obtain ⟨S, G, hS, hG, hgeometry⟩ := physicalPacketFive_geometry_on_member W
  refine ⟨K, S, τ / G, hK, hS, div_pos hτ hG, ?_⟩
  intro support s b P hs hb i y hy
  let D := physicalNativeShellChart (movingNativeChart (P.O i y))
  have hdist : ‖D.shell.p 0 - liquidRootPlus i.val‖ ≤ τ := by
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hgeometry P hs hb i y)).trans
      ((le_div_iff₀' hG).mp hy)
  obtain ⟨ρ, hρ, he⟩ := hchart i (D.shell.p 0) hdist
  refine ⟨ρ, hρ, ?_⟩
  rw [he]
  change _ = physicalPlaneToComplex ((P.O i y).shell.p 0)
  rw [(P.chart i y).2.1]
  let q := physicalDispersionPlusPoint (sourceFastSetup (P.fast i) y)
  change q = (q.re : ℂ) + (q.im : ℂ) * Complex.I
  exact (Complex.re_add_im q).symm

end TiltedIsing.Impl.RG.Packet3

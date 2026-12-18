-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianPeriod

import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceNet
import TiltedIsing.Impl.Sector.FreeCentralSectorCenterTilt

/-! # Uniform conformal-shape comparison for nearby reference Hessians -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix Set TiltedIsing.Impl.Lozenge
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

private def periodData (T : RGTorusShape) : ℝ × Mat :=
  let n := (T.scale : ℝ)
  let B := T.basis
  (freeSectorVolume T / n ^ 2, n • !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂])

private def scaleFromHessian (p : Mat × (ℝ × Mat)) : Mat :=
  (p.2.1 / Real.sqrt p.1.det) • (p.2.2 * p.1 * p.2.2.transpose)

private theorem scaleFromHessian_eq (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    scaleFromHessian (freeSectorNodeHessian ρ, periodData T) = freeSectorGaussianScale T ρ := by
  let n := (T.scale : ℝ)
  let H := freeSectorNodeHessian ρ
  let B := T.basis
  let A : Mat := !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]
  have hn : 0 < n := by dsimp [n]; positivity
  have hH : Real.sqrt H.det ≠ 0 := (Real.sqrt_pos.2 (freeSectorNodeHessian_posDef ρ).det_pos).ne'
  change ((freeSectorVolume T / n ^ 2) / Real.sqrt H.det) •
      ((n • A) * H * (n • A).transpose) = (freeSectorVolume T / Real.sqrt H.det) • (A * H * A.transpose)
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
  congr 1
  field_simp [hn.ne', hH]

private theorem periodData_mem (T : RGTorusShape) (A : ℝ) (hT : rgTorusShapeNorm T ≤ A) :
    periodData T ∈ Icc 0 (2 * A ^ 2) ×ˢ (Icc (-A) A).matrix := by
  let n := (T.scale : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := torusCut_inverse_bounds T A hT
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg n), ?_⟩, ?_⟩
  · change freeSectorVolume T / n ^ 2 ≤ 2 * A ^ 2
    apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    exact (freeSectorVolume_le_shape_bound T A hT).trans_eq (by ring)
  · have he (z : ℝ) (hz : |z| ≤ A / n) : n * z ∈ Icc (-A) A := by
      apply abs_le.mp
      rw [abs_mul, abs_of_pos hn]
      exact (mul_le_mul_of_nonneg_left hz hn.le).trans_eq (by field_simp)
    intro i j
    fin_cases i <;> fin_cases j
    · exact he _ h₁₁
    · exact he _ h₁₂
    · exact he _ h₂₁
    · exact he _ h₂₂

private theorem conformalShape_continuousOn_det_one :
    ContinuousOn freeSectorScaleConformalShape {M : Mat | M.det = 1 ∧ M.transpose = M} := by
  have hc (i j : Fin 2) : Continuous (fun M : Mat => (M i j : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  have hd : Continuous (fun M : Mat => (Real.sqrt M.det : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_id.matrix_det)
  refine ((hc 0 1).neg.add (continuous_const.mul hd)).continuousOn.div (hc 1 1).continuousOn ?_
  intro M hM
  have hsym : M 1 0 = M 0 1 := congrArg (fun M : Mat => M 0 1) hM.2
  apply Complex.ofReal_ne_zero.mpr
  intro hz
  have ht := hM.1
  rw [Matrix.det_fin_two, hsym, hz, mul_zero] at ht
  nlinarith only [ht, sq_nonneg (M 0 1)]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. If two Hessians from the compact
liquid family are close entrywise, the corresponding conformal shapes
are uniformly close on every torus of bounded normalized shape. The
compact set, shape bound and requested error precede the Hessian tolerance. -/
theorem freeSector_conformalShape_uniform_hessian (K : Set OpenDensitySimplex)
    (hK : IsCompact K) (H ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ σ ∈ K,
        (∀ i j, |freeSectorNodeHessian ρ i j - freeSectorNodeHessian σ i j| ≤ δ) →
        dist (freeSectorConformalShape T ρ) (freeSectorConformalShape T σ) ≤ ε := by
  let A := max 1 H
  let U : Set (Mat × (ℝ × Mat)) := (freeSectorNodeHessian '' K) ×ˢ (Icc 0 (2 * A ^ 2) ×ˢ (Icc (-A) A).matrix)
  let C : Set Mat := {M | M.det = 1 ∧ M.transpose = M}
  let S := scaleFromHessian '' U ∩ C
  have hU : IsCompact U :=
    (hK.image freeSectorNodeHessian_continuous).prod (isCompact_Icc.prod isCompact_Icc.matrix)
  have hA : Continuous (fun p : Mat × (ℝ × Mat) => p.2.2) := continuous_snd.snd
  have hV : Continuous (fun p : Mat × (ℝ × Mat) => p.2.1) := continuous_snd.fst
  have hF : ContinuousOn scaleFromHessian U := by
    refine ((hV.continuousOn (s := U)).div
      (Real.continuous_sqrt.comp continuous_fst.matrix_det).continuousOn ?_).smul
      ((hA.mul continuous_fst).mul hA.matrix_transpose).continuousOn
    intro p hp
    obtain ⟨ρ, _, hρ⟩ := hp.1
    change Real.sqrt p.1.det ≠ 0
    rw [← hρ]
    exact (Real.sqrt_pos.2 (freeSectorNodeHessian_posDef ρ).det_pos).ne'
  have hC : IsClosed C := (isClosed_eq continuous_id.matrix_det continuous_const).inter
    (isClosed_eq continuous_id.matrix_transpose continuous_id)
  have hS : IsCompact S := (hU.image_of_continuousOn hF).inter_right hC
  have hτ : ContinuousOn freeSectorScaleConformalShape S :=
    conformalShape_continuousOn_det_one.mono inter_subset_right
  obtain ⟨η, hη, hτc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hS.uniformContinuousOn_of_continuous hτ) ε hε
  obtain ⟨δ, hδ, hFc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hU.uniformContinuousOn_of_continuous hF) η hη
  refine ⟨δ, hδ, fun T hT ρ hρ σ hσ hd => ?_⟩
  have hdata (ω : OpenDensitySimplex) (hω : ω ∈ K) :
      (freeSectorNodeHessian ω, periodData T) ∈ U :=
    ⟨Set.mem_image_of_mem _ hω, periodData_mem T A (hT.trans (le_max_right 1 H))⟩
  have hmem (ω : OpenDensitySimplex) (hω : ω ∈ K) : freeSectorGaussianScale T ω ∈ S :=
    ⟨⟨_, hdata ω hω, scaleFromHessian_eq T ω⟩, freeSectorGaussianScale_det T ω,
      freeSectorGaussianScale_transpose T ω⟩
  apply hτc _ (hmem ρ hρ) _ (hmem σ hσ)
  rw [← scaleFromHessian_eq T ρ, ← scaleFromHessian_eq T σ]
  apply hFc _ (hdata ρ hρ) _ (hdata σ hσ)
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  rw [dist_eq_norm, Matrix.norm_le_iff hδ.le]
  exact fun i j => hd i j

end

end TiltedIsing.Impl.RG

end

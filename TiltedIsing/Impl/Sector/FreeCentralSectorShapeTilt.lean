-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorCenterTilt
public import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianPeriod

import TiltedIsing.Impl.Sector.FreeCentralSectorTiltCompact
import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Analysis.Matrix.Normed

/-! # Compact control of conformal shape under the period-dual tilt -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set Matrix TiltedIsing.Impl.Lozenge
open scoped Matrix.Norms.Elementwise

noncomputable section

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

private def normalizedPeriodData (T : RGTorusShape) : ℝ × Mat :=
  let n := (T.scale : ℝ)
  let B := T.basis
  (freeSectorVolume T / n ^ 2, n • !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂])

private def periodDataBox (H : ℝ) : Set (ℝ × Mat) :=
  Icc 0 (2 * H ^ 2) ×ˢ (Icc (-H) H).matrix

private theorem normalizedPeriodData_mem (T : RGTorusShape) (H : ℝ)
    (hT : rgTorusShapeNorm T ≤ H) : normalizedPeriodData T ∈ periodDataBox H := by
  let n := (T.scale : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := torusCut_inverse_bounds T H hT
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg n), ?_⟩, ?_⟩
  · change freeSectorVolume T / n ^ 2 ≤ 2 * H ^ 2
    apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    exact (freeSectorVolume_le_shape_bound T H hT).trans_eq (by ring)
  · have h (z : ℝ) (hz : |z| ≤ H / n) : n * z ∈ Icc (-H) H := by
      apply abs_le.mp
      rw [abs_mul, abs_of_pos hn]
      exact (mul_le_mul_of_nonneg_left hz hn.le).trans_eq (by field_simp)
    intro i j
    fin_cases i <;> fin_cases j
    · exact h _ h₁₁
    · exact h _ h₁₂
    · exact h _ h₂₁
    · exact h _ h₂₂

private def logNodeHessian (s : ℝ × ℝ) : Mat :=
  let b := Real.exp s.1
  let c := Real.exp s.2
  let d := (b ^ 2 + c ^ 2 - 1) / 2
  !![b ^ 2, d; d, c ^ 2]

private theorem logNodeHessian_eq (ρ : OpenDensitySimplex) :
    logNodeHessian (freeSectorLogWeights ρ) = freeSectorNodeHessian ρ := by
  simp [logNodeHessian, freeSectorLogWeights, freeSectorNodeHessian,
    Real.exp_log (Transfer.freeWeights_positive ρ 1),
    Real.exp_log (Transfer.freeWeights_positive ρ 2)]

private theorem logNodeHessian_continuous : Continuous logNodeHessian := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [logNodeHessian] <;> fun_prop

private def normalizedLogScale (p : (ℝ × ℝ) × (ℝ × Mat)) : Mat :=
  let M := logNodeHessian p.1
  (p.2.1 / Real.sqrt M.det) • (p.2.2 * M * p.2.2.transpose)

private theorem normalizedLogScale_eq (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    normalizedLogScale (freeSectorLogWeights ρ, normalizedPeriodData T) =
      freeSectorGaussianScale T ρ := by
  let n := (T.scale : ℝ)
  let H := freeSectorNodeHessian ρ
  let B := T.basis
  let A : Mat := !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]
  have hn : 0 < n := by dsimp [n]; positivity
  have hH : Real.sqrt H.det ≠ 0 := (Real.sqrt_pos.2 (freeSectorNodeHessian_posDef ρ).det_pos).ne'
  simp only [normalizedLogScale, normalizedPeriodData, logNodeHessian_eq]
  change ((freeSectorVolume T / n ^ 2) / Real.sqrt H.det) •
      ((n • A) * H * (n • A).transpose) = (freeSectorVolume T / Real.sqrt H.det) • (A * H * A.transpose)
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    smul_smul]
  congr 1
  field_simp [hn.ne', hH]

private theorem normalizedLogScale_continuousOn (K : Set OpenDensitySimplex) (A : ℝ) :
    ContinuousOn normalizedLogScale ((freeSectorLogWeights '' K) ×ˢ periodDataBox A) := by
  let X := (ℝ × ℝ) × (ℝ × Mat)
  let U := (freeSectorLogWeights '' K) ×ˢ periodDataBox A
  have hM : Continuous (fun p : X => logNodeHessian p.1) := logNodeHessian_continuous.comp continuous_fst
  have hA : Continuous (fun p : X => p.2.2) := continuous_snd.snd
  have hv : Continuous (fun p : X => p.2.1) := continuous_snd.fst
  exact ((hv.continuousOn (s := U)).div
    (Real.continuous_sqrt.comp hM.matrix_det).continuousOn (fun p hp => by
      obtain ⟨ρ, _, hρ⟩ := hp.1
      change Real.sqrt (logNodeHessian p.1).det ≠ 0
      rw [← hρ, logNodeHessian_eq]
      exact (Real.sqrt_pos.2 (freeSectorNodeHessian_posDef ρ).det_pos).ne')).smul
    ((hA.mul hM).mul hA.matrix_transpose).continuousOn

private theorem scaleConformalShape_continuousOn :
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

private theorem tilted_logWeights_sub (T : RGTorusShape) (ρ ρ' : OpenDensitySimplex)
    (t : ℝ × ℝ) (hw : freeWeights ρ' = freeSectorTiltedWeights T ρ t) :
    freeSectorLogWeights ρ' - freeSectorLogWeights ρ =
      (freeSectorLogWeightTilt T t 1, freeSectorLogWeightTilt T t 2) := by
  have h (i : Fin 3) :
      freeWeights ρ' i = freeWeights ρ i * Real.exp (freeSectorLogWeightTilt T t i) :=
    congrFun hw i
  apply Prod.ext
  · change Real.log (freeWeights ρ' 1) - Real.log (freeWeights ρ 1) = _
    rw [h 1, Real.log_mul (Transfer.freeWeights_positive ρ 1).ne' (Real.exp_ne_zero _),
      Real.log_exp, add_sub_cancel_left]
  · change Real.log (freeWeights ρ' 2) - Real.log (freeWeights ρ 2) = _
    rw [h 2, Real.log_mul (Transfer.freeWeights_positive ρ 2).ne' (Real.exp_ne_zero _),
      Real.log_exp, add_sub_cancel_left]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The original winding scales belong
to a compact matrix set, and both conformal shapes lie in one compact
subset of the upper half-plane. Moving the weights by the
actual log tilt changes the conformal parameter by an arbitrarily small
amount after a uniform size threshold. The compact density set, shape
bound and tolerance precede the moving torus, weights and bounded tilt. -/
theorem freeSectorTiltedShape_compact_comparison (K : Set OpenDensitySimplex)
    (hK : IsCompact K) (H : ℝ) :
    ∃ S : Set (Matrix (Fin 2) (Fin 2) ℝ), IsCompact S ∧
      (∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, freeSectorGaussianScale T ρ ∈ S) ∧
      ∃ L : Set ℂ, IsCompact L ∧ (∀ τ ∈ L, 0 < τ.im) ∧
      (∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, freeSectorConformalShape T ρ ∈ L) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) →
        rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ t : ℝ × ℝ, ‖t‖ ≤ 1 →
          ∀ ρ' : OpenDensitySimplex, freeWeights ρ' = freeSectorTiltedWeights T ρ t →
            freeSectorConformalShape T ρ' ∈ L ∧
              dist (freeSectorConformalShape T ρ') (freeSectorConformalShape T ρ) ≤ ε := by
  obtain ⟨K', hK', N₁, htilt⟩ := freeSector_exists_compact_tiltedDensity K hK H
  obtain ⟨L, hL, hLpos, hLmem⟩ := freeSectorConformalShape_mem_compact (K ∪ K') (hK.union hK') H
  let A := max H 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  let U := (freeSectorLogWeights '' (K ∪ K')) ×ˢ periodDataBox A
  let C : Set Mat := {M | M.det = 1 ∧ M.transpose = M}
  let S := normalizedLogScale '' U ∩ C
  have hU : IsCompact U :=
    ((hK.union hK').image freeSectorLogWeights_continuous).prod (isCompact_Icc.prod isCompact_Icc.matrix)
  have hF : ContinuousOn normalizedLogScale U := normalizedLogScale_continuousOn (K ∪ K') A
  have hC : IsClosed C :=
    (isClosed_eq continuous_id.matrix_det continuous_const).inter
      (isClosed_eq continuous_id.matrix_transpose continuous_id)
  have hS : IsCompact S := (hU.image_of_continuousOn hF).inter_right hC
  have hτ : ContinuousOn freeSectorScaleConformalShape S :=
    scaleConformalShape_continuousOn.mono inter_subset_right
  have hdata (T : RGTorusShape) (hT : rgTorusShapeNorm T ≤ H) (s : ℝ × ℝ)
      (hs : s ∈ freeSectorLogWeights '' (K ∪ K')) : (s, normalizedPeriodData T) ∈ U :=
    ⟨hs, normalizedPeriodData_mem T A (hT.trans (le_max_left _ _))⟩
  have hmem {T : RGTorusShape} {ρ : OpenDensitySimplex}
      (hp : (freeSectorLogWeights ρ, normalizedPeriodData T) ∈ U) :
      freeSectorGaussianScale T ρ ∈ S :=
    ⟨⟨_, hp, normalizedLogScale_eq T ρ⟩,
      freeSectorGaussianScale_det T ρ, freeSectorGaussianScale_transpose T ρ⟩
  refine ⟨S, hS, (fun T hT ρ hρ => hmem (hdata T hT _ ⟨ρ, Or.inl hρ, rfl⟩)),
    L, hL, hLpos, (fun T hT ρ hρ => hLmem T hT ρ (Or.inl hρ)), ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hτcont⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hS.uniformContinuousOn_of_continuous hτ) ε hε
  obtain ⟨r, hr, hFcont⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hU.uniformContinuousOn_of_continuous hF) δ hδ
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * A / r)
  refine ⟨max N₁ N₂, fun T hN hT ρ hρ t ht ρ' hw => ?_⟩
  obtain ⟨ρ'', hρ'', hw'⟩ := htilt T ((le_max_left ..).trans hN) hT ρ hρ t ht
  have hs' : freeSectorLogWeights ρ' = freeSectorLogWeights ρ'' := by
    simp only [freeSectorLogWeights, hw.trans hw'.symm]
  have hp := hdata T hT (freeSectorLogWeights ρ) ⟨ρ, Or.inl hρ, rfl⟩
  have hp' := hdata T hT (freeSectorLogWeights ρ') ⟨ρ'', Or.inr hρ'', hs'.symm⟩
  have hshape' : freeSectorConformalShape T ρ' = freeSectorConformalShape T ρ'' := by
    simp only [freeSectorConformalShape, ← normalizedLogScale_eq, hs']
  refine ⟨hshape' ▸ hLmem T hT ρ'' (Or.inr hρ''), ?_⟩
  apply hτcont _ (hmem hp') _ (hmem hp)
  rw [← normalizedLogScale_eq T ρ', ← normalizedLogScale_eq T ρ]
  apply hFcont _ hp' _ hp
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
    tilted_logWeights_sub T ρ ρ' t hw, norm_prod_le_iff]
  let n := (T.scale : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hN' : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right ..).trans hN)
  have hbound : 2 * (A / n) ≤ r := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).2
    simpa only [mul_comm r n] using ((div_lt_iff₀ hr).1 (hN₂.trans_le hN')).le
  have hinc (i : Fin 3) : ‖freeSectorLogWeightTilt T t i‖ ≤ r := by
    rw [Real.norm_eq_abs]
    exact (freeSectorLogWeightTilt_abs_le T A (hT.trans (le_max_left _ _)) t i).trans
      ((mul_le_of_le_one_right (by positivity) ht).trans hbound)
  exact ⟨hinc 1, hinc 2⟩

end

end TiltedIsing.Impl.RG

end

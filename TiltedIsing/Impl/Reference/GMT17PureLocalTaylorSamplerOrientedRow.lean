-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerOrientedPatch
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerRowBridge
import Mathlib.Tactic

/-! # Oriented Taylor sampler patch rows -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- At scale zero the actual oriented replacement row has the
same patch envelope, including its grid-cell area. -/
theorem TaylorReplacement.norm_oriented_actual_patchRow_defect_le (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax, ∃ K : ℝ, 0 < K ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {N : ℕ}, 0 < N → ∀ (x y : ℝ × ℝ)
        (j : Fin N × Fin N) (X : Set (AddCircle L × AddCircle L)),
        Bornology.IsBounded X → taylorTorusPoint L x ∈ X →
        taylorTorusPoint L y ∈ X → ∀ (R : TaylorReplacement) (plus : Bool) (r : ℕ), r ≤ 2 →
        let d := nearestTaylorDisplacement L (y-x)
        let u := samplePoint L N j
        (‖d‖ / 2)^r * Real.exp (κ * Real.sqrt
          (Metric.diam (insert (taylorTorusPoint L u) X) / 2)) *
          ‖R.row c0 L N 0 plus x d j - (((L / N)^2 : ℝ) : ℂ) *
            R.signedPlanarAverage c0 L (if plus then x-u else u-x) (if plus then d else -d)‖ ≤
          (L/N)^2 * (K / L^2 * (1 / 2 : ℝ)^r *
            Real.exp (κ * Real.sqrt (Metric.diam X)) *
            Real.exp (-(κ / 16) * Real.sqrt
              (dist (taylorTorusPoint L x) (taylorTorusPoint L u) / 2))) := by
  obtain ⟨κmax, hκmax, h⟩ := norm_taylorSamplingProfile_orientedPatchDefect_le c0 hc
  refine ⟨κmax, hκmax, ?_⟩
  intro κ hκ
  obtain ⟨K, hK, hbound⟩ := h κ hκ
  refine ⟨K, hK, ?_⟩
  intro L hL N hN x y j X hX hx hy R plus r hr
  dsimp only
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hb := hbound hL x y (samplePoint L N j) X hX hx hy plus R.peanoWeight R.norm_peanoWeight_le r hr
  have hrow := R.row_sub_signedPlanarAverage c0 hc hLpos hN 0 plus x
    (nearestTaylorDisplacement L (y-x)) j
  simp only [pow_zero, div_one, inv_one, one_smul] at hrow
  rw [hrow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have heq (τ : ℝ) : (if plus then x - samplePoint L N j else samplePoint L N j - x) +
      τ • (if plus then nearestTaylorDisplacement L (y-x) else
        -nearestTaylorDisplacement L (y-x)) =
      (if plus then -(samplePoint L N j - (x + τ • nearestTaylorDisplacement L (y-x)))
        else samplePoint L N j - (x + τ • nearestTaylorDisplacement L (y-x))) := by
    cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte, smul_neg] <;> abel
  simp only [heq]
  calc
    _ = (L / N)^2 * ((‖nearestTaylorDisplacement L (y - x)‖ / 2)^r *
      Real.exp (κ * Real.sqrt (Metric.diam (insert (taylorTorusPoint L (samplePoint L N j)) X) / 2)) *
      ‖∫ τ : ℝ in 0..1, R.peanoWeight τ *
        (torusProbeKernel c0 L (taylorSamplingProfile c0)
          (if plus then -(samplePoint L N j - (x + τ • nearestTaylorDisplacement L (y-x)))
            else samplePoint L N j - (x + τ • nearestTaylorDisplacement L (y-x))) -
         signedTaylorPlanarSampler L (taylorSamplingProfile c0)
          (if plus then -(samplePoint L N j - (x + τ • nearestTaylorDisplacement L (y-x)))
            else samplePoint L N j - (x + τ • nearestTaylorDisplacement L (y-x))))‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [signedTaylorPlanarSampler] using hb) (sq_nonneg _)

end TiltedIsing.Impl.Reference.GMT20Parameters

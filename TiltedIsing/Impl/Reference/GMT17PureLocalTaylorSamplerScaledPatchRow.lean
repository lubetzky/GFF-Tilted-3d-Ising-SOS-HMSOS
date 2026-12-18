-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerOrientedRow
import Mathlib.Tactic

/-! # Scale-one patch estimate for Taylor replacement rows -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The physical replacement row is the scale-zero row on the rescaled grid. -/
theorem TaylorReplacement.row_eq_rescaled_zero (R : TaylorReplacement)
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (plus : Bool)
    (x d : ℝ × ℝ) (j : Fin N × Fin N) :
    R.row c0 L N k plus x d j =
      R.row c0 (L / (2 : ℝ)^k) N 0 plus
        (((2 : ℝ)^k)⁻¹ • x) (((2 : ℝ)^k)⁻¹ • d) j := by
  have hp : (0 : ℝ) < (2 : ℝ)^k := by positivity
  rw [R.row_eq_scaleOne c0 hc hL hN,
    R.row_eq_scaleOne c0 hc (div_pos hL hp) hN]
  simp only [pow_zero, div_one, inv_one, one_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro τ hτ
  congr 1
  have hs : ((2 : ℝ)^k)⁻¹ • samplePoint L N j =
      samplePoint (L / (2 : ℝ)^k) N j := by
    apply Prod.ext <;> simp only [samplePoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring
  cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte, smul_sub, smul_add,
    smul_smul, ← hs, mul_comm]

/-- The oriented patch estimate holds at every scale in scale-one coordinates. -/
theorem TaylorReplacement.norm_scaled_oriented_patchRow_defect_le (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax, ∃ K : ℝ, 0 < K ∧
      ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ,
        1 ≤ L / (2 : ℝ)^k → ∀ (x y : ℝ × ℝ)
        (j : Fin N × Fin N) (X : Set (AddCircle (L / (2 : ℝ)^k) ×
          AddCircle (L / (2 : ℝ)^k))),
        Bornology.IsBounded X → taylorTorusPoint (L / (2 : ℝ)^k) x ∈ X →
        taylorTorusPoint (L / (2 : ℝ)^k) y ∈ X →
        ∀ (R : TaylorReplacement) (plus : Bool) (r : ℕ), r ≤ 2 →
        let ℓ := L / (2 : ℝ)^k
        let d := nearestTaylorDisplacement ℓ (y-x)
        let u := samplePoint ℓ N j
        (‖d‖ / 2)^r * Real.exp (κ * Real.sqrt
          (Metric.diam (insert (taylorTorusPoint ℓ u) X) / 2)) *
          ‖R.row c0 L N k plus ((2 : ℝ)^k • x) ((2 : ℝ)^k • d) j -
            (((ℓ / N)^2 : ℝ) : ℂ) * R.signedPlanarAverage c0 ℓ
              (if plus then x-u else u-x) (if plus then d else -d)‖ ≤
          (ℓ/N)^2 * (K / ℓ^2 * (1 / 2 : ℝ)^r *
            Real.exp (κ * Real.sqrt (Metric.diam X)) *
            Real.exp (-(κ / 16) * Real.sqrt
              (dist (taylorTorusPoint ℓ x) (taylorTorusPoint ℓ u) / 2))) := by
  obtain ⟨κmax, hmax, h⟩ := TaylorReplacement.norm_oriented_actual_patchRow_defect_le c0 hc
  refine ⟨κmax, hmax, ?_⟩
  intro κ hκ
  obtain ⟨K, hK, hb⟩ := h κ hκ
  refine ⟨K, hK, ?_⟩
  intro L hL N hN k hℓ x y j X hX hx hy R plus r hr
  dsimp only
  rw [R.row_eq_rescaled_zero c0 hc hL hN]
  have hp : (2 : ℝ)^k ≠ 0 := by positivity
  simp only [smul_smul, inv_mul_cancel₀ hp, one_smul]
  exact hb hℓ hN x y j X hX hx hy R plus r hr

end TiltedIsing.Impl.Reference.GMT20Parameters

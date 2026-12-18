-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Uniform weighted summation for first-integration external legs

Step 1 of the proof of Proposition 5.12 [`st:first-external`]. This isolates the summation of a proved pointwise
Gevrey decay estimate. It is a conditional helper, not `st:first-external`:
the decay estimate for the actual symbols must still be supplied.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The source spatial weight on a lattice displacement (Step 1 of the proof of Proposition 5.12 [`st:first-external`]),
using its Euclidean norm. -/
@[expose] noncomputable def firstIntegrationSpatialWeight (a : ℝ) (x : ℤ × ℤ) : ℝ :=
  Real.exp (a * Real.sqrt (momentumNorm (x.1,x.2)))

/-- Weighted absolute convolution-kernel norm from Step 1 of the proof of Proposition 5.12 [`st:first-external`]. -/
@[expose] noncomputable def firstIntegrationExternalWeightedL1
    (a : ℝ) (f : ℤ × ℤ → ℂ) : ℝ :=
  ∑' x, firstIntegrationSpatialWeight a x * ‖f x‖

/-- The lattice summation constant is independent of the cutoff scale,
profile amplitude and order `j`. The amplitude `d^(j+2)` and counting
factor `d⁻²` give precisely the source external-leg cost `d^j`. -/
theorem firstIntegrationExternalWeightedL1_le_of_decay (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d A a : ℝ) (j : ℕ),
      0 < d → d ≤ 1 → 0 ≤ A → a ≤ c*Real.sqrt d/2 →
      ∀ f : ℤ × ℤ → ℂ,
      (∀ x, ‖f x‖ ≤ A*d^(j+2)*
        Real.exp (-c*Real.sqrt (d*momentumNorm (x.1,x.2)))) →
      Summable (fun x => firstIntegrationSpatialWeight a x * ‖f x‖) ∧
      firstIntegrationExternalWeightedL1 a f ≤ K*A*d^j := by
  obtain ⟨K,hK,hbound⟩ := infraredWeightedL1_le_of_decay c 1 hc (by norm_num)
  refine ⟨K,hK,?_⟩
  intro d A a j hd hd₁ hA ha f hdecay
  obtain ⟨hsum,hestimate⟩ := hbound d (A*d^(j+2)) hd hd₁ (by positivity) f hdecay
  have hw (x : ℤ × ℤ) : firstIntegrationSpatialWeight a x ≤
      Real.exp ((c/2)*Real.sqrt (d*momentumNorm (x.1,x.2))) := by
    unfold firstIntegrationSpatialWeight
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_mul hd.le]
    have hm := mul_le_mul_of_nonneg_right ha
      (Real.sqrt_nonneg (momentumNorm ((x.1 : ℝ),(x.2 : ℝ))))
    nlinarith
  have hdom (x : ℤ × ℤ) : firstIntegrationSpatialWeight a x * ‖f x‖ ≤
      Real.exp ((c/2)*Real.sqrt (d*momentumNorm (x.1,x.2))) * ‖f x‖ :=
    mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)
  have hs := hsum.of_nonneg_of_le (fun x => by
    unfold firstIntegrationSpatialWeight
    positivity) hdom
  refine ⟨hs,(hs.tsum_le_tsum hdom hsum).trans (hestimate.trans_eq ?_)⟩
  rw [pow_add]
  field_simp

end TiltedIsing.Impl.RG

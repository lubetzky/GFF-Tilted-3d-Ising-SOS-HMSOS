-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferenceVertexSupport
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Absolute lattice summability of Schwartz amplitudes (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]) -/

@[expose] public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped SchwartzMap FourierTransform

/-- Integer positions in the Euclidean plane used for reference sampling. -/
def referenceLatticePoint (z : Fin 2 → ℤ) : ReferenceSamplingPlane :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

private theorem reference_int_inverse_square_summable :
    Summable (fun z : ℤ => 1 / (1 + |(z : ℝ)|) ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hn : Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2) := by
    simpa [add_comm] using (summable_nat_add_iff 1).mpr hs
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa using hn

/-- A Schwartz amplitude is absolutely summable on the full two-dimensional lattice.
This proof uses fourth-order spatial decay, with a product of two summable inverse squares. -/
theorem referenceSchwartz_lattice_norm_summable (f : 𝓢(ReferenceSamplingPlane, ℂ)) :
    Summable (fun z : Fin 2 → ℤ => ‖f (referenceLatticePoint z)‖) := by
  let C : ℝ := 2 ^ 4 * (Finset.Iic (4,0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let g : ℤ → ℝ := fun z => 1 / (1 + |(z : ℝ)|) ^ 2
  have hg : Summable g := reference_int_inverse_square_summable
  have hp : Summable (fun z : ℤ × ℤ => g z.1 * g z.2) := hg.mul_of_nonneg hg
    (fun _ => by dsimp [g]; positivity) (fun _ => by dsimp [g]; positivity)
  have he : Summable (fun z : Fin 2 → ℤ => C * (g (z 0) * g (z 1))) := by
    exact ((finTwoArrowEquiv ℤ).summable_iff.mpr hp).mul_left C
  apply he.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  let x := referenceLatticePoint z
  have hb : (1 + ‖x‖) ^ 4 * ‖f x‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4,0)) (k := 4) (n := 0) le_rfl le_rfl f x)
  have h0 : |(z 0 : ℝ)| ≤ ‖x‖ := by simpa [x, referenceLatticePoint] using PiLp.norm_apply_le x 0
  have h1 : |(z 1 : ℝ)| ≤ ‖x‖ := by simpa [x, referenceLatticePoint] using PiLp.norm_apply_le x 1
  have hprod : (1 + |(z 0 : ℝ)|) ^ 2 * (1 + |(z 1 : ℝ)|) ^ 2 ≤ (1 + ‖x‖) ^ 4 := by
    calc
      _ ≤ (1 + ‖x‖) ^ 2 * (1 + ‖x‖) ^ 2 := by gcongr
      _ = _ := by ring
  have hb' : ((1 + |(z 0 : ℝ)|) ^ 2 * (1 + |(z 1 : ℝ)|) ^ 2) * ‖f x‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans hb
  change ‖f x‖ ≤ _
  dsimp only [g]
  rw [one_div_mul_one_div, ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [hb']

/-- Absolute summability, rather than a merely assigned value of `tsum`. -/
theorem referenceSchwartz_lattice_summable (f : 𝓢(ReferenceSamplingPlane, ℂ)) :
    Summable (fun z : Fin 2 → ℤ => f (referenceLatticePoint z)) :=
  (referenceSchwartz_lattice_norm_summable f).of_norm

end TiltedIsing.Impl.RG

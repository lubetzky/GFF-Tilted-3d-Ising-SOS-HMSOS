-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleLength
import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-! # Spending the native tuple size reserve at an incident site -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer
open scoped ENNReal

/-- The cold incident pressure pays the native tuple's degree reserve,
the rooted-tree factor and the internal length reserve together.
The fixed length prefactor is charged once per primitive in the
activity used by the rooted tree estimate. -/
theorem uvNativeTuple_rootedActivity_le_of_incidentCap
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (activity : TorusFirstTreesInput T J → ℝ≥0∞)
    {t K η v rate C : ℝ} (hv : 0 ≤ v) (hreserve : η + 2*(t*K) + 2*v ≤ rate)
    (δ : ℝ≥0∞)
    (hsite : ∀ x, (∑' p : TorusFirstTreesInput T J,
      if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
        ENNReal.ofReal (Real.exp (rate * vacuumTorusInputSize p)) * activity p
      else 0) ≤ δ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let extra (p : TorusFirstTreesInput T J) :=
      ENNReal.ofReal (Real.exp C * Real.exp (η * vacuumTorusInputSize p))
    let A (p : TorusFirstTreesInput T J) := if p.isLeft then
      ENNReal.ofReal (Real.exp ((t*K) * (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        (extra p * activity p) else 0
    (∑' p : TorusFirstTreesInput T J, if x ∈ torusFirstTreesInputSupport p then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ ENNReal.ofReal (Real.exp C) * δ := by
  intro extra A
  refine le_trans ?_ (mul_le_mul' le_rfl (hsite x))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  by_cases hx : x ∈ torusFirstTreesInputSupport p
  · rw [ite_eq_left hx]
    rcases p with P | e
    · let n := (rgTorusPatternSize P : ℝ)
      let p : TorusFirstTreesInput T J := .inl P
      have hsupport : ((torusFirstTreesInputSupport p).card : ℝ) = 2*n := by
        change ((rgTorusPatternSupport P).card : ℝ) = _
        rw [rgTorusPatternSupport_card, Nat.cast_mul]
        rfl
      have hword : ((physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length : ℝ) = 2*n := by
        simp [p, n, physicalTorusOuterWords, torusFirstTreesInputPattern, torusFirstTreesPatternWord,
          torusFirstTreesPatternEdgeWord, List.length_flatMap, rgTorusPatternSize, Nat.mul_comm]
      have hsize : vacuumTorusInputSize p = n := rfl
      simp only [A, true_and, hx]
      rw [hword, firstTreeExpWeight_ofReal v hv, hsupport]
      have hW : ENNReal.ofReal (Real.exp ((t*K)*(2*n))) *
          ENNReal.ofReal (Real.exp (η*n)) * ENNReal.ofReal (Real.exp (v*(2*n))) ≤
          ENNReal.ofReal (Real.exp (rate*n)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        calc
          _ = (η+2*(t*K)+2*v)*n := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hreserve (Nat.cast_nonneg _)
      change (_ * (extra p * activity p)) * _ ≤ _
      rw [show extra p = ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (Real.exp (η*n)) by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        rfl, hsize]
      exact (le_of_eq (by ac_rfl)).trans (mul_le_mul' le_rfl (mul_le_mul' hW le_rfl))
    · simp [A]
  · rw [ite_eq_right hx]
    exact bot_le

end TiltedIsing.Impl.RG.Packet3

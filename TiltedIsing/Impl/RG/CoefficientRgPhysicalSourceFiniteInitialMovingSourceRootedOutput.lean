-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedRate
import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputTail
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRoot

/-! # Weighted output projection at the source edge -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- Evaluate the connected derivative and sum over any finite set of
outputs, keeping both marked-edge incidences in the spatial weight. The
source-rooted tuple mass pays for these extra sites and half of its
full-footprint spatial exponent (the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingSourceRootedOutputSum_le_of_mass
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ) (rB rW s η a : ℝ)
    (ha : 0 ≤ a) (has : 2*a ≤ s) (hη : 0 ≤ η)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (edge : RGTorusEdgeOrbit T) (V : Finset (Finset (Fin (2*d))))
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hmass : torusFirstTreesMovingSourceRootedDerivativeMass w y fast slow rB rW s η
      out base edge ≤ B) :
    let Γ := rgPeriodLattice T.basis
    let k (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) (U : Finset (Fin (2*d))) :=
      if ∃ j P, i.2 j = Sum.inl P then
        deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
          (fun f => if f = edge then t else 0) U) 0 / ((i.1+1).factorial : ℂ) else 0
    let sites (U : Finset (Fin (2*d))) := rgTorusEdgeOrbitSupport edge ∪ U.image out
    (∑ U ∈ V, ENNReal.ofReal (‖∑' i, k i U‖ *
      Real.exp (a * torusFirstTreesQuotientTreeLength Γ Prod.fst (sites U)))) ≤ B := by
  intro Γ k sites
  let support := torusFirstTreesInputSupport (T := T) (F := F)
  let ell := torusFirstTreesQuotientTreeLength Γ (Prod.fst : QuotientHexVertex Γ → _)
  apply torusFirstTrees_outputSum_norm_le k (fun U => Real.exp (a * ell (sites U)))
    (fun _ => (Real.exp_pos _).le) V B hB
  refine le_trans ?_ hmass
  unfold torusFirstTreesMovingSourceRootedDerivativeMass
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : ∃ j P, i.2 j = Sum.inl P
  · rw [if_pos hi, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_le_sum fun U _ => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ V))
    let marks := Finset.univ.biUnion fun j => support (i.2 j)
    let S := marks ∪ U.image out
    let size : ℝ := ∑ j, ((support (i.2 j)).card : ℝ)
    by_cases hmarks : rgTorusEdgeOrbitSupport edge ⊆ marks
    swap
    · obtain ⟨root, hr, hn⟩ := Finset.not_subset.mp hmarks
      have hz := torusFirstTrees_movingSiteTuple_deriv_eq_zero_of_not_mem_inputFootprint w y fast slow
        rB rW out i.2 base edge root hr hn U
      simp only [k, ite_eq_left hi, hz, zero_div, norm_zero, zero_mul, ENNReal.ofReal_zero]
      exact bot_le
    have hnonempty : (sites U).Nonempty := ⟨edge.1.1, Finset.mem_union_left _ (by simp [rgTorusEdgeOrbitSupport])⟩
    have hsub : sites U ⊆ S := Finset.union_subset_union hmarks Finset.Subset.rfl
    have hlen := torusFirstTrees_quotientTreeLength_subset_le_twice Γ Prod.fst
      (sites U) S hnonempty hsub
    have hcost := torusFirstTrees_quotientTreeLength_nonneg Γ Prod.fst S
    have hsize : 0 ≤ size := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hweight : a * ell (sites U) ≤ η * size + s * ell S := by
      calc
        a * ell (sites U) ≤ a * (2 * ell S) := mul_le_mul_of_nonneg_left hlen ha
        _ = (2*a) * ell S := by ring
        _ ≤ s * ell S := mul_le_mul_of_nonneg_right has hcost
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hη hsize)
    simp only [k, ite_eq_left hi]
    rw [norm_div, Complex.norm_natCast, div_mul_eq_mul_div,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos (i.1+1)),
      ENNReal.ofReal_natCast, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ bot_le
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hweight.trans_eq (add_comm _ _))) (norm_nonneg _)
  · simp only [k, if_neg hi, norm_zero, zero_mul, ENNReal.ofReal_zero, Finset.sum_const_zero, le_rfl]

end TiltedIsing.Impl.RG

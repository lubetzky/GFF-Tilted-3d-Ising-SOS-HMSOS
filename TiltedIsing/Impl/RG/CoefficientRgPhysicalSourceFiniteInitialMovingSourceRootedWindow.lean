-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedOutput
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece
import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputComparison
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRestriction

/-! # The weighted derivative defect in the same coordinates as its limit -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- The finite output bound also applies in an ordered subwindow, with
the exact local phase used by the fixed-output comparison. Restriction
preserves the original coefficients and the phase has unit norm
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstTrees_movingSourceRootedWindowSum_le_of_mass
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d e : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ) (rB rW s η a : ℝ)
    (ha : 0 ≤ a) (has : 2*a ≤ s) (hη : 0 ≤ η)
    (out : Fin (2*e) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (f : Fin (2*d) ↪o Fin (2*e)) (p : Fin (2*d) → HexVertex)
    (hf : (out : Fin (2*e) → _) ∘ f = quotientHex (rgPeriodLattice T.basis) ∘ p)
    (base : TorusFirstTreesInput T F → ℂ)
    (edge : RGTorusEdgeOrbit T) (V : Finset (Finset (Fin (2*d))))
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hmass : torusFirstTreesMovingSourceRootedDerivativeMass w y fast slow rB rW s η
      out base edge ≤ B) :
    let Γ := rgPeriodLattice T.basis
    let k (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) U :=
      if ∃ j P, i.2 j = Sum.inl P then
        torusFirstTreesMovingMarkedTorusTerm w y fast slow rB rW p U base edge i else 0
    (∑ U ∈ V, ENNReal.ofReal (‖∑' i, k i U‖ *
      Real.exp (a * torusFirstTreesQuotientTreeLength Γ Prod.fst
        (rgTorusEdgeOrbitSupport edge ∪ U.image (quotientHex Γ ∘ p))))) ≤ B := by
  intro Γ k
  let coeff (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) U :=
    if ∃ j P, i.2 j = Sum.inl P then
      deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
        (fun g => if g = edge then t else 0) U) 0 / ((i.1+1).factorial : ℂ) else 0
  have h := torusFirstTrees_movingSourceRootedOutputSum_le_of_mass w y fast slow rB rW s η a ha has hη
    out base edge (V.image (fun U => U.image f)) B hB hmass
  change (∑ U ∈ V.image (fun U => U.image f), ENNReal.ofReal (‖∑' i, coeff i U‖ *
    Real.exp (a * torusFirstTreesQuotientTreeLength Γ Prod.fst (rgTorusEdgeOrbitSupport edge ∪ U.image out)))) ≤ B at h
  rw [Finset.sum_image (fun _ _ _ _ eq => Finset.image_injective f.injective eq)] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun U _ => ?_) h
  have hterm (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :
      k i U = torusFirstTreesBulkPhase y p U * coeff i (U.image f) := by
    by_cases hi : ∃ j P, i.2 j = Sum.inl P
    · simp only [k, coeff, hi, if_true, torusFirstTreesMovingMarkedTorusTerm, torusFirstTreesBulkPhase]
      rw [← hf, torusFirstTrees_movingSiteTupleDerivative_restrict, div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl
    · simp only [k, coeff, if_neg hi, mul_zero]
  have hsites : (U.image f).image out = U.image (quotientHex Γ ∘ p) := by
    rw [Finset.image_image, hf]
  simp_rw [hterm, tsum_mul_left, norm_mul, torusFirstTrees_bulkPhase_norm, one_mul, hsites]

end TiltedIsing.Impl.RG

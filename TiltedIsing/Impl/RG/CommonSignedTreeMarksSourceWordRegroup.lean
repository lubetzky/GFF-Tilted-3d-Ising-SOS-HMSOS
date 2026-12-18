-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordTaylor

/-! # Signed regrouping by source multiplicity -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped ENNReal BigOperators

private theorem sourceWordFactor_fibre {m : ℕ} (μ : FirstBulkSourceMultiIndex) :
    (∑' e : {e : Fin m → CoefficientRgEdge // counts e = μ}, sourceWordFactor e.val) =
      if μ.sum (fun _ k => k) = m then 1 else 0 := by
  classical
  let D (e : Fin m → CoefficientRgEdge) := counts e
  let W (e : Fin m → CoefficientRgEdge) := ENNReal.ofReal ‖sourceWordFactor e‖
  let g (ν : FirstBulkSourceMultiIndex) : ℝ≥0∞ := if ν = μ then 1 else 0
  have h := tsum_sourceMultiplicity_factorial (A := CoefficientRgEdge) m g
  change (∑' e, ENNReal.ofReal ((∏ b ∈ (D e).support, (((D e b).factorial : ℝ))) /
    (m.factorial : ℝ)) * g (D e)) = _ at h
  have hW : (∑' e, W e * g (D e)) =
      ∑' ν, if ν.sum (fun _ k => k) = m then g ν else 0 := by
    refine (tsum_congr fun e => ?_).trans h
    unfold W
    rw [norm_sourceWordFactor]
  have hLeft : (∑' e, W e * g (D e)) =
      ∑' e : {e : Fin m → CoefficientRgEdge // counts e = μ}, W e.val := by
    change _ = ∑' e : ↑({u | counts u = μ} : Set (Fin m → CoefficientRgEdge)), W e.val
    rw [tsum_subtype]
    apply tsum_congr
    intro e
    by_cases he : counts e = μ <;> simp [D, g, he]
  have hRight : (∑' ν, if ν.sum (fun _ k => k) = m then g ν else 0) =
      if μ.sum (fun _ k => k) = m then 1 else 0 := by
    rw [tsum_eq_single μ]
    · simp [g]
    · intro ν hν
      simp [g, hν]
  have hsum := hLeft.symm.trans (hW.trans hRight)
  have hReal := congrArg ENNReal.toReal hsum
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hReal
  simp only [W, ENNReal.toReal_ofReal (norm_nonneg _)] at hReal
  have hCast := congrArg Complex.ofReal hReal
  rw [Complex.ofReal_tsum] at hCast
  calc
    _ = ∑' e : {e : Fin m → CoefficientRgEdge // counts e = μ},
        (‖sourceWordFactor e.val‖ : ℂ) := by
      apply tsum_congr
      intro e
      rw [norm_sourceWordFactor]
      push_cast
      rfl
    _ = _ := by
      rw [hCast]
      split_ifs <;> simp

/-- Under absolute summability the signed sum over all orderings
reconstructs the degree slice of the monomial series. -/
theorem tsum_sourceWords_eq_monomialDegree_of_summable (m : ℕ)
    (f : FirstBulkSourceMultiIndex → ℂ)
    (hs : Summable fun e : Fin m → CoefficientRgEdge => ‖sourceWordFactor e * f (counts e)‖) :
    (∑' e : Fin m → CoefficientRgEdge, sourceWordFactor e * f (counts e)) =
      ∑' μ : FirstBulkSourceMultiIndex, if μ.sum (fun _ k => k) = m then f μ else 0 := by
  classical
  let D (e : Fin m → CoefficientRgEdge) := counts e
  let E := Equiv.sigmaFiberEquiv D
  let g (e : Fin m → CoefficientRgEdge) := sourceWordFactor e * f (D e)
  have hE : Summable (g ∘ E) := E.summable_iff.mpr hs.of_norm
  calc
    _ = ∑' u, (g ∘ E) u := (E.tsum_eq g).symm
    _ = ∑' μ, ∑' e : {e : Fin m → CoefficientRgEdge // counts e = μ},
        sourceWordFactor e.val * f μ := by
      rw [hE.tsum_sigma]
      apply tsum_congr
      intro μ
      apply tsum_congr
      intro e
      exact congrArg (fun ν => sourceWordFactor e.val * f ν) e.property
    _ = _ := by
      apply tsum_congr
      intro μ
      rw [tsum_mul_right, sourceWordFactor_fibre]
      split_ifs <;> simp

end TiltedIsing.Impl.RG.P188

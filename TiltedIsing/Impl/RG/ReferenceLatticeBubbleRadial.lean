-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleRescale
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- A radial profile is determined by its restriction to the positive first axis. -/
theorem referenceLatticeProfile_chi_eq_radial (χ : ReferenceLatticeProfile) (q : ℝ × ℝ) :
    χ.chi q = χ.chi (momentumNorm q, 0) := by
  apply χ.chi_radial
  simp [momentumNorm, abs_of_nonneg (momentumNorm_nonneg q)]

/-- The derivative of the Euclidean radial coordinate along an affine line. -/
theorem referenceLatticeBubble_momentumNorm_line_hasDerivAt
    (q v : ℝ × ℝ) (hq : momentumNorm q ≠ 0) :
    HasDerivAt (fun t : ℝ => momentumNorm (q + t • v))
      ((q.1 * v.1 + q.2 * v.2) / momentumNorm q) 0 := by
  have hs : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := by
    intro h
    apply hq
    simp [momentumNorm, h]
  have hsq : HasDerivAt (fun t : ℝ => (q.1 + t * v.1) ^ 2 + (q.2 + t * v.2) ^ 2)
      (2 * (q.1 * v.1 + q.2 * v.2)) 0 := by
    convert (((hasDerivAt_const 0 q.1).add ((hasDerivAt_id 0).mul_const v.1)).pow 2).add
      (((hasDerivAt_const 0 q.2).add ((hasDerivAt_id 0).mul_const v.2)).pow 2) using 1
    · ext t
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp
      ring
  have h := hsq.sqrt (by simpa using hs)
  convert h using 1 <;> simp [momentumNorm, Prod.smul_mk, div_eq_mul_inv] <;> ring

/-- The directional derivative of a smooth radial profile at nonzero momentum. -/
theorem referenceLatticeProfile_fderiv_radial (χ : ReferenceLatticeProfile)
    (q v : ℝ × ℝ) (hq : momentumNorm q ≠ 0) :
    (fderiv ℝ χ.chi q) v =
      deriv (fun r : ℝ => χ.chi (r, 0)) (momentumNorm q) *
        ((q.1 * v.1 + q.2 * v.2) / momentumNorm q) := by
  let f : ℝ → ℝ := fun r => χ.chi (r, 0)
  have hf' : ContDiff ℝ 1 f :=
    (χ.chi_contDiff.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hf : DifferentiableAt ℝ f (momentumNorm q) :=
    hf'.contDiffAt.differentiableAt_one
  have hline : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    convert (hasDerivAt_const (0 : ℝ) q).add
      ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;> simp [funext_iff]
  have hleft := (χ.chi_contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hline
  have hright : HasDerivAt (fun t : ℝ => f (momentumNorm (q + t • v)))
      (deriv f (momentumNorm q) * ((q.1 * v.1 + q.2 * v.2) / momentumNorm q)) 0 := by
    have hf0 : HasDerivAt f (deriv f (momentumNorm q))
        (momentumNorm (q + (0 : ℝ) • v)) := by simpa using hf.hasDerivAt
    exact hf0.comp 0 (referenceLatticeBubble_momentumNorm_line_hasDerivAt q v hq)
  have heq : (fun t : ℝ => χ.chi (q + t • v)) =
      (fun t : ℝ => f (momentumNorm (q + t • v))) := by
    funext t
    exact referenceLatticeProfile_chi_eq_radial χ _
  change HasDerivAt (fun t : ℝ => χ.chi (q + t • v)) _ 0 at hleft
  rw [heq] at hleft
  simpa [f] using hleft.unique hright

end TiltedIsing.Impl.RG

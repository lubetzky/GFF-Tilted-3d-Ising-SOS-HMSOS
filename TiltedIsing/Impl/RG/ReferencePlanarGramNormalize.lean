-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarShellMass
import Mathlib.Tactic

/-! # Normalized Gram vectors

A positive common Gram bound can be factored out of both vector families.
This prepares the unit-vector residual determinant estimate for shell bounds.
-/

public section
open MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Normalize two Gram families by their common positive norm bound. -/
theorem referencePlanar_gram_normalize
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : ι → H) (r : ℝ) (hr : 0 < r)
    (hA : ∀ i, ‖A i‖ ≤ r) (hB : ∀ i, ‖B i‖ ≤ r) :
    ∃ A' B' : ι → H, (∀ i, ‖A' i‖ ≤ 1) ∧ (∀ i, ‖B' i‖ ≤ 1) ∧
      ∀ i j, ⟪A i, B j⟫_ℂ = (r ^ 2 : ℂ) * ⟪A' i, B' j⟫_ℂ := by
  refine ⟨fun i => ((r⁻¹ : ℝ) : ℂ) • A i, fun i => ((r⁻¹ : ℝ) : ℂ) • B i, ?_, ?_, ?_⟩
  · intro i
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (hA i) (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)
  · intro i
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (hB i) (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)
  · intro i j
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp

/-- The actual planar shell covariance has a unit-vector Gram representation
with its scale factored out. -/
theorem referencePlanar_shellOccurrence_unit_gram :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (m : ℕ)
      (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ),
      let H := PiLp 2 (fun _ : Bool => Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
      ∃ U V : Fin m → H,
        (∀ i, ‖U i‖ ≤ 1) ∧ (∀ i, ‖V i‖ ≤ 1) ∧
        ∀ i k, (if χ i = ψ k then
          -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator j (χ i))
            (-(x i - y k)) else 0) =
          ((C * (2 : ℝ) ^ j : ℝ) : ℂ) * ⟪U i, V k⟫_ℂ := by
  obtain ⟨C, hC, hgram⟩ := referencePlanar_shellOccurrence_uniform_gram
  refine ⟨C, hC, ?_⟩
  intro j m χ ψ x y
  obtain ⟨U, V, huv, hu, hv⟩ := hgram j m χ ψ x y
  have hp : 0 < C * (2 : ℝ) ^ j := mul_pos hC (by positivity)
  obtain ⟨U', V', hu', hv', heq⟩ :=
    referencePlanar_gram_normalize U V (Real.sqrt (C * (2 : ℝ) ^ j))
      (Real.sqrt_pos.2 hp) hu hv
  refine ⟨U', V', hu', hv', ?_⟩
  intro i k
  rw [huv, heq, ← Complex.ofReal_pow, Real.sq_sqrt hp.le]

end TiltedIsing.Impl.RG

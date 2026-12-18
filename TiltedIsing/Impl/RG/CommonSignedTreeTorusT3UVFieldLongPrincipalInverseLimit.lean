-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSectionInverse
import Mathlib.Tactic

/-! # Neumann truncations at the physical principal covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Transfer PhysicalT3Successor
open scoped Classical Matrix Matrix.Norms.Operator Topology

private theorem uvSection_geometric_tendsto_of_conjugate
    {m : ℕ} (A D E : Matrix (Fin m) (Fin m) ℂ)
    (hDE : D * E = 1) (hED : E * D = 1)
    (h : ‖E * A * D‖ < 1) :
    Tendsto (fun N : ℕ => ∑ r ∈ Finset.range (N+1), A^r) atTop (𝓝 (1-A)⁻¹) := by
  let K := E * A * D
  have hsum : (∑' r : ℕ, K^r) = (1-K)⁻¹ := (Matrix.inv_eq_right_inv (mul_neg_geom_series K h)).symm
  have hlim := (summable_geometric_of_norm_lt_one h).hasSum.tendsto_sum_nat
  change Tendsto (fun N : ℕ => ∑ r ∈ Finset.range N, K^r) atTop (𝓝 (∑' r : ℕ, K^r)) at hlim
  rw [hsum] at hlim
  have hpow (r : ℕ) : K^r = E * A^r * D := by
    induction r with
    | zero => simp [hED]
    | succ r ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [K, Matrix.mul_assoc, ← Matrix.mul_assoc D E, hDE, one_mul]
  have hback (N : ℕ) :
      D * (∑ r ∈ Finset.range (N+1), K^r) * E =
        ∑ r ∈ Finset.range (N+1), A^r := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [hpow, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, hDE, one_mul,
      Matrix.mul_assoc, hDE, mul_one]
  have hinv : D * (1-K)⁻¹ * E = (1-A)⁻¹ := by
    have heq : 1-K = E * (1-A) * D := by
      simp [K, Matrix.mul_sub, Matrix.sub_mul, hED]
    have hD : D⁻¹ = E := by
      exact Matrix.inv_eq_right_inv hDE
    have hE : E⁻¹ = D := by
      exact Matrix.inv_eq_right_inv hED
    rw [heq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hD, hE,
      ← Matrix.mul_assoc, hDE, one_mul, Matrix.mul_assoc, hDE, mul_one]
  have hnext : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_add_atTop_nat 1
  simpa only [Function.comp_def, hback, hinv] using
    (tendsto_const_nhds (x := D)).mul (hlim.comp hnext) |>.mul (tendsto_const_nhds (x := E))

/-- The geometric truncations used by the principal section jets converge at parameter one
to the actual finite inverse. The smallness test is in normalized jet coordinates. -/
theorem uvPrincipalSection_inverse_tendsto_of_rate
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg)
    (hκ : 0 ≤ κ) (hsmall : 6 * Fintype.card JetLeg * Ci * ‖P.y‖ < 1)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    Tendsto (fun N : ℕ => ∑ r ∈ Finset.range (N+1), (-(J.transpose*C))^r)
      atTop (𝓝 (1 + J.transpose*C)⁻¹) := by
  intro C J
  let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
  have hd (i : Fin m) : d i ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr P.s0.property.ne')
  let D := Matrix.diagonal d
  let E := Matrix.diagonal (fun i => (d i)⁻¹)
  have hDE : D * E = 1 := by
    simp only [D, E, Matrix.diagonal_mul_diagonal, mul_inv_cancel₀ (hd _), Matrix.diagonal_one]
  have hED : E * D = 1 := by
    simp only [D, E, Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (hd _), Matrix.diagonal_one]
  let A := physicalT3NeumannInsertion C J false
  have hconj : E * A * D = physicalT3NeumannInsertion (E*C*E) (D*J*D) false := by
    have h := uvSection_neumannDenominator_diagonal_conj d hd C J false
    change E * (1-A) * D = _ at h
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hED, sub_right_inj] using h
  have hrow := uvPrincipalReceivingInsertion_rowMass_of_control P O H
    (a := 0) le_rfl (by simpa using mul_nonneg hκ (Real.sqrt_nonneg P.s0.val)) ix false
  let r := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
  have hr : 0 ≤ r := by dsimp only [r]; positivity [H.line_pos]
  have hnorm : ‖E * A * D‖ ≤ r := by
    rw [Matrix.linfty_opNorm_def]
    change (Finset.univ.sup fun l : Fin m => ∑ j, ‖(E*A*D) l j‖₊) ≤ (⟨r, hr⟩ : NNReal)
    apply Finset.sup_le_iff.mpr
    intro l _
    change (↑(∑ j, ‖(E*A*D) l j‖₊) : ℝ) ≤ r
    rw [NNReal.coe_sum, hconj]
    simpa [firstIntegrationSpatialWeight_eq_exp_hexNorm, D, E, d, C, J, r] using hrow l
  have hlim := uvSection_geometric_tendsto_of_conjugate A D E hDE hED (hnorm.trans_lt hsmall)
  have htrans : Continuous (Matrix.transpose : Matrix (Fin m) (Fin m) ℂ → _) := by
    fun_prop
  simpa only [Function.comp_def, A, physicalT3NeumannInsertion, Bool.false_eq_true, ite_false,
    sub_neg_eq_add, Matrix.transpose_sum, Matrix.transpose_pow, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
    Matrix.transpose_one] using
    (htrans.tendsto _).comp hlim

end TiltedIsing.Impl.RG.Packet3

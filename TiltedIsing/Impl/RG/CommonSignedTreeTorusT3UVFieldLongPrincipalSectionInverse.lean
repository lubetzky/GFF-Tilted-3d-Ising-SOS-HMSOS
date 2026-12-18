-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalReceivingPower
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Weighted inversion in the finite principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer PhysicalT3Successor
open scoped Classical Matrix Matrix.Norms.Operator

/-- Weighted row mass is submultiplicative for a finite section, with the two
position maps left independent so the result also applies to a rectangular lift. -/
theorem uvSection_weightedMul_row_le {I J K : Type*} [Fintype J] [Fintype K]
    (x : I → Pt) (y : J → Pt) (z : K → Pt)
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) {a M : ℝ} (ha : 0 ≤ a)
    (hB : ∀ j, ∑ k, firstIntegrationSpatialWeight a (y j - z k) * ‖B j k‖ ≤ M)
    (i : I) :
    ∑ k, firstIntegrationSpatialWeight a (x i - z k) * ‖(A * B) i k‖ ≤
      (∑ j, firstIntegrationSpatialWeight a (x i - y j) * ‖A i j‖) * M := by
  let w := firstIntegrationSpatialWeight a
  have hw (u : Pt) : 0 ≤ w u := Real.exp_nonneg _
  calc
    _ ≤ ∑ k, ∑ j, (w (x i - y j) * ‖A i j‖) * (w (y j - z k) * ‖B j k‖) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Matrix.mul_apply]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw _)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, mul_mul_mul_comm]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [← sub_add_sub_cancel (x i) (y j) (z k)]
      exact firstIntegrationSpatialWeight_add_le a ha _ _
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hB j) (mul_nonneg (hw _) (norm_nonneg _))

/-- Inverting the actual finite section preserves a weighted row reserve.
The bound is independent of the section cardinality. -/
theorem uvSection_weightedInverse_row_le_of_mass {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → Pt) (A : Matrix I I ℂ) {a r : ℝ} (ha : 0 ≤ a) (hr : r < 1)
    (hA : ∀ i, ∑ j, firstIntegrationSpatialWeight a (x i - x j) * ‖A i j‖ ≤ r)
    (i : I) :
    ∑ j, firstIntegrationSpatialWeight a (x i - x j) * ‖(1 + A)⁻¹ i j‖ ≤ (1-r)⁻¹ := by
  let B := (1 + A)⁻¹
  let w := firstIntegrationSpatialWeight a
  let mass (k : I) := ∑ j, w (x k - x j) * ‖B k j‖
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ mass ⟨i, Finset.mem_univ i⟩
  have hM : ∀ l, mass l ≤ mass k := fun l => hk l (Finset.mem_univ l)
  have hnonneg : 0 ≤ mass k := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hplain (l : I) : ∑ j, ‖A l j‖ ≤ r := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans (hA l)
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_firstIntegrationSpatialWeight ha _)
  have hr0 : 0 ≤ r := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hplain i)
  have hNorm : ‖A‖ ≤ r := by
    rw [Matrix.linfty_opNorm_def]
    change (Finset.univ.sup fun l : I => ∑ j, ‖A l j‖₊) ≤ (⟨r, hr0⟩ : NNReal)
    apply Finset.sup_le_iff.mpr
    intro l _
    change (↑(∑ j, ‖A l j‖₊) : ℝ) ≤ r
    rw [NNReal.coe_sum]
    change (∑ j, ‖A l j‖) ≤ r
    exact hplain l
  have hdet : IsUnit (1 + A).det := by
    apply (Matrix.isUnit_iff_isUnit_det (1 + A)).mp
    have hn : ‖-A‖ < 1 := (norm_neg A).trans_lt (hNorm.trans_lt hr)
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hn
  have hEq : B = 1 - A * B := by
    apply eq_sub_of_add_eq
    calc
      B + A * B = (1 + A) * B := by rw [Matrix.add_mul, one_mul]
      _ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hOne : ∑ j : I, w (x k - x j) * ‖(1 : Matrix I I ℂ) k j‖ = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [w, firstIntegrationSpatialWeight_eq_exp_hexNorm,
        torusFirstStepHexNorm_zero]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hbound : mass k ≤ 1 + r * mass k := by
    calc
      mass k ≤ ∑ j, w (x k - x j) * (‖(1 : Matrix I I ℂ) k j‖ + ‖(A * B) k j‖) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
          (Real.exp_nonneg _)
        rw [congrArg (fun C : Matrix I I ℂ => C k j) hEq]
        exact norm_sub_le _ _
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib, hOne]
        exact add_le_add_right ((uvSection_weightedMul_row_le x x x A B ha hM k).trans
          (mul_le_mul_of_nonneg_right (hA k) hnonneg)) 1
  apply (hM i).trans
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hr)]
  linarith

/-- The actual section inverse in normalized jet coordinates has a weighted row cap in
both colours. The rate comparison is explicit in the norm used by the shell control. -/
theorem uvPrincipalSection_normalizedInverse_weightedRow_le_of_rate
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (hrate : 2*a ≤ κ * Real.sqrt P.s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖P.y‖ < 1)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) (black : Bool) :
    let z i := (ix i).2.val
    let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
    let D := Matrix.diagonal d
    let D' := Matrix.diagonal (fun i => (d i)⁻¹)
    let C := D' * vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix * D'
    let J := D * vacuumPlanarSpatial_windowCompensator P V ix * D
    let K := physicalT3NeumannInsertion C J black
    ∀ i, ∑ j, firstIntegrationSpatialWeight a (z i - z j) * ‖(1 - K)⁻¹ i j‖ ≤
      (1 - 6 * Fintype.card JetLeg * Ci * ‖P.y‖)⁻¹ := by
  intro z d D D' C J K i
  have hK := uvPrincipalReceivingInsertion_rowMass_of_control P O H ha hrate ix black
  have hneg (l : Fin m) : ∑ j, firstIntegrationSpatialWeight a (z l - z j) * ‖(-K) l j‖ ≤
      6 * Fintype.card JetLeg * Ci * ‖P.y‖ := by
    simpa only [Matrix.neg_apply, norm_neg] using hK l
  simpa only [sub_eq_add_neg] using uvSection_weightedInverse_row_le_of_mass z (-K) ha hsmall hneg i

/-- Returning from normalized jet coordinates uses one diagonal factor at the
readout. A lift supported on zero jets has diagonal factor one at its input. -/
theorem uvSection_lift_mul_inverse_mul_diagonal
    {I J : Type*} [Fintype J] [DecidableEq J]
    (d : J → ℂ) (hd : ∀ j, d j ≠ 0)
    (A : Matrix J J ℂ) (L : Matrix I J ℂ) (hL : ∀ i j, L i j ≠ 0 → d j = 1) :
    let D := Matrix.diagonal d
    let D' := Matrix.diagonal (fun j => (d j)⁻¹)
    L * A⁻¹ * D = L * (D' * A * D)⁻¹ := by
  intro D D'
  have hDD' : D * D' = 1 := by
    simp only [D, D', Matrix.diagonal_mul_diagonal, mul_inv_cancel₀ (hd _), Matrix.diagonal_one]
  have hD'D : D' * D = 1 := by
    simp only [D, D', Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (hd _), Matrix.diagonal_one]
  have hdet : IsUnit D.det := by
    change IsUnit (Matrix.diagonal d).det
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => hd j)
  have hdet' : IsUnit D'.det := by
    change IsUnit (Matrix.diagonal (fun j => (d j)⁻¹)).det
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hd j))
  have hD : D⁻¹ = D' := by
    rw [← Matrix.nonsing_inv_mul_cancel_left D D' hdet, hDD', mul_one]
  have hD' : D'⁻¹ = D := by
    rw [← Matrix.nonsing_inv_mul_cancel_left D' D hdet', hD'D, mul_one]
  have hLD : L * D' = L := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hz : L i j = 0
    · simp [hz]
    · simp [hL i j hz]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hD, hD', ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hLD]

/-- Normalizing the two colour matrices conjugates the same finite insertion.
In particular the inverse controlled by the weighted estimate is the normalized
inverse of the section matrix, in either colour order. -/
theorem uvSection_neumannDenominator_diagonal_conj
    {m : ℕ} (d : Fin m → ℂ) (hd : ∀ i, d i ≠ 0)
    (C J : Matrix (Fin m) (Fin m) ℂ) (black : Bool) :
    let D := Matrix.diagonal d
    let D' := Matrix.diagonal (fun i => (d i)⁻¹)
    D' * (1 - physicalT3NeumannInsertion C J black) * D =
      1 - physicalT3NeumannInsertion (D' * C * D') (D * J * D) black := by
  intro D D'
  have hD'D : D' * D = 1 := by
    simp only [D, D', Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (hd _), Matrix.diagonal_one]
  have hK :
      physicalT3NeumannInsertion (D' * C * D') (D * J * D) black =
        D' * physicalT3NeumannInsertion C J black * D := by
    cases black <;>
      simp only [physicalT3NeumannInsertion, Bool.false_eq_true, ite_false, ite_true,
        Matrix.transpose_mul, D, D', Matrix.diagonal_transpose, mul_neg, neg_mul,
        Matrix.mul_assoc] <;>
      rw [← Matrix.mul_assoc (Matrix.diagonal (fun l => (d l)⁻¹)) (Matrix.diagonal d),
        show Matrix.diagonal (fun l => (d l)⁻¹) * Matrix.diagonal d = 1 from hD'D, one_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, hD'D, hK]

end TiltedIsing.Impl.RG.Packet3

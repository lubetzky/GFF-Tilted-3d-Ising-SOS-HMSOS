-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelMassPlane
import Mathlib.Tactic

/-! # The plane slot constant is bounded by the condition number of the adapted chart

Step (b5), scale comparison, uniformity in the chart.  For every adapted chart `D` the constant
`planeSlotConst D` satisfies
`planeSlotConst D * (2 * d_*) ≤ 4 ‖pair⁻¹‖² ‖A⁻¹‖ ‖A‖`,
where `A = D.A` is the adapted coordinate map and `pair⁻¹` the inverse of the Euclidean pair
coordinates of the sampling plane.  The scale `d_*` cancels: the lattice displacement matrix of
the oriented reference parameters has entries `|A_ij| / d_*`. -/

public section

open Classical

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section Matrix

/-- A matrix with entries of modulus at most `m` acts on `ℝ × ℝ` with norm at most `2 m`. -/
theorem norm_referenceLatticeMatrixApply_le (B : Matrix (Fin 2) (Fin 2) ℝ) {m : ℝ}
    (hB : ∀ i j, |B i j| ≤ m) (y : ℝ × ℝ) :
    ‖referenceLatticeMatrixApply B y‖ ≤ 2 * m * ‖y‖ := by
  have h1 : |y.1| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using (norm_fst_le y)
  have h2 : |y.2| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using (norm_snd_le y)
  have hm : 0 ≤ m := (abs_nonneg _).trans (hB 0 0)
  have hy : 0 ≤ ‖y‖ := norm_nonneg _
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    calc |(referenceLatticeMatrixApply B y).1| = |B 0 0 * y.1 + B 0 1 * y.2| := rfl
      _ ≤ |B 0 0 * y.1| + |B 0 1 * y.2| := abs_add_le _ _
      _ = |B 0 0| * |y.1| + |B 0 1| * |y.2| := by rw [abs_mul, abs_mul]
      _ ≤ m * ‖y‖ + m * ‖y‖ :=
          add_le_add (mul_le_mul (hB 0 0) h1 (abs_nonneg _) hm)
            (mul_le_mul (hB 0 1) h2 (abs_nonneg _) hm)
      _ = 2 * m * ‖y‖ := by ring
  · rw [Real.norm_eq_abs]
    calc |(referenceLatticeMatrixApply B y).2| = |B 1 0 * y.1 + B 1 1 * y.2| := rfl
      _ ≤ |B 1 0 * y.1| + |B 1 1 * y.2| := abs_add_le _ _
      _ = |B 1 0| * |y.1| + |B 1 1| * |y.2| := by rw [abs_mul, abs_mul]
      _ ≤ m * ‖y‖ + m * ‖y‖ :=
          add_le_add (mul_le_mul (hB 1 0) h1 (abs_nonneg _) hm)
            (mul_le_mul (hB 1 1) h2 (abs_nonneg _) hm)
      _ = 2 * m * ‖y‖ := by ring

/-- The operator norm of the lattice-to-plane coordinate map is bounded by the norm of the
inverse pair coordinates times twice a bound on the entries of the lattice displacement matrix. -/
theorem norm_planeLatticeEquiv_le (P : GMT20Parameters) {s : ℝ} (hs : 0 < s) {m : ℝ}
    (hm : ∀ i j, |latticeDispMatrix P s i j| ≤ m) :
    ‖(planeLatticeEquiv P hs : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ ≤
      ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ * (2 * m) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  change ‖referencePairCoordinates.symm (referenceLatticeMatrixApply (latticeDispMatrix P s) y)‖ ≤ _
  calc ‖referencePairCoordinates.symm (referenceLatticeMatrixApply (latticeDispMatrix P s) y)‖
      ≤ ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ *
          ‖referenceLatticeMatrixApply (latticeDispMatrix P s) y‖ :=
        (referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane).le_opNorm _
    _ ≤ ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ *
          (2 * m * ‖y‖) :=
        mul_le_mul_of_nonneg_left (norm_referenceLatticeMatrixApply_le _ hm y) (norm_nonneg _)
    _ = _ := by ring

/-- A component of a continuous linear map of `ℝ × ℝ` is bounded by its operator norm at a
point of norm at most one. -/
theorem abs_comp_le_opNorm (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
    |(L v).1| ≤ ‖L‖ ∧ |(L v).2| ≤ ‖L‖ := by
  have h : ‖L v‖ ≤ ‖L‖ :=
    (L.le_opNorm v).trans (by nlinarith [norm_nonneg L, norm_nonneg v])
  exact ⟨by simpa [Real.norm_eq_abs] using (norm_fst_le (L v)).trans h,
    by simpa [Real.norm_eq_abs] using (norm_snd_le (L v)).trans h⟩

/-- The entries of the adapted matrix of the oriented datum are bounded by the operator norm of
`D.A`. -/
theorem abs_referenceLatticeOrientedMatrix_le (D : AdaptedInfraredCutoffData) (i j : Fin 2) :
    |referenceLatticeOrientedMatrix D i j| ≤ ‖(D.A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ := by
  have e1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have e2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have a1 := abs_comp_le_opNorm (D.A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) _ e1
  have a2 := abs_comp_le_opNorm (D.A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) _ e2
  unfold referenceLatticeOrientedMatrix referenceLatticeOriented
  split_ifs with h
  · fin_cases i <;> fin_cases j <;>
      simp only [referenceLatticeAdaptedMatrix, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one] <;>
      first | exact a1.1 | exact a1.2 | exact a2.1 | exact a2.2
  · fin_cases i <;> fin_cases j <;>
      simp only [referenceLatticeAdaptedMatrix, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one] <;>
      first | exact a1.2 | exact a2.2 |
        (change |-(_ : ℝ)| ≤ _; rw [abs_neg]; first | exact a1.1 | exact a2.1)

end Matrix

section Slot

/-- The lattice displacement matrix of the oriented reference parameters at the half initial
radius has entries of modulus at most `‖A‖ / d_*`. -/
theorem abs_latticeDispMatrix_packet7C3_le (D : AdaptedInfraredCutoffData) (i j : Fin 2) :
    |latticeDispMatrix (packet7C3Parameters D) (packet7InitialRadius D / 2) i j| ≤
      ‖(D.A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ / D.shell.dStar.val := by
  have hd : 0 < D.shell.dStar.val := D.shell.dStar.property
  have hdet := referenceLatticeOriented_det_pos D
  have hsq : 0 < Real.sqrt (referenceLatticeOrientedMatrix D).det := Real.sqrt_pos.mpr hdet
  have hsd : (packet7C3Parameters D).sqrtDisc = Real.sqrt (referenceLatticeOrientedMatrix D).det := by
    unfold GMT20Parameters.sqrtDisc
    rw [packet7C3_discriminant_eq]
  have hs : packet7InitialRadius D / 2 =
      D.shell.dStar.val / Real.sqrt (referenceLatticeOrientedMatrix D).det := by
    unfold packet7InitialRadius; ring
  have key : (packet7InitialRadius D / 2)⁻¹ * (packet7C3Parameters D).sqrtDisc⁻¹ =
      D.shell.dStar.val⁻¹ := by
    rw [hsd, hs]; field_simp
  have h : ∀ a : ℝ, |(packet7InitialRadius D / 2)⁻¹ * ((packet7C3Parameters D).sqrtDisc⁻¹ * a)| =
      D.shell.dStar.val⁻¹ * |a| := by
    intro a
    rw [← mul_assoc, key, abs_mul, abs_of_pos (inv_pos.mpr hd)]
  have hA := abs_referenceLatticeOrientedMatrix_le D
  have hle : ∀ a : ℝ, |a| ≤ ‖(D.A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ →
      D.shell.dStar.val⁻¹ * |a| ≤ ‖(D.A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ / D.shell.dStar.val := by
    intro a ha
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hd.le)
  fin_cases i <;> fin_cases j <;>
    simp only [latticeDispMatrix, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one] <;>
    refine (h _).le.trans (hle _ ?_)
  · rw [abs_neg]; exact hA 1 0
  · exact hA 0 0
  · rw [abs_neg]; exact hA 1 1
  · exact hA 0 1

/-- **Scale comparison, chart form.**  The slot constant times twice the scale `d_*` is bounded by
a chart-independent multiple of the condition number of the adapted coordinate map. -/
theorem planeSlotConst_mul_le (D : AdaptedInfraredCutoffData) :
    planeSlotConst D * (2 * D.shell.dStar.val) ≤
      4 * ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ ^ 2 *
        ‖(D.A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖(D.A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ := by
  have hd : 0 < D.shell.dStar.val := D.shell.dStar.property
  have hE := norm_planeLatticeEquiv_le (packet7C3Parameters D) (planeHalf_pos D)
    (abs_latticeDispMatrix_packet7C3_le D)
  set a := ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ with ha
  set b := ‖(D.A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ with hb
  set c := ‖(D.A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ with hc
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  unfold planeSlotConst
  calc a * b * ‖(planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
        (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ * (2 * D.shell.dStar.val)
      ≤ a * b * (a * (2 * (c / D.shell.dStar.val))) * (2 * D.shell.dStar.val) := by
        gcongr
    _ = 4 * a ^ 2 * b * c := by field_simp; ring

end Slot

end TiltedIsing.Impl.Reference.Packet7R1

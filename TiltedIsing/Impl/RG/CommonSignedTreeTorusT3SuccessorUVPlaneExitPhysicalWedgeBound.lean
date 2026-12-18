-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOmittedCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveGeometry
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # A bound on the section wedge uniform in the window

The coefficient `uvPlaneSectionWedge` of four section generators is a coordinate of a wedge of four
vectors of a four-dimensional space, hence bounded by the fourth power of a bound for the `ℓ¹`
norm of each emitted generator. The emission is a fixed linear map composed with the grid emission,
whose generators have `ℓ¹` norm at most a constant depending on the finitely many retained modes
and the jet multipliers on them, not on the window.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The wedge of four generators is bounded by the fourth power of a bound of the `ℓ¹` norm of each
emitted generator. -/
theorem uvPlaneSectionWedge_norm_le {m d : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (I : Finset (Fin (2 * d))) {S : ℝ}
    (hS : ∀ a : JetLeg × V, ∑ k, ‖emit (vacuumPlanarSpatial_jetGenerator ix a) k‖ ≤ S)
    (α : Fin 4 → JetLeg) (x : Fin 4 → V) :
    ‖uvPlaneSectionWedge ix emit I α x‖ ≤ S ^ 4 := by
  unfold uvPlaneSectionWedge
  refine (firstTreeExternalWord_coord_bound (d := d) (t := 4) _ I).trans ?_
  calc
    _ ≤ ∑ f : Fin 4 → Fin (2 * d), ∏ i : Fin 4,
        ‖emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i)) (f i)‖ := by
      refine Finset.sum_le_sum fun f _ => ?_
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]
        exact Finset.prod_nonneg fun _ _ => norm_nonneg _
    _ = ∏ i : Fin 4, ∑ k, ‖emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i)) k‖ := by
      rw [Fintype.prod_sum]
    _ ≤ ∏ _i : Fin 4, S :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        fun i _ => hS _
    _ = S ^ 4 := by simp

/-- The `ℓ¹` norm of the image of a vector under a fixed linear map is at most the `ℓ¹` mass of the
images of the coordinate vectors times the `ℓ¹` norm of the vector. -/
theorem sum_norm_linearMap_le {k d : ℕ} (M : GeneratorSpace k →ₗ[ℂ] GeneratorSpace d)
    (v : GeneratorSpace k) :
    ∑ i, ‖M v i‖ ≤
      (∑ j : Fin (2 * k), ∑ i, ‖M (Pi.single j 1) i‖) * ∑ j, ‖v j‖ := by
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℂ) : GeneratorSpace k) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hMv : M v = ∑ j, v j • M (Pi.single j (1 : ℂ)) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul]
  set CM := ∑ j : Fin (2 * k), ∑ i, ‖M (Pi.single j 1) i‖ with hCM
  have hr : ∀ j, ∑ i, ‖M (Pi.single j (1 : ℂ)) i‖ ≤ CM := fun j =>
    Finset.single_le_sum (f := fun j => ∑ i, ‖M (Pi.single j (1 : ℂ)) i‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  calc
    ∑ i, ‖M v i‖ = ∑ i, ‖∑ j, v j * M (Pi.single j (1 : ℂ)) i‖ := by
      rw [hMv]
      simp [Finset.sum_apply]
    _ ≤ ∑ i, ∑ j, ‖v j‖ * ‖M (Pi.single j (1 : ℂ)) i‖ := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      simp only [norm_mul, le_refl]
    _ = ∑ j, ‖v j‖ * ∑ i, ‖M (Pi.single j (1 : ℂ)) i‖ := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ ≤ ∑ j, ‖v j‖ * CM :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr j) (norm_nonneg _)
    _ = CM * ∑ j, ‖v j‖ := by rw [← Finset.sum_mul, mul_comm]

/-- A combination of vectors of `ℓ¹` norm at most one has `ℓ¹` norm at most the `ℓ¹` norm of the
coefficients. -/
theorem sum_norm_sum_smul_le {ι : Type*} [Fintype ι] {n : ℕ} (c : ι → ℂ)
    (e : ι → Fin n → ℂ) (he : ∀ i, ∑ p, ‖e i p‖ ≤ 1) :
    ∑ p, ‖(∑ i, c i • e i) p‖ ≤ ∑ i, ‖c i‖ := by
  calc
    _ ≤ ∑ p, ∑ i, ‖c i‖ * ‖e i p‖ := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Finset.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, le_refl]
    _ = ∑ i, ‖c i‖ * ∑ p, ‖e i p‖ := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ ≤ ∑ i, ‖c i‖ * 1 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)
    _ = _ := by simp

/-- A coordinate vector of the generator space has `ℓ¹` norm one. -/
theorem sum_norm_pi_single_one {n : ℕ} (p : Fin n) :
    ∑ q, ‖(Pi.single p (1 : ℂ) : Fin n → ℂ) q‖ = 1 := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Pi.single_apply, hq]
  · simp

/-- The multiplier of a jet leg is bounded by a power of one plus the size of the momentum. -/
theorem jetLegMultiplier_norm_le (α : Fin 4) (m : JetMultiIndex) (q : ℝ × ℝ) :
    ‖jetLegMultiplier α m q‖ ≤ (1 + |q.1| + |q.2|) ^ 2 := by
  have hb : 1 ≤ 1 + |q.1| + |q.2| := by
    have := abs_nonneg q.1
    have := abs_nonneg q.2
    linarith
  have hsgn : ‖jetLabelSign α‖ = 1 := by
    unfold jetLabelSign
    split_ifs <;> simp
  have hcoord : ∀ a : Fin 2, ‖(Complex.I * ((jetLabelSign α * jetMomentumCoordinate q a : ℝ) : ℂ))‖ ≤
      1 + |q.1| + |q.2| := by
    intro a
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      ← Real.norm_eq_abs (jetLabelSign α), hsgn, one_mul]
    unfold jetMomentumCoordinate
    split_ifs
    · linarith [abs_nonneg q.2]
    · linarith [abs_nonneg q.1]
  unfold jetLegMultiplier
  rw [norm_prod]
  calc
    ∏ a : Fin 2, ‖(Complex.I * ((jetLabelSign α * jetMomentumCoordinate q a : ℝ) : ℂ)) ^ m.val a‖
        ≤ ∏ a : Fin 2, (1 + |q.1| + |q.2|) ^ m.val a := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcoord a) _
    _ = (1 + |q.1| + |q.2|) ^ (∑ a, m.val a) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + |q.1| + |q.2|) ^ 2 := pow_le_pow_right₀ hb m.property

end TiltedIsing.Impl.RG.Packet3

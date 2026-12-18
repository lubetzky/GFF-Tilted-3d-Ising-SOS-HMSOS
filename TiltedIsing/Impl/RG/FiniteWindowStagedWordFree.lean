-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordCoord
import Mathlib.Tactic

/-! # The free step of a term in coordinates 

`stagedFreeStep_value_coord`: for every monomial `S` the coordinate of `F_j (value t)` is
`c ∫ coord_S (F (wedge of the jets)) dK` (plain words: no Haar area, no conservation).
Proof: `F` is linear, so the coordinate is `∑_u value_u b_u`, `b_u = coord_S (F e_u)`; the
coordinates of `value t` are `c ∫ coord_u (wedge) dK`; the finite sum over `u` is interchanged with
the integral. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- **The coordinates of the free step of a term** (PROVEN). -/
theorem stagedFreeStep_value_coord (w : Window) (j : ℕ) (z : ℂ) (t : StagedTerm w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    stagedFreeStep w j z t.value S = t.coeff *
      ∫ᵛ y, (basis _).coord S (partialWick (stagedShellCov w j z)
          (substitute (stagedWedge w t.β t.rdirs (fun l => y (Sum.inl l)))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel] := by
  classical
  have hfv := t.finite_variation
  let Fa : Alg (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ]
      Alg (irDim (packet7InitialRadius w.D) w.L) :=
    (partialWick (stagedShellCov w j z)).comp substitute.toLinearMap
  have hFa : ∀ X, Fa X = partialWick (stagedShellCov w j z) (substitute X) := fun X => rfl
  let b : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) → ℂ :=
    fun u => (basis _).coord S (Fa (basis _ u))
  let φ : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) → Pos t.f 0 → ℂ :=
    fun u y => (basis _).coord u (stagedWedge w t.β t.rdirs (fun l => y (Sum.inl l)))
  have hφ : ∀ u, Measurable (φ u) ∧ ∃ B : ℝ, ∀ y, ‖φ u y‖ ≤ B :=
    fun u => stagedWedge_coord_measurable_bounded w t.β t.rdirs u
  have hφint : ∀ u, t.kernel.Integrable (φ u) := fun u =>
    Integrable.of_bound (hφ u).1.aestronglyMeasurable (hφ u).2.choose
      (Filter.Eventually.of_forall (hφ u).2.choose_spec)
  have hbint : ∀ u, t.kernel.Integrable (fun y => b u * φ u y) := fun u =>
    Integrable.of_bound ((hφ u).1.const_mul (b u)).aestronglyMeasurable
      (‖b u‖ * (hφ u).2.choose) (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hφ u).2.choose_spec y) (norm_nonneg _))
  -- the integrand as a finite sum of matrix elements
  have hexp : ∀ y : Pos t.f 0, (basis _).coord S (Fa (stagedWedge w t.β t.rdirs
      (fun l => y (Sum.inl l)))) = ∑ u, b u * φ u y := by
    intro y
    have h1 := (basis _).sum_repr (stagedWedge w t.β t.rdirs (fun l => y (Sum.inl l)))
    conv_lhs => rw [← h1]
    simp only [map_sum, map_smul, smul_eq_mul, b, φ, Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hint : (∫ᵛ y, (basis _).coord S (Fa (stagedWedge w t.β t.rdirs
      (fun l => y (Sum.inl l)))) ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel]) =
      ∑ u, b u * ∫ᵛ y, φ u y ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel] := by
    simp_rw [hexp]
    rw [VectorMeasure.integral_finsetSum _ (fun u _ => hbint u)]
    exact Finset.sum_congr rfl fun u _ => referenceUV_pair_const_mul _ _ (hφint u) (b u)
  -- the coordinates of the free step
  have hV : stagedFreeStep w j z t.value S = ∑ u, t.value u * b u := by
    rw [stagedFreeStep_apply]
    change (basis _).coord S (Fa (packet9ShellOfCoordinates t.value)) = _
    rw [packet9ShellOfCoordinates_eq_sum]
    simp only [map_sum, map_smul, smul_eq_mul, b]
  have hterm : ∀ u, t.value u * b u =
      t.coeff * (∫ᵛ y, φ u y ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel]) * b u := fun u => rfl
  rw [hV, Finset.sum_congr rfl fun u _ => hterm u]
  have hrhs : t.coeff * ∫ᵛ y, (basis _).coord S (partialWick
      (stagedShellCov w j z) (substitute (stagedWedge w t.β t.rdirs (fun l => y (Sum.inl l)))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel] =
      t.coeff * ∑ u, b u * ∫ᵛ y, φ u y ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel] := by
    rw [← hint]
    rfl
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

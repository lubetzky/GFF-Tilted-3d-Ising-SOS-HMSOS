-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorFarGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Derivatives of compact families of angular symbols -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set
open scoped ContDiff

noncomputable section

private theorem angularJet_congr {f : (ℝ × ℝ) → ℝ}
    (hf : ∀ x y, freeSectorMomentumPoint x = freeSectorMomentumPoint y → f x = f y)
    (j : ℕ) {x y : (ℝ × ℝ)} (hxy : freeSectorMomentumPoint x = freeSectorMomentumPoint y) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j f y := by
  let a := y - x
  have ha : freeSectorMomentumPoint a = 1 := by
    rw [show a = y + -x from sub_eq_add_neg .., freeSectorMomentumPoint_add,
      freeSectorMomentumPoint_neg, hxy, mul_inv_cancel]
  have he : (fun u => f (a + u)) = f := by
    funext u
    apply hf
    rw [freeSectorMomentumPoint_add, ha, one_mul]
  have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) j a x
  rw [he, show a + x = y from sub_add_cancel ..] at h
  exact h

/-- The angular derivatives through order three are uniformly bounded for a
compact family of jointly smooth symbols on the Fourier torus. -/
theorem freeSector_uniform_angularJet_bound
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set A} (hK : IsCompact K) {F : A × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    (hperiod : ∀ a ∈ K, ∀ x y, freeSectorMomentumPoint x = freeSectorMomentumPoint y →
      F (a, x) = F (a, y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ x : (ℝ × ℝ), ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (fun y => F (a, y)) x‖ ≤ C := by
  let S := K ×ˢ Metric.closedBall (0 : (ℝ × ℝ)) Real.pi
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  have hbounds (j : Fin 4) : ∃ C : ℝ, ∀ p ∈ S, ‖iteratedFDeriv ℝ (j : ℕ) F p‖ ≤ C := by
    apply hS.exists_bound_of_continuousOn
    exact (hF.continuous_iteratedFDeriv (by exact_mod_cast (Nat.le_of_lt_succ j.isLt))).continuousOn
  choose D hD using hbounds
  let C := ∑ j : Fin 4, |D j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, hC, ?_⟩
  intro a ha x j hj
  let y := freeSectorPrincipalAngles (freeSectorMomentumPoint x)
  let g : (ℝ × ℝ) →L[ℝ] A × (ℝ × ℝ) := ContinuousLinearMap.inr ℝ A (ℝ × ℝ)
  have hg : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp [g]
  have hperiod' : iteratedFDeriv ℝ j (fun z => F (a, z)) x =
      iteratedFDeriv ℝ j (fun z => F (a, z)) y :=
    angularJet_congr (hperiod a ha) j (freeSectorMomentumPoint_principalAngles _).symm
  have hy : (a, y) ∈ S := by
    refine ⟨ha, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_prod_le_iff.mpr
      ⟨Complex.abs_arg_le_pi _, Complex.abs_arg_le_pi _⟩
  rw [hperiod']
  let G := fun z : A × (ℝ × ℝ) => F ((a, 0) + z)
  have hG : ContDiff ℝ 3 G := hF.comp (contDiff_const.add contDiff_id)
  have hGg : G ∘ g = fun z => F (a, z) := by
    funext z
    simp [G, g]
  rw [← hGg]
  rw [g.iteratedFDeriv_comp_right hG y (by exact_mod_cast hj)]
  have he : (a, (0 : ℝ × ℝ)) + g y = (a, y) := by simp [g]
  rw [iteratedFDeriv_comp_add_left, he]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j F (a, y)‖ * ∏ _ : Fin j, ‖g‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j F (a, y)‖ := by
      simpa using mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ j F (a, y)))
        (show (∏ _ : Fin j, ‖g‖) ≤ 1 by simpa using pow_le_one₀ (norm_nonneg g) hg)
    _ ≤ D ⟨j, Nat.lt_succ_of_le hj⟩ := hD ⟨j, Nat.lt_succ_of_le hj⟩ _ hy
    _ ≤ |D ⟨j, Nat.lt_succ_of_le hj⟩| := le_abs_self _
    _ ≤ C := Finset.single_le_sum (fun k _ => abs_nonneg (D k)) (Finset.mem_univ _)

/-- For a nonnegative symbol the first jet vanishes at a zero. The uniform
second-jet bound therefore gives a first-jet bound proportional to the
distance to that zero, in any angular lift. -/
theorem freeSector_angular_firstJet_le_of_zero {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 3 f)
    (hnonneg : ∀ y, 0 ≤ f y) {p : (ℝ × ℝ)} (hp : f p = 0) {C : ℝ}
    (h₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C) (x : (ℝ × ℝ)) :
    ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * ‖x - p‖ := by
  let g := iteratedFDeriv ℝ 1 f
  have hg : Differentiable ℝ g := hf.differentiable_iteratedFDeriv (m := 1) (by norm_num)
  have hp' : IsMinOn f univ p := fun y _ => hp ▸ hnonneg y
  have hp₀ : fderiv ℝ f p = 0 := hp'.isLocalMin Filter.univ_mem |>.fderiv_eq_zero
  have hgp : g p = 0 := by
    apply norm_eq_zero.mp
    simp [g, hp₀]
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (fun y _ => hg y) (fun y _ => (norm_fderiv_iteratedFDeriv (n := 1)).trans_le (h₂ y))
    (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ))) (mem_univ p) (mem_univ x)
  simpa only [hgp, sub_zero] using hm

/-- Iterated derivatives along an angular line are evaluations of the
multilinear angular derivative on repeated copies of the displacement. -/
theorem freeSector_iteratedDeriv_line {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 3 f)
    {j : ℕ} (hj : j ≤ 3) (x v : (ℝ × ℝ)) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ j f (x + t • v) (fun _ => v) := by
  let g : ℝ →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let F := fun y => f (x + y)
  have hF : ContDiff ℝ 3 F := hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv j (F ∘ g) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, g.iteratedFDeriv_comp_right hF t (by exact_mod_cast hj),
    iteratedFDeriv_comp_add_left, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [g]

end

end TiltedIsing.Impl.RG

end

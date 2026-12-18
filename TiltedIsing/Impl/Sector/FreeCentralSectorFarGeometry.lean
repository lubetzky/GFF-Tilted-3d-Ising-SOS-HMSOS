-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorAnnuli

import TiltedIsing.Impl.Transfer.FreeWeightZeroIdentity

/-! # Geometric bounds for far-cell quadrature -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open Set
open scoped Classical

noncomputable section

theorem freeSectorMomentumPoint_add (k v : ℝ × ℝ) :
    freeSectorMomentumPoint (k + v) = freeSectorMomentumPoint k * freeSectorMomentumPoint v :=
  Prod.ext (Circle.exp_add _ _) (Circle.exp_add _ _)

theorem freeSectorMomentumPoint_neg (v : ℝ × ℝ) :
    freeSectorMomentumPoint (-v) = (freeSectorMomentumPoint v)⁻¹ :=
  Prod.ext (Circle.exp_neg _) (Circle.exp_neg _)

private theorem freeSectorAngularDistance_mul_le (p : ℝ × ℝ) (z : Circle × Circle) (v : ℝ × ℝ) :
    freeSectorAngularDistance p (z * freeSectorMomentumPoint v) ≤
      freeSectorAngularDistance p z + ‖v‖ := by
  obtain ⟨k, hk, hdist⟩ := freeSectorAngularDistance_exists_lift p z
  have h₁ : freeSectorMomentumPoint (k + v) = z * freeSectorMomentumPoint v := by
    rw [freeSectorMomentumPoint_add, hk]
  exact (freeSectorAngularDistance_le_lift h₁).trans (by
    rw [add_sub_right_comm, ← hdist]
    exact norm_add_le _ _)

/-- The distance to the closer node changes by at most the angular shift. -/
theorem freeSectorNodeDistance_mul_le (ρ : OpenDensitySimplex) (z : Circle × Circle)
    (v : ℝ × ℝ) :
    freeSectorNodeDistance ρ (z * freeSectorMomentumPoint v) ≤
      freeSectorNodeDistance ρ z + ‖v‖ := by
  rw [freeSectorNodeDistance, freeSectorNodeDistance, ← min_add_add_right]
  exact min_le_min (freeSectorAngularDistance_mul_le _ _ _) (freeSectorAngularDistance_mul_le _ _ _)

theorem freeSectorNodeDistance_le_mul (ρ : OpenDensitySimplex) (z : Circle × Circle)
    (v : ℝ × ℝ) :
    freeSectorNodeDistance ρ z ≤ freeSectorNodeDistance ρ (z * freeSectorMomentumPoint v) + ‖v‖ := by
  simpa only [freeSectorMomentumPoint_neg, mul_inv_cancel_right, norm_neg] using
    freeSectorNodeDistance_mul_le ρ (z * freeSectorMomentumPoint v) (-v)

/-- Inverse-scale distance used for all reciprocal shifts in the quadrature. -/
def freeSectorFarRadius (T : RGTorusShape) (H : ℝ) : ℝ :=
  2 * max 1 H * Real.pi / (T.scale : ℝ)

theorem freeSectorFarRadius_pos (T : RGTorusShape) (H : ℝ) :
    0 < freeSectorFarRadius T H := by
  unfold freeSectorFarRadius
  positivity

theorem freeSectorNearGrid_iff_radius {T : RGTorusShape} {ρ : OpenDensitySimplex}
    {θ z : Circle × Circle} {H : ℝ} : z ∈ freeSectorNearGrid T ρ θ H ↔
    z ∈ freeSectorCharacterGrid T θ ∧ freeSectorNodeDistance ρ z ≤ 2 * freeSectorFarRadius T H := by
  rw [freeSectorNearGrid_iff, freeSectorFarRadius, mul_div_assoc]
  ring_nf

/-- A displacement no longer than a cell radius stays at least half the
center's distance from the two nodes on every far cell. -/
theorem freeSectorNodeDistance_lower_far {T : RGTorusShape} {ρ : OpenDensitySimplex}
    {θ z : Circle × Circle} {H : ℝ}
    (hz : z ∈ freeSectorCharacterGrid T θ \ freeSectorNearGrid T ρ θ H)
    (v : ℝ × ℝ) (hv : ‖v‖ ≤ freeSectorFarRadius T H) :
    freeSectorNodeDistance ρ z / 2 ≤
      freeSectorNodeDistance ρ (z * freeSectorMomentumPoint v) := by
  obtain ⟨hzG, hzU⟩ := Finset.mem_sdiff.mp hz
  have hfar : 2 * freeSectorFarRadius T H < freeSectorNodeDistance ρ z :=
    lt_of_not_ge fun h => hzU (freeSectorNearGrid_iff_radius.mpr ⟨hzG, h⟩)
  linarith [freeSectorNodeDistance_le_mul ρ z v]

/-- The bound on the free symbol by its distance from the nodes, measured
with principal angular lifts and uniform on compact liquid sets. -/
theorem freeSectorGridSymbol_uniform_lower (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ ∈ K, ∀ z : Circle × Circle,
      c * freeSectorNodeDistance ρ z ≤ ‖freeSectorGridSymbol ρ z‖ := by
  obtain ⟨c, hc, hlower⟩ := Transfer.freeDispersion_uniform_global_lower K hK
  refine ⟨c, hc, fun ρ hρ z => ?_⟩
  let k := freeSectorPrincipalAngles z
  have hk : freeSectorMomentumPoint k = z := freeSectorMomentumPoint_principalAngles z
  have hkm : k ∈ momentumSquare := by
    obtain ⟨h₁, h₂⟩ := freeSectorPrincipalAngles_mem z
    exact ⟨⟨h₁.1.le, h₁.2⟩, ⟨h₂.1.le, h₂.2⟩⟩
  have hnorm (v : ℝ × ℝ) : ‖v‖ ≤ momentumNorm v := by
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩ <;>
      rw [momentumNorm, Real.norm_eq_abs] <;>
      apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr <;>
      nlinarith only [sq_abs v.1, sq_abs v.2, sq_nonneg v.1, sq_nonneg v.2]
  have hdist : freeSectorNodeDistance ρ z ≤ Transfer.freeZeroDistance ρ k :=
    min_le_min ((freeSectorAngularDistance_le_lift hk).trans (hnorm _))
      ((freeSectorAngularDistance_le_lift hk).trans (hnorm _))
  calc
    _ ≤ ‖freeDispersion (freeWeights ρ) k‖ :=
      (mul_le_mul_of_nonneg_left hdist hc.le).trans (hlower ρ hρ k hkm)
    _ = _ := by rw [← freeSectorGridSymbol_momentumPoint, hk]

/-- Full reciprocal offsets along one period coordinate. -/
def freeSectorPeriodStep (first : Bool) : ℝ × ℝ :=
  if first then (2 * Real.pi, 0) else (0, 2 * Real.pi)

theorem freeSectorReciprocalShift_neg (T : RGTorusShape) (u : ℝ × ℝ) :
    freeSectorReciprocalShift T (-u) = -freeSectorReciprocalShift T u := by
  apply Prod.ext <;> simp [freeSectorReciprocalShift, freeSectorLogWeightTilt] <;> ring

theorem freeSectorReciprocalShift_periodStep_le (T : RGTorusShape) (H : ℝ)
    (hshape : rgTorusShapeNorm T ≤ H) (first : Bool) :
    ‖freeSectorReciprocalShift T (freeSectorPeriodStep first)‖ ≤ freeSectorFarRadius T H := by
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := torusCut_inverse_bounds T H hshape
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have bound (x : ℝ) (hx : |x| ≤ H / (T.scale : ℝ)) :
      |x * (2 * Real.pi)| ≤ freeSectorFarRadius T H := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine (mul_le_mul_of_nonneg_right (hx.trans (div_le_div_of_nonneg_right
      (le_max_right 1 H) hn.le)) (by positivity)).trans_eq ?_
    unfold freeSectorFarRadius
    ring
  apply norm_prod_le_iff.mpr
  cases first
  · constructor
    · simpa [freeSectorPeriodStep, freeSectorReciprocalShift, freeSectorLogWeightTilt] using bound _ h₂₁
    · simpa [freeSectorPeriodStep, freeSectorReciprocalShift, freeSectorLogWeightTilt] using bound _ h₂₂
  · constructor
    · simpa [freeSectorPeriodStep, freeSectorReciprocalShift, freeSectorLogWeightTilt] using bound _ h₁₁
    · simpa [freeSectorPeriodStep, freeSectorReciprocalShift, freeSectorLogWeightTilt] using bound _ h₁₂

/-- A full reciprocal period shift permutes each character grid. -/
theorem freeSectorPeriodStep_translate_mem (T : RGTorusShape) (θ z : Circle × Circle) (first : Bool) :
    z * freeSectorMomentumPoint (freeSectorReciprocalShift T (freeSectorPeriodStep first)) ∈
      freeSectorCharacterGrid T θ ↔ z ∈ freeSectorCharacterGrid T θ := by
  simp only [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply, map_mul,
    freeSectorPeriodHom_shift]
  have hunit : freeSectorMomentumPoint (freeSectorPeriodStep first) = 1 := by
    cases first <;> simp [freeSectorMomentumPoint, freeSectorPeriodStep, Circle.exp_two_pi]
  rw [hunit, mul_one]

end

end TiltedIsing.Impl.RG

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! # Fixed-scale convergence of the dressed shell line

The antiperiodic momenta are midpoints of equal-area cells in the
Brillouin square. At fixed incoming ratio, the finite line in (6.43)
converges to the plane Fourier integral. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open MeasureTheory Filter Set
open scoped Topology BigOperators

private noncomputable def mesh (n : ℕ) : ℝ := 2 * Real.pi / side n

private theorem side_pos (n : ℕ) : 0 < (side n : ℝ) := by
  exact_mod_cast NeZero.pos (side n)

private theorem mesh_pos (n : ℕ) : 0 < mesh n :=
  div_pos (by positivity) (side_pos n)

private noncomputable def edge (n i : ℕ) : ℝ := mesh n * i - Real.pi

private theorem edge_zero (n : ℕ) : edge n 0 = -Real.pi := by simp [edge]

private theorem edge_side (n : ℕ) : edge n (side n) = Real.pi := by
  rw [edge, mesh, div_mul_cancel₀ _ (side_pos n).ne']
  ring

private theorem edge_monotone (n : ℕ) : Monotone (edge n) := by
  intro k l h
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (mesh_pos n).le) _

private noncomputable def axisCell (n : ℕ) (a : ZMod (side n)) : Set ℝ :=
  Ioc (edge n a.val) (edge n (a.val + 1))

private noncomputable def cell (n : ℕ) (a : Site n) : Set (ℝ × ℝ) :=
  (axisCell n a.1).prod (axisCell n a.2)

private def brillouin : Set (ℝ × ℝ) := (Ioc (-Real.pi) Real.pi).prod (Ioc (-Real.pi) Real.pi)

private theorem axisCell_subset (n : ℕ) (a : ZMod (side n)) :
    axisCell n a ⊆ Ioc (-Real.pi) Real.pi := by
  intro x hx
  rw [← edge_zero n, ← edge_side n]
  exact ⟨((edge_monotone n) (Nat.zero_le _)).trans_lt hx.1,
    hx.2.trans ((edge_monotone n) (ZMod.val_lt a))⟩

private theorem exists_axisCell (n : ℕ) {x : ℝ} (hx : x ∈ Ioc (-Real.pi) Real.pi) :
    ∃ a : ZMod (side n), x ∈ axisCell n a := by
  rw [← edge_zero n, ← edge_side n] at hx
  have h := Ioc_subset_biUnion_Ioc (side n) (edge n) hx
  simp only [mem_iUnion, Finset.mem_range] at h
  obtain ⟨i, hi, hx⟩ := h
  exact ⟨(i : ZMod (side n)), by simpa only [axisCell, ZMod.val_natCast_of_lt hi] using hx⟩

private theorem brillouin_eq_iUnion (n : ℕ) : brillouin = ⋃ a ∈ (Finset.univ : Finset (Site n)),
    cell n a := by
  ext p
  simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and]
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := exists_axisCell n hp.1
    obtain ⟨b, hb⟩ := exists_axisCell n hp.2
    exact ⟨(a, b), ha, hb⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨axisCell_subset n a.1 ha, axisCell_subset n a.2 hb⟩

private theorem axisCell_disjoint (n : ℕ) {a b : ZMod (side n)} (h : a ≠ b) :
    Disjoint (axisCell n a) (axisCell n b) := by
  apply Set.disjoint_left.mpr
  intro x ha hb
  rcases lt_or_gt_of_ne (fun h' => h (ZMod.val_injective _ h')) with hab | hba
  · exact (not_lt_of_ge (ha.2.trans (edge_monotone n hab))) hb.1
  · exact (not_lt_of_ge (hb.2.trans (edge_monotone n hba))) ha.1

private theorem cell_disjoint (n : ℕ) : Pairwise (fun a b => Disjoint (cell n a) (cell n b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro p ha hb
  by_cases h : a.1 = b.1
  · exact Set.disjoint_left.mp (axisCell_disjoint n (fun h' => hab (Prod.ext h h'))) ha.2 hb.2
  · exact Set.disjoint_left.mp (axisCell_disjoint n h) ha.1 hb.1

private theorem cell_measurable (n : ℕ) (a : Site n) : MeasurableSet (cell n a) :=
  measurableSet_Ioc.prod measurableSet_Ioc

private theorem edge_succ (n k : ℕ) : edge n (k + 1) = edge n k + mesh n := by
  unfold edge
  push_cast
  ring

private theorem cell_volume (n : ℕ) (a : Site n) :
    volume (cell n a) = ENNReal.ofReal (mesh n ^ 2) := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (axisCell n a.1 ×ˢ axisCell n a.2) = _
  rw [Measure.prod_prod]
  simp only [axisCell, Real.volume_Ioc, edge_succ, add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul (mesh_pos n).le, pow_two]

private theorem cell_dist_le_mesh (n : ℕ) (a : Site n) {p : ℝ × ℝ} (hp : p ∈ cell n a) :
    dist p (finiteModeMomentum a) ≤ mesh n := by
  have haxis (x : ℝ) (k : ZMod (side n)) (hx : x ∈ axisCell n k) :
      dist x (mesh n * (k.val + 1 / 2 : ℝ) - Real.pi) ≤ mesh n := by
    have hlo : edge n k.val < x := hx.1
    have hhi : x ≤ edge n k.val + mesh n := by
      simpa only [edge_succ] using hx.2
    rw [Real.dist_eq]
    apply abs_le.mpr
    have hm := (mesh_pos n).le
    unfold edge at hlo hhi
    constructor <;> linarith
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨haxis _ _ hp.1, haxis _ _ hp.2⟩

private theorem finiteMode_in_cell (n : ℕ) (a : Site n) :
    finiteModeMomentum a ∈ cell n a := by
  have haxis (k : ZMod (side n)) :
      mesh n * (k.val + 1 / 2 : ℝ) - Real.pi ∈ axisCell n k := by
    rw [axisCell, mem_Ioc, edge_succ]
    have hp := mesh_pos n
    unfold edge
    constructor <;> linarith
  exact ⟨haxis a.1, haxis a.2⟩

private theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (side n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    simp only [side, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
    linarith
  have he : mesh = fun n => 2 * Real.pi * (side n : ℝ)⁻¹ :=
    funext fun _ => div_eq_mul_inv _ _
  rw [he]
  simpa only [Function.comp_def, mul_zero] using
    (tendsto_inv_atTop_zero.comp h).const_mul (2 * Real.pi)

private theorem integral_eq_of_vanishes_off_cell {f : ℝ × ℝ → ℂ}
    (hzero : ∀ p ∉ brillouin, f p = 0) : (∫ p, f p) = ∫ p in brillouin, f p := by
  have hs : MeasurableSet brillouin := measurableSet_Ioc.prod measurableSet_Ioc
  rw [← integral_indicator hs]
  congr with p
  by_cases hp : p ∈ brillouin
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp, hzero p hp]

private theorem gridSum_tendsto {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hzero : ∀ p ∉ brillouin, f p = 0) :
    Tendsto (fun n => (mesh n ^ 2 : ℝ) • (∑ a : Site n, f (finiteModeMomentum a)))
      atTop (𝓝 (∫ p, f p)) := by
  classical
  have hUC := Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf)
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hC : 0 < (2 * Real.pi) ^ 2 := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (2 * (2 * Real.pi) ^ 2)
  obtain ⟨δ, hδ, hmod⟩ := hUC η (by positivity)
  filter_upwards [(tendsto_order.1 mesh_tendsto).2 _ hδ] with n hn
  have hsum : (∫ p, f p) = ∑ a : Site n, ∫ p in cell n a, f p := by
    rw [integral_eq_of_vanishes_off_cell hzero, brillouin_eq_iUnion n]
    exact integral_biUnion_finset _ (fun a _ => cell_measurable n a)
      (fun a _ b _ h => cell_disjoint n h) (fun _ _ => hi.integrableOn)
  have hvol (a : Site n) : volume.real (cell n a) = mesh n ^ 2 := by
    simp [Measure.real, cell_volume, ENNReal.toReal_ofReal, sq_nonneg]
  have hterm (a : Site n) : ‖mesh n ^ 2 • f (finiteModeMomentum a) -
      ∫ p in cell n a, f p‖ ≤ η * mesh n ^ 2 := by
    rw [← hvol a]
    have hc : IntegrableOn (fun _ : ℝ × ℝ => f (finiteModeMomentum a)) (cell n a) :=
      integrableOn_const (by rw [cell_volume]; exact ENNReal.ofReal_ne_top)
    rw [← setIntegral_const, ← integral_sub hc hi.integrableOn]
    apply norm_setIntegral_le_of_norm_le_const (by rw [cell_volume]; exact ENNReal.ofReal_lt_top)
    intro p hp
    rw [← dist_eq_norm]
    have hd : dist (finiteModeMomentum a) p < δ := by
      rw [dist_comm]
      exact (cell_dist_le_mesh n a hp).trans_lt hn
    exact (hmod hd).le
  rw [dist_eq_norm, Finset.smul_sum, hsum, ← Finset.sum_sub_distrib]
  have hcard : (Fintype.card (Site n) : ℝ) = (side n : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, pow_two]
  have he : (side n : ℝ) ^ 2 * (η * mesh n ^ 2) = ε / 2 := by
    dsimp [η, mesh]
    field_simp [(side_pos n).ne', Real.pi_ne_zero]
  calc
    _ ≤ ∑ a : Site n, ‖mesh n ^ 2 • f (finiteModeMomentum a) -
          ∫ p in cell n a, f p‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Site n, η * mesh n ^ 2 := Finset.sum_le_sum fun a _ => hterm a
    _ < ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, he]
      linarith

/-- At fixed scale, fixed incoming ratio and fixed positions, the
even-period antiperiodic covariance converges to (6.43)'s plane line. -/
theorem finiteCovariance_tendsto_plane (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (a b : Leg) :
    Tendsto (fun n => finiteCovariance n j z a b) atTop (𝓝 (planeCovariance j z a b)) := by
  by_cases hab : a.2 = b.2
  · let f := fun p : ℝ × ℝ => positionCharacter (-p) (a.1 - b.1) * covarianceLift j z a.2 p
    have hc : HasCompactSupport f := (covarianceLift_hasCompactSupport j z a.2).mul_left
    have hφ : Continuous (fun p : ℝ × ℝ => positionCharacter (-p) (a.1 - b.1)) := by
      unfold positionCharacter
      fun_prop
    have hzero : ∀ p ∉ brillouin, f p = 0 := by
      intro p hp
      have ho : 2 * Real.pi / 3 ≤ |p.1| ∨ 2 * Real.pi / 3 ≤ |p.2| := by
        by_contra! h
        have hπ : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
        exact hp ⟨⟨(abs_lt.mp (h.1.trans hπ)).1, (abs_lt.mp (h.1.trans hπ)).2.le⟩,
          ⟨(abs_lt.mp (h.2.trans hπ)).1, (abs_lt.mp (h.2.trans hπ)).2.le⟩⟩
      exact mul_eq_zero_of_right _ (covarianceLift_zero_of_axis j z a.2 ho)
    have h := gridSum_tendsto (hφ.mul (covarianceLift_contDiff j hz a.2).continuous) hc hzero
    have h' := h.const_mul (((2 * (Real.pi : ℂ)) ^ 2)⁻¹)
    rw [planeCovariance, ite_eq_left hab]
    convert h' using 1
    funext n
    rw [finiteCovariance, ite_eq_left hab]
    have he (k : Site n) :
        covarianceMultiplier j z a.2 (finiteModeMomentum k) =
          covarianceLift j z a.2 (finiteModeMomentum k) := by
      have hm := finiteMode_in_cell n k
      have hp₁ := axisCell_subset n k.1 hm.1
      have hp₂ := axisCell_subset n k.2 hm.2
      exact covarianceMultiplier_eq_lift _ _ _ (abs_le.mpr ⟨hp₁.1.le, hp₁.2⟩)
        (abs_le.mpr ⟨hp₂.1.le, hp₂.2⟩)
    simp only [he, Complex.real_smul, Complex.ofReal_pow]
    rw [← mul_assoc]
    congr 1
    simp only [mesh, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    field_simp [(by exact_mod_cast (NeZero.ne (side n)) : (side n : ℂ) ≠ 0),
      (by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0)]
  · simp [finiteCovariance, planeCovariance, hab]

end TiltedIsing.Impl.Reference.GMT17Native

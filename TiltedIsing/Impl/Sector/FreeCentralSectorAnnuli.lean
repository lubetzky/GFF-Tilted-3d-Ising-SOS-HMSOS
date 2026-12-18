-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorGridCounting

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Cubic remainder summation on the shifted Fourier grid -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped Classical

noncomputable section

/-- The minimum max-norm separation of real lifts from the specified momentum. -/
def freeSectorAngularDistance (p : ℝ × ℝ) (z : Circle × Circle) : ℝ :=
  ‖freeSectorPrincipalAngles (z / freeSectorMomentumPoint p)‖

private theorem circle_abs_arg_exp_le (x : ℝ) : |((Circle.exp x : Circle) : ℂ).arg| ≤ |x| := by
  by_cases hx : |x| < Real.pi
  · obtain ⟨hl, hu⟩ := abs_lt.mp hx
    rw [Circle.arg_exp hl hu.le]
  · exact (Complex.abs_arg_le_pi _).trans (le_of_not_gt hx)

theorem freeSectorAngularDistance_le_lift {p k : ℝ × ℝ} {z : Circle × Circle}
    (hk : freeSectorMomentumPoint k = z) :
    freeSectorAngularDistance p z ≤ ‖k - p‖ := by
  rw [← hk, freeSectorAngularDistance]
  have hpoint : freeSectorMomentumPoint k / freeSectorMomentumPoint p =
      freeSectorMomentumPoint (k - p) :=
    (Prod.ext (Circle.exp_sub _ _) (Circle.exp_sub _ _)).symm
  rw [hpoint]
  exact norm_prod_le_iff.mpr
    ⟨(circle_abs_arg_exp_le _).trans (norm_fst_le (k - p)),
      (circle_abs_arg_exp_le _).trans (norm_snd_le (k - p))⟩

theorem freeSectorAngularDistance_exists_lift (p : ℝ × ℝ) (z : Circle × Circle) :
    ∃ k : ℝ × ℝ, freeSectorMomentumPoint k = z ∧
      ‖k - p‖ = freeSectorAngularDistance p z := by
  let u := freeSectorPrincipalAngles (z / freeSectorMomentumPoint p)
  refine ⟨u + p, ?_, by rw [add_sub_cancel_right]; rfl⟩
  have hpoint : freeSectorMomentumPoint (u + p) =
      freeSectorMomentumPoint u * freeSectorMomentumPoint p :=
    Prod.ext (Circle.exp_add _ _) (Circle.exp_add _ _)
  rw [hpoint, freeSectorMomentumPoint_principalAngles, div_mul_cancel]

/-- Separation from the closer of the two free zeros in angular coordinates. -/
def freeSectorNodeDistance (ρ : OpenDensitySimplex) (z : Circle × Circle) : ℝ :=
  min (freeSectorAngularDistance (freeFermiMomentum ρ) z)
    (freeSectorAngularDistance (-freeFermiMomentum ρ) z)

theorem freeSectorNearGrid_iff {T : RGTorusShape} {ρ : OpenDensitySimplex}
    {θ z : Circle × Circle} {H : ℝ} : z ∈ freeSectorNearGrid T ρ θ H ↔
      z ∈ freeSectorCharacterGrid T θ ∧
        freeSectorNodeDistance ρ z ≤ 4 * max 1 H * Real.pi / (T.scale : ℝ) := by
  rw [freeSectorNearGrid, Finset.mem_filter, freeSectorNodeDistance, min_le_iff]
  constructor
  · rintro ⟨hz, b, k, hk, hr⟩
    refine ⟨hz, ?_⟩
    cases b
    · exact Or.inr ((freeSectorAngularDistance_le_lift hk).trans hr)
    · exact Or.inl ((freeSectorAngularDistance_le_lift hk).trans hr)
  · rintro ⟨hz, hr | hr⟩
    · obtain ⟨k, hk, hd⟩ := freeSectorAngularDistance_exists_lift (freeFermiMomentum ρ) z
      exact ⟨hz, true, k, hk, hd.le.trans hr⟩
    · obtain ⟨k, hk, hd⟩ := freeSectorAngularDistance_exists_lift (-freeFermiMomentum ρ) z
      exact ⟨hz, false, k, hk, hd.le.trans hr⟩

/-- At inverse-scale radius r about one node, the count grows at most
quadratically in r ≥ 1, uniformly in the character and shape. -/
theorem freeSector_angularBall_card_le (H : ℝ) (T : RGTorusShape)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : Circle × Circle) (p : ℝ × ℝ)
    {r : ℝ} (hr : 1 ≤ r) :
    (((freeSectorCharacterGrid T θ).filter fun z =>
      (T.scale : ℝ) * freeSectorAngularDistance p z ≤ r).card : ℝ) ≤
      (2 * max 1 H / Real.pi + 4) ^ 2 * r ^ 2 := by
  let F := (freeSectorCharacterGrid T θ).filter fun z =>
    (T.scale : ℝ) * freeSectorAngularDistance p z ≤ r
  let a := (2 * max 1 H * r + Real.pi) / (2 * Real.pi)
  let L := ⌈a⌉₊
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hc := freeSector_grid_card_le_integerBox H r T hshape θ p F (Finset.filter_subset _ _)
    (fun z hz => by
      obtain ⟨k, hk, hdist⟩ := freeSectorAngularDistance_exists_lift p z
      refine ⟨k, hk, ?_⟩
      rw [hdist, le_div_iff₀ hn, mul_comm]
      exact (Finset.mem_filter.mp hz).2) L (Nat.le_ceil _)
  have hL : (L : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have hlin : 2 * (L : ℝ) + 1 ≤ (2 * max 1 H / Real.pi + 4) * r := by
    dsimp [a] at hL
    have he : 2 * ((2 * max 1 H * r + Real.pi) / (2 * Real.pi)) =
        2 * max 1 H / Real.pi * r + 1 := by field_simp
    nlinarith only [hL, he, hr]
  have hcast : (F.card : ℝ) ≤ (2 * (L : ℝ) + 1) ^ 2 := by exact_mod_cast hc
  exact hcast.trans ((pow_le_pow_left₀ (by positivity) hlin 2).trans_eq (mul_pow _ _ _))

private theorem freeSector_nodeBall_card_le (H : ℝ) (T : RGTorusShape)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : Circle × Circle) (ρ : OpenDensitySimplex)
    {r : ℝ} (hr : 1 ≤ r) :
    (((freeSectorCharacterGrid T θ).filter fun z =>
      (T.scale : ℝ) * freeSectorNodeDistance ρ z ≤ r).card : ℝ) ≤
      (2 * (2 * max 1 H / Real.pi + 4) ^ 2) * r ^ 2 := by
  let G := freeSectorCharacterGrid T θ
  let S (p : ℝ × ℝ) := G.filter fun z =>
    (T.scale : ℝ) * freeSectorAngularDistance p z ≤ r
  let p := freeFermiMomentum ρ
  have hm : ∀ z : Circle × Circle, (T.scale : ℝ) * freeSectorNodeDistance ρ z =
      min ((T.scale : ℝ) * freeSectorAngularDistance p z)
        ((T.scale : ℝ) * freeSectorAngularDistance (-p) z) := by
    intro z
    exact mul_min_of_nonneg _ _ (show 0 ≤ (T.scale : ℝ) by positivity)
  have hsub : (G.filter fun z => (T.scale : ℝ) * freeSectorNodeDistance ρ z ≤ r) ⊆
      S p ∪ S (-p) := by
    intro z hz
    obtain ⟨hzG, hzr⟩ := Finset.mem_filter.mp hz
    rw [hm, min_le_iff] at hzr
    rcases hzr with hzr | hzr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzG, hzr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzG, hzr⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le (S p) (S (-p)))
  have hcast : (((G.filter fun z => (T.scale : ℝ) * freeSectorNodeDistance ρ z ≤ r).card : ℕ) : ℝ) ≤
      ((S p).card : ℝ) + ((S (-p)).card : ℝ) := by exact_mod_cast hcard
  refine hcast.trans ((add_le_add (freeSector_angularBall_card_le H T hshape θ p hr)
    (freeSector_angularBall_card_le H T hshape θ (-p) hr)).trans_eq ?_)
  ring

private theorem exists_dyadicBand {x : ℝ} (hx : 1 ≤ x) :
    ∃ j : ℕ, (2 : ℝ) ^ j ≤ x ∧ x < 2 ^ (j + 1) := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  have he : ∃ j : ℕ, x < (2 : ℝ) ^ (j + 1) := ⟨i, hi.trans_le (by
    rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i])⟩
  classical
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  cases h : Nat.find he with
  | zero => simpa using hx
  | succ j =>
    exact le_of_not_gt (Nat.find_min he (h ▸ Nat.lt_succ_self j))

/-- A quadratic count in balls gives a bounded sum of inverse cubes on
any subset whose scaled distances are at least one. Each dyadic band
contributes at most 4 * C / 2 ^ j. -/
private theorem sum_inv_cube_le_of_quadratic_count {α : Type*} (S : Finset α)
    (d : α → ℝ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ z ∈ S, 1 ≤ d z)
    (hcard : ∀ r : ℝ, 1 ≤ r → (((S.filter fun z => d z ≤ r).card : ℕ) : ℝ) ≤ C * r ^ 2) :
    ∑ z ∈ S, (d z)⁻¹ ^ 3 ≤ 8 * C := by
  let chooseBand (z : α) : ℕ := if hz : z ∈ S then (exists_dyadicBand (hd z hz)).choose else 0
  have hband (z : α) (hz : z ∈ S) :
      (2 : ℝ) ^ chooseBand z ≤ d z ∧ d z < 2 ^ (chooseBand z + 1) := by
    simpa only [chooseBand, dite_eq_left hz] using (exists_dyadicBand (hd z hz)).choose_spec
  obtain ⟨M, hM⟩ := exists_nat_gt (∑ z ∈ S, (chooseBand z : ℝ))
  have hmaps : ∀ z ∈ S, chooseBand z ∈ Finset.range M := by
    intro z hz
    apply Finset.mem_range.mpr
    exact_mod_cast (Finset.single_le_sum (fun k _ => Nat.cast_nonneg (chooseBand k)) hz).trans_lt hM
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hlocal (j : ℕ) :
      (∑ z ∈ S.filter (fun z => chooseBand z = j), (d z)⁻¹ ^ 3) ≤
        (4 * C) * (1 / 2 : ℝ) ^ j := by
    let B := S.filter fun z => chooseBand z = j
    let q : ℝ := 2 ^ j
    have hq : 0 < q := by dsimp [q]; positivity
    have hq₁ : 1 ≤ q := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hr : 1 ≤ 2 * q := by linarith
    have hB (z : α) (hz : z ∈ B) : q ≤ d z ∧ d z < 2 * q := by
      obtain ⟨hzS, hzj⟩ := Finset.mem_filter.mp hz
      simpa only [hzj, pow_succ, mul_comm q, q] using hband z hzS
    have hcardB : (B.card : ℝ) ≤ C * (2 * q) ^ 2 := by
      refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hcard _ hr)
      exact fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (hB z hz).2.le⟩
    calc
      _ ≤ ∑ _z ∈ B, q⁻¹ ^ 3 := Finset.sum_le_sum fun z hz =>
        pow_le_pow_left₀ (inv_nonneg.mpr ((hB z hz).1.trans_lt' hq).le)
          (inv_anti₀ hq (hB z hz).1) _
      _ = (B.card : ℝ) * q⁻¹ ^ 3 := by simp [nsmul_eq_mul]
      _ ≤ (C * (2 * q) ^ 2) * q⁻¹ ^ 3 := by gcongr
      _ = (4 * C) * (1 / 2 : ℝ) ^ j := by
        rw [show (1 / 2 : ℝ) ^ j = q⁻¹ by simp [q, one_div, inv_pow]]
        field_simp [hq.ne']
        ring
  have hgeom : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j ≤ 2 := by
    have hgeom := geom_sum_mul_neg (1 / 2 : ℝ) M
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    norm_num at hgeom
    linarith
  calc
    _ ≤ ∑ j ∈ Finset.range M, (4 * C) * (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ => hlocal j
    _ = (4 * C) * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j := (Finset.mul_sum ..).symm
    _ ≤ 8 * C := (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. After fixing the shape bound,
the inverse cubes of the scaled node distances have a common summable
majorant on all far centers, over every size, density and character. -/
theorem freeSector_far_inv_cube_sum_le (H : ℝ) (T : RGTorusShape)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : Circle × Circle) (ρ : OpenDensitySimplex) :
    ∑ z ∈ freeSectorCharacterGrid T θ \ freeSectorNearGrid T ρ θ H,
        ((T.scale : ℝ) * freeSectorNodeDistance ρ z)⁻¹ ^ 3 ≤
      8 * (2 * (2 * max 1 H / Real.pi + 4) ^ 2) := by
  apply sum_inv_cube_le_of_quadratic_count _ _ (by positivity)
  · intro z hz
    obtain ⟨hzG, hzU⟩ := Finset.mem_sdiff.mp hz
    have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    have hf : 4 * max 1 H * Real.pi < (T.scale : ℝ) * freeSectorNodeDistance ρ z := by
      apply lt_of_not_ge
      intro h
      exact hzU (freeSectorNearGrid_iff.mpr ⟨hzG, (le_div_iff₀ hn).mpr (by rwa [mul_comm])⟩)
    have h₁ : 1 ≤ max 1 H := le_max_left _ _
    have hπ := Real.pi_gt_three
    nlinarith
  · intro r hr
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans
      (freeSector_nodeBall_card_le H T hshape θ ρ hr)
    intro z hz
    obtain ⟨hzS, hzr⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hzS).1, hzr⟩

end

end TiltedIsing.Impl.RG

end

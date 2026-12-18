-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorAnnuli

/-! # Tail of the inverse-cubic cell error -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped Classical

noncomputable section

/-- Quadratic ball counts give an inverse-cubic tail bounded by the
inverse radius. The finite dyadic partial sum is bounded by the
corresponding partial geometric sum. -/
theorem freeSector_inv_cube_tail_le {α : Type*} (S : Finset α) (d : α → ℝ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hd : ∀ z ∈ S, R ≤ d z)
    (hcard : ∀ r : ℝ, R ≤ r → ((S.filter fun z => d z ≤ r).card : ℝ) ≤ C * r ^ 2) :
    ∑ z ∈ S, (d z)⁻¹ ^ 3 ≤ 9 * C / R := by
  let B (j : ℕ) := S.filter fun z => d z ≤ (2 : ℝ) ^ j * R
  let w (z : α) := (d z)⁻¹ ^ 3
  have hR' (j : ℕ) : R ≤ (2 : ℝ) ^ j * R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hR.le
  have hB (j : ℕ) : B j ⊆ B (j + 1) := by
    intro z hz
    obtain ⟨hzS, hzd⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hzS, hzd.trans ?_⟩
    rw [pow_succ]
    linarith only [show 0 ≤ (2 : ℝ) ^ j * R by positivity]
  have hlocal (j : ℕ) : (∑ z ∈ B (j + 1) \ B j, w z) ≤
      4 * C / ((2 : ℝ) ^ j * R) := by
    let p := (2 : ℝ) ^ j * R
    have hp : 0 < p := by dsimp [p]; positivity
    have hc : (((B (j + 1) \ B j).card : ℕ) : ℝ) ≤ C * (2 * p) ^ 2 := by
      refine (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans ?_
      calc
        ((B (j + 1)).card : ℝ) ≤ C * ((2 : ℝ) ^ (j + 1) * R) ^ 2 :=
          hcard _ (hR' _)
        _ = _ := by dsimp [p]; rw [pow_succ]; ring
    calc
      _ ≤ ∑ _z ∈ B (j + 1) \ B j, p⁻¹ ^ 3 := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hzu, hzl⟩ := Finset.mem_sdiff.mp hz
        have hzS := (Finset.mem_filter.mp hzu).1
        have hd' : p ≤ d z := le_of_not_ge (fun h => hzl (Finset.mem_filter.mpr ⟨hzS, h⟩))
        exact pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans hd')) (inv_anti₀ hp hd') _
      _ = (((B (j + 1) \ B j).card : ℕ) : ℝ) * p⁻¹ ^ 3 := by simp [nsmul_eq_mul]
      _ ≤ (C * (2 * p) ^ 2) * p⁻¹ ^ 3 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by dsimp [p]; field_simp [hR.ne']; ring
  have hpartial (j : ℕ) : (∑ z ∈ B j, w z) ≤
      (9 - 8 / (2 : ℝ) ^ j) * C / R := by
    induction j with
    | zero =>
      calc
        _ ≤ ∑ _z ∈ B 0, R⁻¹ ^ 3 := Finset.sum_le_sum fun z hz => by
          have hz' := hd z (Finset.mem_filter.mp hz).1
          exact pow_le_pow_left₀ (inv_nonneg.mpr (hR.le.trans hz')) (inv_anti₀ hR hz') _
        _ = ((B 0).card : ℝ) * R⁻¹ ^ 3 := by simp [nsmul_eq_mul]
        _ ≤ (C * R ^ 2) * R⁻¹ ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [B, pow_zero, one_mul] using hcard R le_rfl
        _ ≤ _ := by
          rw [show (C * R ^ 2) * R⁻¹ ^ 3 = C / R by field_simp [hR.ne']]
          norm_num
    | succ j ih =>
      rw [← Finset.sum_sdiff (hB j) (f := w)]
      refine (add_le_add (hlocal j) ih).trans_eq ?_
      rw [pow_succ]
      field_simp [hR.ne']
      ring
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((∑ z ∈ S, d z) / R)
    (by norm_num : (1 : ℝ) < 2)
  have he : B j = S := Finset.filter_true_of_mem fun z hz => by
    apply le_of_lt
    refine (Finset.single_le_sum (f := d) (fun u hu => hR.le.trans (hd u hu)) hz).trans_lt ?_
    exact (div_lt_iff₀ hR).mp hj
  rw [← he]
  exact (hpartial j).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hC) hR.le)

/-- The scaled count near either free node is at most quadratic, uniformly
over all reciprocal translates and well-shaped periods. -/
theorem freeSector_scaledNodeBall_card_le (H : ℝ) (T : RGTorusShape)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : Circle × Circle) (ρ : OpenDensitySimplex)
    {r : ℝ} (hr : 1 ≤ r) :
    (((freeSectorCharacterGrid T θ).filter fun z =>
      (T.scale : ℝ) * freeSectorNodeDistance ρ z ≤ r).card : ℝ) ≤
      (2 * (2 * max 1 H / Real.pi + 4) ^ 2) * r ^ 2 := by
  let G := freeSectorCharacterGrid T θ
  let S (p : ℝ × ℝ) := G.filter fun z =>
    (T.scale : ℝ) * freeSectorAngularDistance p z ≤ r
  let p := freeFermiMomentum ρ
  have hsub : (G.filter fun z => (T.scale : ℝ) * freeSectorNodeDistance ρ z ≤ r) ⊆
      S p ∪ S (-p) := by
    intro z hz
    obtain ⟨hzG, hzr⟩ := Finset.mem_filter.mp hz
    rw [freeSectorNodeDistance, mul_min_of_nonneg _ _ (by positivity), min_le_iff] at hzr
    rcases hzr with hzr | hzr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzG, hzr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzG, hzr⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le (S p) (S (-p)))
  have hcast : (((G.filter fun z => (T.scale : ℝ) * freeSectorNodeDistance ρ z ≤ r).card : ℕ) : ℝ) ≤
      ((S p).card : ℝ) + ((S (-p)).card : ℝ) := by exact_mod_cast hcard
  refine hcast.trans ((add_le_add (freeSector_angularBall_card_le H T hshape θ p hr)
    (freeSector_angularBall_card_le H T hshape θ (-p) hr)).trans_eq ?_)
  ring

/-- The far-cell remainder has a uniform tail of order (1/R), where
(R) is the cutoff radius in mesh units and is independent of size. -/
theorem freeSector_scaledNode_inv_cube_tail_le (H : ℝ) (T : RGTorusShape)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : Circle × Circle) (ρ : OpenDensitySimplex)
    {R : ℝ} (hR : 1 ≤ R) :
    (∑ z ∈ (freeSectorCharacterGrid T θ).filter (fun z =>
      R < (T.scale : ℝ) * freeSectorNodeDistance ρ z),
      ((T.scale : ℝ) * freeSectorNodeDistance ρ z)⁻¹ ^ 3) ≤
        9 * (2 * (2 * max 1 H / Real.pi + 4) ^ 2) / R := by
  apply freeSector_inv_cube_tail_le _ _ (by positivity) (zero_lt_one.trans_le hR)
  · exact fun z hz => (Finset.mem_filter.mp hz).2.le
  · intro r hr
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans
      (freeSector_scaledNodeBall_card_le H T hshape θ ρ (hR.trans hr))
    intro z hz
    obtain ⟨hzS, hzr⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzS).1, hzr⟩

end

end TiltedIsing.Impl.RG

end

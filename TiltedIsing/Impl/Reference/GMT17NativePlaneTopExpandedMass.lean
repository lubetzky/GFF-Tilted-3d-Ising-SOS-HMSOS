-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopLowPfaffian
import TiltedIsing.Impl.Reference.GMT17NativeLinePower
import Mathlib.Tactic

/-! # Absolute bounds for the expanded two-vertex sector

Once the first outgoing leg is pinned, the two plaquettes have one
relative lattice translation. Each of the retained pairings of
the four fast fields has a cross line. That line is summable in
the translation, and the other line is uniformly bounded.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The bare top covariance depends only on the difference of the
positions with the two colors held fixed. -/
theorem planeCovariance_top_eq_displacement (x y : Position) (a b : Fin 4) :
    planeCovariance 0 0 (x, a) (y, b) =
      planeCovariance 0 0 (0, a) (-(x - y), b) := by
  simp only [planeCovariance, Prod.mk_sub_mk, zero_sub, neg_neg]

/-- A finite uniform bound on the norm of every bare top covariance. -/
theorem planeCovariance_top_uniform_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : Leg, ‖planeCovariance 0 0 a b‖ ≤ B := by
  obtain ⟨M, hM, hM₀, hcov⟩ :=
    planeCovariance_powerMoment_majorant 0 0 (ρ := 0) le_rfl zero_lt_one
  refine ⟨∑' x, M x, tsum_nonneg hM₀, ?_⟩
  rintro ⟨x, a⟩ ⟨y, b⟩
  rw [planeCovariance_top_eq_displacement]
  refine (le_trans ?_ (hM.le_tsum (x - y) fun i _ => hM₀ i))
  simpa only [pow_zero, one_mul] using hcov 0 (by simp) a b (x - y)

/-- Place a vertex at its unshifted site or at the relative translation. -/
@[expose] def relativeVertexSite (u : Fin 2) (x t : Position) : Position :=
  if u = 0 then x else x + t

private theorem topCrossLine_norm_summable (u v : Fin 2) (h : u ≠ v)
    (x y : Position) (a b : Fin 4) :
    Summable (fun t : Position => ‖planeCovariance 0 0
      (relativeVertexSite u x t, a) (relativeVertexSite v y t, b)‖) := by
  obtain ⟨M, hM, _, hcov⟩ :=
    planeCovariance_powerMoment_majorant 0 0 (ρ := 0) le_rfl zero_lt_one
  let f : Position ≃ Position := if u = 0 then
      (Equiv.neg Position).trans (Equiv.addRight (x - y))
    else Equiv.addRight (x - y)
  have hdiff (t : Position) : relativeVertexSite u x t - relativeVertexSite v y t = f t := by
    fin_cases u <;> fin_cases v
    · exact (h rfl).elim
    · simp only [relativeVertexSite, f, if_pos, show (1 : Fin 2) ≠ 0 by decide,
        if_false, Equiv.trans_apply, Equiv.neg_apply]
      change x - (y + t) = -t + (x - y)
      abel
    · simp only [relativeVertexSite, f, show (1 : Fin 2) ≠ 0 by decide,
        if_false, if_pos]
      change x + t - y = t + (x - y)
      abel
    · exact (h rfl).elim
  refine (f.summable_iff.mpr hM).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro t
  rw [planeCovariance_top_eq_displacement, hdiff]
  simpa only [Function.comp_apply, pow_zero, one_mul] using hcov 0 (by simp) a b (f t)

/-- A surviving expanded pairing of two bare plaquettes is absolutely
summable over their relative translation, even with a bounded multiplier
depending on the entire retained word. The condition on the two pairs
is the same one used in `planeConnectedPfaffian_two_eq_crossPairings`. -/
theorem planeTopCrossPair_norm_summable {α : Type*} (owner : α → Fin 2)
    (site : α → Position) (color : α → Fin 4) (a b c d : α)
    (weight : Position → ℂ) (L : ℝ) (hL : ∀ t, ‖weight t‖ ≤ L) :
    let K (t : Position) (i j : α) : ℂ := planeCovariance 0 0
      (relativeVertexSite (owner i) (site i) t, color i)
      (relativeVertexSite (owner j) (site j) t, color j)
    Summable (fun t : Position =>
      ‖if owner a = owner b ∧ owner c = owner d then 0 else weight t * (K t a b * K t c d)‖) := by
  classical
  intro K
  obtain ⟨B, hB, hbound⟩ := planeCovariance_top_uniform_bound
  have hK (t : Position) (i j : α) : ‖K t i j‖ ≤ B := hbound _ _
  have hcross (i j : α) (h : owner i ≠ owner j) : Summable (fun t => ‖K t i j‖) :=
    topCrossLine_norm_summable _ _ h _ _ _ _
  have hL₀ : 0 ≤ L := (norm_nonneg (weight 0)).trans (hL 0)
  by_cases hab : owner a = owner b
  · by_cases hcd : owner c = owner d
    · simp [hab, hcd]
    · simp only [hcd, and_false, if_false]
      refine ((hcross c d hcd).mul_left (L * B)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      intro t
      simp only [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hL t) (hK t a b) (norm_nonneg _) hL₀) (norm_nonneg _)
  · simp only [hab, false_and, if_false]
    refine ((hcross a b hab).mul_left (L * B)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro t
    rw [norm_mul, norm_mul, mul_comm ‖K t a b‖ ‖K t c d‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hL t) (hK t c d) (norm_nonneg _) hL₀) (norm_nonneg _)

end TiltedIsing.Impl.Reference.GMT17Native

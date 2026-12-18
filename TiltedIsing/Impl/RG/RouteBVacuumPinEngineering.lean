-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumInheritedSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEngineering

import Mathlib.Tactic

/-! # Scale accounting for tested vacuum mergers -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem vacuumIntegrated_parentPrice_eq
    {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (e : SourceWord)
    (owner : Fin e.length → Fin (r + 1)) {b s c₁ cΓ : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hΓ : 0 < cΓ) (hqr : r ≤ vacuumPairs d) :
    ‖jetKernelOneStepDatumNormalization d.family‖ *
        ((cΓ * s) ^ (vacuumPairs d - r) * (c₁ / s) ^ r) =
      (c₁ / cΓ) ^ r * s ^ 2 * ∏ i, (Real.sqrt cΓ / b) ^ (d.degree i + 2) *
        sineBranchDegreeWeight b s (d.degree i + 2) := by
  have he := item5_vacuumHistory_engineering d e owner (c₁ := c₁) hb hs hΓ hqr
  let q := vacuumPairs d
  let a := ‖jetKernelOneStepDatumNormalization d.family‖ * ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r)
  let w i := (Real.sqrt cΓ / b) ^ (d.degree i + 2) * sineBranchDegreeWeight b s (d.degree i + 2)
  have hw : s ^ ((e.length : ℝ) - 2) * a =
      (c₁ / cΓ) ^ r * ∏ i, w i * s ^ (subword e owner i).length := by
    simpa only [a, w, q, mul_assoc] using he
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, item5_sum_subword_length] at hw
  have hscale : s ^ e.length = s ^ ((e.length : ℝ) - 2) * s ^ 2 := by
    rw [← Real.rpow_natCast s e.length, ← Real.rpow_natCast s 2, ← Real.rpow_add hs]
    congr 1
    push_cast
    ring
  rw [hscale] at hw
  change a = (c₁ / cΓ) ^ r * s ^ 2 * ∏ i, w i
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hs ((e.length : ℝ) - 2)).ne'
  exact hw.trans (by ac_rfl)

/-- The sourced children each consume one (s^2). The first one
uses the vacuum output price and each further one uses a pinned
line. Retaining a fraction `θ` of the pointwise line's spatial
weight leaves the displayed scale loss after these prices cancel. -/
theorem packet9_vacuumMixed_parentPrice_eq
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    {b s c₁ cΓ θ : ℝ} (hb : 0 < b) (hs : 0 < s) (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hqr : r ≤ vacuumPairs d) :
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let w i := (Real.sqrt cΓ / b) ^ (d.degree i + 2) *
      sineBranchDegreeWeight b s (d.degree i + 2)
    ‖jetKernelOneStepDatumNormalization d.family‖ *
      ((cΓ * s) ^ (vacuumPairs d - r) *
        ∏ i : {i : Fin (r + 1) // i ≠ owner 0},
          if i.val ∈ Set.range owner then (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ else c₁ / s) =
      ((c₁ / cΓ) ^ r * (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) *
        s ^ (-(2 * θ * (p : ℝ)))) *
      ((s ^ 2) ^ (p + 1) * ∏ i, w i) := by
  intro p w
  have h₀ := vacuumIntegrated_parentPrice_eq d [] Fin.elim0 (c₁ := c₁) hb hs hΓ hqr
  rw [packet9_parentLineBudget_eq_of_pins owner h₁ hΓ hs]
  let gain := ((cΓ / c₁) * s ^ 2) ^ ((1 - θ) * (p : ℝ))
  let G := (cΓ * s) ^ (vacuumPairs d - r)
  let L := (c₁ / s) ^ r
  let N := ‖jetKernelOneStepDatumNormalization d.family‖
  change N * (G * (L * gain)) = _
  rw [show N * (G * (L * gain)) = (N * (G * L)) * gain by ac_rfl, h₀]
  unfold gain
  rw [Real.mul_rpow (div_nonneg hΓ.le h₁.le) (sq_nonneg _)]
  change (c₁ / cΓ) ^ r * s ^ 2 * (∏ i, w i) *
    ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * (s ^ 2 : ℝ) ^ ((1 - θ) * (p : ℝ))) = _
  have hscale : s ^ 2 * (s ^ 2 : ℝ) ^ ((1 - θ) * (p : ℝ)) =
      s ^ (-(2 * θ * (p : ℝ))) * (s ^ 2) ^ (p + 1) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast _ (p + 1),
      ← Real.rpow_mul hs.le, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    push_cast
    ring
  calc
    _ = ((c₁ / cΓ) ^ r * (cΓ / c₁) ^ ((1 - θ) * (p : ℝ))) *
        (s ^ 2 * (s ^ 2 : ℝ) ^ ((1 - θ) * (p : ℝ))) * ∏ i, w i := by ac_rfl
    _ = _ := by rw [hscale]; ac_rfl

/-- Allocating at least one source makes the root a sourced child.
The product of all the sourced-child square prices therefore contains
one more factor than the product over sourced nonroot pivots. -/
theorem packet9_vacuumSourceSquare_prod
    {r m : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) (s : ℝ) :
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    (∏ i, if i ∈ Set.range owner then s ^ 2 else 1) = (s ^ 2) ^ (p + 1) := by
  intro p
  let f (i : Fin (r + 1)) := if i ∈ Set.range owner then s ^ 2 else 1
  change (∏ i, f i) = _
  rw [Fin.prod_univ_succAbove f (owner 0)]
  have hroot : f (owner 0) = s ^ 2 := ite_eq_left (Set.mem_range_self 0)
  have hprod : (∏ i : Fin r, f ((owner 0).succAbove i)) =
      ∏ i : {i : Fin (r + 1) // i ≠ owner 0}, f i.val := by
    exact Equiv.prod_comp (finSuccAboveEquiv (owner 0)) (fun i => f i.val)
  rw [hroot, hprod]
  simp only [f, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  exact (pow_succ' (s ^ 2) p).symm

end TiltedIsing.Impl.RG.Weak51
end

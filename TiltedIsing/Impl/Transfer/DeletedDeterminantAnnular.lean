-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantGridCount
import Mathlib.Tactic

/-! # Summing the third-derivative majorant over reciprocal-grid annuli -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- Statement for the annular summation in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`].
The sum of the inverse cubes of the rescaled distances outside radius
`R/N` is bounded uniformly in the shifted grid. Thus the per-cell factor
`N⁻³ dist(k,p)⁻³` from Taylor's theorem has bounded total around either zero. -/
theorem rgMomentumGrid_sum_invCube_far_le (T : RGTorusShape) {H R : ℝ}
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H) (hR : 0 < R)
    (θ : ℝ × ℝ) (p : FourierTorus) :
    let d := min (Real.pi / (3*H)) Real.pi
    let N : ℝ := T.scale
    (∑ k ∈ (rgMomentumGrid T.basis θ).filter (fun k => R < N * dist k p),
        ((N * dist k p)^3)⁻¹) ≤ 2 * ((2*R+d)/d)^2 / R^3 := by
  dsimp only
  let d := min (Real.pi / (3*H)) Real.pi
  let N : ℝ := T.scale
  let D := fun k : FourierTorus => N * dist k p
  let g := fun k : FourierTorus => ((D k)^3)⁻¹
  let G := rgMomentumGrid T.basis θ
  let L (j : ℕ) := R*(2:ℝ)^j
  let S (j : ℕ) := G.filter (fun k => R < D k ∧ D k ≤ L j)
  let E (j : ℕ) := S (j+1) \ S j
  let A := ((2*R+d)/d)^2 / R^3
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hd : 0 < d := lt_min (by positivity) Real.pi_pos
  have hL (j : ℕ) : 0 < L j := by dsimp [L]; positivity
  have hLstep (j : ℕ) : L (j+1) = 2*L j := by dsimp [L]; rw [pow_succ]; ring
  have hsub (j : ℕ) : S j ⊆ S (j+1) := by
    intro k hk
    obtain ⟨hg, hr, hle⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hg, hr, hle.trans (by rw [hLstep]; linarith [hL j])⟩
  have hE (j : ℕ) : (∑ k ∈ E j, g k) ≤ A * ((1/2 : ℝ)^j) := by
    have hcard : ((E j).card : ℝ) ≤ ((L (j+1)+d)/d)^2 := by
      refine le_trans ?_ (rgMomentumGrid_card_near_le T hH hshape (hL (j+1)).le θ p)
      exact_mod_cast Finset.card_le_card (show E j ⊆ G.filter
        (fun k => dist k p ≤ L (j+1)/N) from fun k hk => by
          obtain ⟨hg, _, hle⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1
          exact Finset.mem_filter.mpr ⟨hg, (le_div_iff₀ hN).mpr (by simpa [D, mul_comm] using hle)⟩)
    have hcalc : ((L (j+1)+d)/d)^2 / (L j)^3 ≤ A * ((1/2 : ℝ)^j) := by
      have hp : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
      have hb : L (j+1)+d ≤ (2*R+d)*(2:ℝ)^j := by
        rw [hLstep]
        dsimp [L]
        nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hp)]
      calc
        _ ≤ (((2*R+d)*(2:ℝ)^j)/d)^2 / (L j)^3 :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hb hd.le) _) (by positivity)
        _ = _ := by
          dsimp [A,L]
          rw [div_pow, one_div_pow]
          field_simp
          <;> ring
    calc
      _ ≤ ∑ _ ∈ E j, ((L j)^3)⁻¹ := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hS, hn⟩ := Finset.mem_sdiff.mp hk
        obtain ⟨hg, hRk, _⟩ := Finset.mem_filter.mp hS
        have hfar : L j ≤ D k := le_of_lt (lt_of_not_ge
          (fun h => hn (Finset.mem_filter.mpr ⟨hg, hRk, h⟩)))
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (hL j).le hfar _)
      _ = ((E j).card : ℝ) / (L j)^3 := by simp [div_eq_mul_inv]
      _ ≤ ((L (j+1)+d)/d)^2 / (L j)^3 :=
        div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ _ := hcalc
  have hS (j : ℕ) : (∑ k ∈ S j, g k) ≤ 2*A*(1-(1/2 : ℝ)^j) := by
    induction j with
    | zero =>
      have he : S 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨_, hl, hu⟩ := Finset.mem_filter.mp hk
        exact (not_lt_of_ge (by simpa [L] using hu)) hl
      simp [he]
    | succ j ih =>
      have heq := Finset.sum_sdiff (f := g) (hsub j)
      change (∑ k ∈ E j, g k) + (∑ k ∈ S j, g k) = _ at heq
      rw [← heq, pow_succ]
      linarith [hE j]
  let total := ∑ k ∈ G, D k
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (total/R) (by norm_num : (1:ℝ) < 2)
  have hfar : G.filter (fun k => R < D k) = S j := by
    apply Finset.filter_congr
    intro k hk
    have ht : D k ≤ total := Finset.single_le_sum (f := D)
      (fun _ _ => mul_nonneg hN.le dist_nonneg) hk
    have h' : D k ≤ L j := ht.trans (by
      simpa [L, mul_comm] using ((div_lt_iff₀ hR).mp hj).le)
    exact (and_iff_left h').symm
  change (∑ k ∈ G.filter (fun k => R < D k), g k) ≤ _
  rw [hfar]
  calc
    _ ≤ 2*A*(1-(1/2 : ℝ)^j) := hS j
    _ ≤ 2*A := mul_le_of_le_one_right (by dsimp [A]; positivity) (by
      linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j])
    _ = _ := by dsimp [A]; ring

end TiltedIsing.Impl.Transfer

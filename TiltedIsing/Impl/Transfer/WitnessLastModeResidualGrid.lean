-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantGridCount
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! # Summation of the residual Hessian majorant over reciprocal cells -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- The inverse-distance Hessian majorant in the proof of Proposition 5.37 [`prop:last-mode-source-formula`] has
summed weight of order the cutoff radius. The distances are rescaled by
the torus size, so dividing the comparison by that size gives the
unnormalized centered-cell error of order the physical cutoff radius. -/
theorem rgMomentumGrid_sum_inv_on_annulus_le (T : RGTorusShape) {H R S : ℝ}
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H) (hR : 0 < R) (hS : 0 ≤ S)
    (θ : ℝ × ℝ) (p : FourierTorus) :
    let d := min (Real.pi / (3*H)) Real.pi
    let N : ℝ := T.scale
    (∑ k ∈ (rgMomentumGrid T.basis θ).filter (fun k =>
      R < N * dist k p ∧ N * dist k p ≤ S), (N * dist k p)⁻¹) ≤
        2 * ((2 + d / R) / d)^2 * S := by
  dsimp only
  let d := min (Real.pi / (3*H)) Real.pi
  let N : ℝ := T.scale
  let D (k : FourierTorus) := N * dist k p
  let G := rgMomentumGrid T.basis θ
  let L (j : ℕ) := R * (2 : ℝ)^j
  let B (j : ℕ) := G.filter (fun k => R < D k ∧ D k ≤ L j)
  let E (j : ℕ) := B (j+1) \ B j
  let A := ((2 + d / R) / d)^2
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hd : 0 < d := lt_min (by positivity) Real.pi_pos
  have hL (j : ℕ) : 0 < L j := by dsimp [L]; positivity
  have hRL (j : ℕ) : R ≤ L j := by
    simpa only [L, mul_one] using
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)) hR.le
  have hstep (j : ℕ) : L (j+1) = 2 * L j := by dsimp [L]; rw [pow_succ]; ring
  have hsub (j : ℕ) : B j ⊆ B (j+1) := by
    intro k hk
    obtain ⟨hg, hr, hl⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hg, hr, hl.trans (by rw [hstep]; linarith [hL j])⟩
  have hE (j : ℕ) : (∑ k ∈ E j, (D k)⁻¹) ≤ A * L j := by
    have hcard : ((E j).card : ℝ) ≤ ((L (j+1) + d) / d)^2 := by
      refine le_trans ?_ (rgMomentumGrid_card_near_le T hH hshape (hL (j+1)).le θ p)
      exact_mod_cast Finset.card_le_card (show E j ⊆ G.filter
        (fun k => dist k p ≤ L (j+1) / N) from fun k hk => by
          obtain ⟨hg, _, hl⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1
          exact Finset.mem_filter.mpr ⟨hg, (le_div_iff₀ hN).mpr (by simpa [D, mul_comm] using hl)⟩)
    have hl : L (j+1) + d ≤ (2 + d / R) * L j := by
      rw [hstep, add_mul]
      have hh := mul_le_mul_of_nonneg_left (hRL j) (show 0 ≤ d / R by positivity)
      rw [div_mul_cancel₀ _ hR.ne'] at hh
      linarith
    calc
      _ ≤ ∑ _ ∈ E j, (L j)⁻¹ := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hk
        obtain ⟨hg, hkR, _⟩ := Finset.mem_filter.mp hb
        exact inv_anti₀ (hL j) (le_of_not_ge fun hh =>
          hn (Finset.mem_filter.mpr ⟨hg, hkR, hh⟩))
      _ = ((E j).card : ℝ) / L j := by simp [div_eq_mul_inv]
      _ ≤ ((L (j+1) + d) / d)^2 / L j :=
        div_le_div_of_nonneg_right hcard (hL j).le
      _ ≤ (((2 + d / R) * L j) / d)^2 / L j :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀
          (by positivity) (div_le_div_of_nonneg_right hl hd.le) _) (hL j).le
      _ = A * L j := by
        dsimp only [A]
        field_simp
  have hB (j : ℕ) : (∑ k ∈ B j, (D k)⁻¹) ≤ A * L j := by
    induction j with
    | zero =>
      have he : B 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
        obtain ⟨_, hr, hl⟩ := Finset.mem_filter.mp hk
        exact (not_lt_of_ge (by simpa [L] using hl)) hr
      simp only [he, Finset.sum_empty]
      positivity
    | succ j ih =>
      have heq := Finset.sum_sdiff (f := fun k => (D k)⁻¹) (hsub j)
      change (∑ k ∈ E j, (D k)⁻¹) + (∑ k ∈ B j, (D k)⁻¹) = _ at heq
      rw [← heq, hstep, mul_comm 2, ← mul_assoc]
      linarith [hE j]
  let F := G.filter (fun k => R < D k ∧ D k ≤ S)
  change (∑ k ∈ F, (D k)⁻¹) ≤ 2 * A * S
  by_cases hRS : S ≤ R
  · have hF : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
      obtain ⟨_, hr, hs⟩ := Finset.mem_filter.mp hk
      exact (not_lt_of_ge (hs.trans hRS)) hr
    rw [hF, Finset.sum_empty]
    positivity
  have hex : ∃ j, S ≤ L j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (S / R) (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, ((div_lt_iff₀ hR).mp hj).le.trans_eq (mul_comm _ _)⟩
  have hF : F ⊆ B (Nat.find hex) := by
    intro k hk
    obtain ⟨hg, hr, hs⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hg, hr, hs.trans (Nat.find_spec hex)⟩
  have hLbound : L (Nat.find hex) ≤ 2 * S := by
    cases hj : Nat.find hex with
    | zero => simpa only [L, pow_zero, mul_one] using (show R ≤ 2 * S by linarith)
    | succ j =>
      rw [hstep]
      have hh : ¬ S ≤ L j := Nat.find_min hex (by rw [hj]; exact Nat.lt_succ_self _)
      linarith
  calc
    _ ≤ ∑ k ∈ B (Nat.find hex), (D k)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => by dsimp [D]; positivity)
    _ ≤ A * L (Nat.find hex) := hB _
    _ ≤ 2 * A * S := by
      simpa only [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hLbound (by positivity : 0 ≤ A)

/-- Sum the centered-cell errors in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. The bounded
number of near cells pays one inverse torus scale. The inverse-distance
far-cell estimate sums to the cutoff radius. The stopping rule absorbs
the former contribution into the latter. -/
theorem witnessLastMode_residualGrid_sum_le_of_cellErrors
    (T : RGTorusShape) {H R s cstar α : ℝ} (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (hR : 0 < R)
    (hs : 0 ≤ s) (hcstar : 0 < cstar) (hα : 0 ≤ α)
    (hstop : cstar ≤ (T.scale : ℝ) * s)
    (θ : ℝ × ℝ) (p : FourierTorus) (err : FourierTorus → ℂ)
    (hnear : ∀ k ∈ rgMomentumGrid T.basis θ,
      (T.scale : ℝ) * dist k p ≤ R → ‖err k‖ ≤ α / (T.scale : ℝ))
    (hfar : ∀ k ∈ rgMomentumGrid T.basis θ,
      R < (T.scale : ℝ) * dist k p → (T.scale : ℝ) * dist k p ≤ (T.scale : ℝ) * s →
        ‖err k‖ ≤ (α / (T.scale : ℝ)) * ((T.scale : ℝ) * dist k p)⁻¹)
    (hout : ∀ k ∈ rgMomentumGrid T.basis θ,
      R < (T.scale : ℝ) * dist k p → (T.scale : ℝ) * s < (T.scale : ℝ) * dist k p →
        err k = 0) :
    let d := min (Real.pi / (3 * H)) Real.pi
    ‖∑ k ∈ rgMomentumGrid T.basis θ, err k‖ ≤
      α * s * ((((R + d) / d)^2) / cstar + 2 * ((2 + d / R) / d)^2) := by
  intro d
  let N : ℝ := T.scale
  let G := rgMomentumGrid T.basis θ
  let D (k : FourierTorus) := N * dist k p
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  let close (k : FourierTorus) := D k ≤ R
  let band (k : FourierTorus) := R < D k ∧ D k ≤ N * s
  have hcount : ((G.filter close).card : ℝ) ≤ ((R + d) / d)^2 := by
    have he : G.filter close = G.filter (fun k => dist k p ≤ R / N) := by
      apply Finset.filter_congr
      intro k _
      change N * dist k p ≤ R ↔ dist k p ≤ R / N
      rw [le_div_iff₀ hN, mul_comm N]
    rw [he]
    exact rgMomentumGrid_card_near_le T hH hshape hR.le θ p
  have hsum : (∑ k ∈ G.filter band, (D k)⁻¹) ≤ 2 * ((2 + d / R) / d)^2 * (N * s) :=
    rgMomentumGrid_sum_inv_on_annulus_le T hH hshape hR (mul_nonneg hN.le hs) θ p
  have hterm (k) (hk : k ∈ G) :
      ‖err k‖ ≤ (if close k then α / N else 0) +
        (if band k then (α / N) * (D k)⁻¹ else 0) := by
    by_cases hc : close k
    · have hn : ¬ band k := fun hb => (not_lt_of_ge hc) hb.1
      simpa only [ite_eq_left hc, ite_eq_right hn, add_zero] using hnear k hk hc
    · have hfar' : R < D k := lt_of_not_ge hc
      by_cases hb : D k ≤ N * s
      · have hb' : band k := ⟨hfar', hb⟩
        simpa only [ite_eq_right hc, ite_eq_left hb', zero_add] using hfar k hk hfar' hb
      · have hb' : ¬ band k := fun hh => hb hh.2
        simp only [ite_eq_right hc, ite_eq_right hb', add_zero]
        rw [hout k hk hfar' (lt_of_not_ge hb)]
        simp
  have hscale : α / N ≤ α * s / cstar := by
    apply (le_div_iff₀ hcstar).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hN).mpr
    calc
      α * cstar ≤ α * (N * s) := mul_le_mul_of_nonneg_left hstop hα
      _ = α * s * N := by ring
  calc
    _ ≤ ∑ k ∈ G, ‖err k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ G, ((if close k then α / N else 0) +
        (if band k then (α / N) * (D k)⁻¹ else 0)) := Finset.sum_le_sum hterm
    _ = (α / N) * (G.filter close).card + (α / N) * ∑ k ∈ G.filter band, (D k)⁻¹ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
      simp [mul_comm]
    _ ≤ (α * s / cstar) * ((R + d) / d)^2 + (α / N) * (2 * ((2 + d / R) / d)^2 * (N * s)) :=
      add_le_add (mul_le_mul hscale hcount (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by field_simp

end TiltedIsing.Impl.Transfer

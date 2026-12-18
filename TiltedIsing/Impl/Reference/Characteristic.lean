-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.FixedPoint
public import TiltedIsing.Impl.Reference.LagSum
import Mathlib.Tactic

/-! # The characteristic equation for the stabilized one-source recursion -/

public section

open Metric Set

namespace TiltedIsing.Impl.Reference.Packet7R1

private theorem norm_pow_sub_pow_le {x y : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (l : ℕ) :
    ‖x ^ l - y ^ l‖ ≤ (l : ℝ) * M ^ (l - 1) * ‖x - y‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    cases l with
    | zero => simp
    | succ k =>
      have hpow : M ^ (k + 1) = M ^ k * M := pow_succ M k
      have heq : x ^ (k + 2) - y ^ (k + 2) =
          (x ^ (k + 1) - y ^ (k + 1)) * x + y ^ (k + 1) * (x - y) := by
        rw [pow_succ x (k + 1), pow_succ y (k + 1)]
        ring
      rw [heq]
      calc
        _ ≤ ‖x ^ (k + 1) - y ^ (k + 1)‖ * ‖x‖ + ‖y‖ ^ (k + 1) * ‖x - y‖ := by
          simpa only [norm_mul, norm_pow] using norm_add_le
            ((x ^ (k + 1) - y ^ (k + 1)) * x) (y ^ (k + 1) * (x - y))
        _ ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * ‖x - y‖ * M + M ^ (k + 1) * ‖x - y‖ := by
          refine add_le_add (mul_le_mul ?_ hx (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _))
          simpa using ih
        _ = _ := by simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; rw [hpow]; ring

private theorem norm_inv_pow_sub_inv_pow {z w : ℂ} (hz : rootRadius ≤ ‖z‖)
    (hw : rootRadius ≤ ‖w‖) (l : ℕ) :
    ‖(z⁻¹) ^ l - (w⁻¹) ^ l‖ ≤
      (l : ℝ) * rootRadius⁻¹ ^ l / rootRadius * ‖z - w‖ := by
  have hR := rootRadius_pos
  have hi {v : ℂ} (hv : rootRadius ≤ ‖v‖) : ‖v⁻¹‖ ≤ rootRadius⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hR hv
  have hinv : ‖z⁻¹ - w⁻¹‖ ≤ rootRadius⁻¹ * rootRadius⁻¹ * ‖z - w‖ := by
    rw [inv_sub_inv' (norm_pos_iff.mp (hR.trans_le hz)) (norm_pos_iff.mp (hR.trans_le hw)),
      norm_mul, norm_mul, norm_sub_rev w z, mul_right_comm]
    gcongr
    · exact hi hz
    · exact hi hw
  cases l with
  | zero => simp
  | succ n =>
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) * rootRadius⁻¹ ^ n * ‖z⁻¹ - w⁻¹‖ := by
        exact norm_pow_sub_pow_le (inv_nonneg.mpr hR.le) (hi hz) (hi hw) (n + 1)
      _ ≤ ((n + 1 : ℕ) : ℝ) * rootRadius⁻¹ ^ n *
          (rootRadius⁻¹ * rootRadius⁻¹ * ‖z - w‖) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- The characteristic function at a trial multiplier. -/
@[expose] noncomputable def characteristic (a : ℂ → ℂ) (m : ℕ → ℂ → ℂ)
    (g z : ℂ) : ℂ :=
  a g + ∑' l, m l g * (z⁻¹) ^ l

/-- The absolute bound for the characteristic series at a guarded multiplier. -/
theorem characteristic_term_le {m : ℕ → ℂ} {A : ℝ} {z : ℂ}
    (hm : ∀ l, ‖m l‖ ≤ A * decay (3 / 4) ^ l) (hz : rootRadius ≤ ‖z‖) (l : ℕ) :
    ‖m l * (z⁻¹) ^ l‖ ≤ A * decay (11 / 16) ^ l := by
  have hzi : ‖z⁻¹‖ ≤ rootRadius⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ rootRadius_pos hz
  rw [norm_mul, norm_pow]
  calc
    _ ≤ (A * decay (3 / 4) ^ l) * rootRadius⁻¹ ^ l :=
      mul_le_mul (hm l) (pow_le_pow_left₀ (norm_nonneg _) hzi _) (by positivity)
        ((norm_nonneg _).trans (hm l))
    _ = _ := by rw [mul_assoc, ← mul_pow, ← div_eq_mul_inv, memory_div_rootRadius]

/-- The near-one multiplier has a uniformly analytic branch when the
stabilized carry and the fixed-lag limits are holomorphic and small. -/
theorem characteristic_root {a : ℂ → ℂ} {m : ℕ → ℂ → ℂ} {d A : ℝ}
    (hd : 0 < d) (hA : 0 < A)
    (ha : AnalyticOnNhd ℂ a (ball 0 d))
    (hm : ∀ l, AnalyticOnNhd ℂ (m l) (ball 0 d))
    (hsize : ∀ g ∈ ball (0 : ℂ) d, ‖a g - 1‖ ≤ A * ‖g‖ ∧
      ∀ l, ‖m l g‖ ≤ A * ‖g‖ * decay (3 / 4) ^ l)
    (hreal : ∀ g : ℝ, (g : ℂ) ∈ ball (0 : ℂ) d →
      (a g).im = 0 ∧ ∀ l, (m l g).im = 0) :
    let s := decay (11 / 16)
    let C := A * (1 + 1 / (1 - s))
    let L := ∑' l : ℕ, (l : ℝ) * s ^ l
    let d' := min d (min ((1 - rootRadius) / C) (rootRadius / (2 * A * (L + 1))))
    0 < d' ∧ ∃ ρ : ℂ → ℂ, AnalyticOnNhd ℂ ρ (ball 0 d') ∧
      (∀ g ∈ ball (0 : ℂ) d', rootRadius ≤ ‖ρ g‖ ∧
        ρ g = characteristic a m g (ρ g) ∧ ‖ρ g - 1‖ ≤ C * ‖g‖) ∧
      ∀ g : ℝ, (g : ℂ) ∈ ball (0 : ℂ) d' → (ρ g).im = 0 := by
  dsimp only
  let s := decay (11 / 16)
  let C := A * (1 + 1 / (1 - s))
  let L := ∑' l : ℕ, (l : ℝ) * s ^ l
  let u := 1 - rootRadius
  let d' := min d (min (u / C) (rootRadius / (2 * A * (L + 1))))
  change 0 < d' ∧ ∃ ρ : ℂ → ℂ, AnalyticOnNhd ℂ ρ (ball 0 d') ∧ _
  have hs : 0 < s := decay_pos _
  have hs₁ : s < 1 := decay_lt_one (by norm_num)
  have hu : 0 < u := sub_pos.mpr rootRadius_lt_one
  have hC : 0 < C := mul_pos hA (by positivity [sub_pos.mpr hs₁])
  have hLterm (l : ℕ) : 0 ≤ (l : ℝ) * s ^ l := by positivity
  have hLsum : Summable (fun l : ℕ => (l : ℝ) * s ^ l) := by
    have hsn : ‖s‖ < 1 := by simpa [Real.norm_of_nonneg hs.le] using hs₁
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hsn
  have hL : 0 ≤ L := tsum_nonneg hLterm
  have hd' : 0 < d' := lt_min hd (lt_min (div_pos hu hC) (by positivity [rootRadius_pos]))
  have hsub : ball (0 : ℂ) d' ⊆ ball 0 d := ball_subset_ball (min_le_left ..)
  have hguard {z : ℂ} (hz : z ∈ closedBall (1 : ℂ) u) : rootRadius ≤ ‖z‖ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have h := norm_add_le z (1 - z)
    rw [add_comm z, sub_add_cancel, norm_one, norm_sub_rev] at h
    dsimp [u] at hz
    linarith
  have hgeom := hasSum_geometric_of_lt_one hs.le hs₁
  have habs (g : ℂ) (hg : g ∈ ball (0 : ℂ) d') {z : ℂ} (hz : rootRadius ≤ ‖z‖) :
      Summable (fun l => ‖m l g * (z⁻¹) ^ l‖) :=
    (hgeom.mul_left (A * ‖g‖)).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (characteristic_term_le ((hsize g (hsub hg)).2) hz)
  obtain ⟨ρ, hρ, hr, hrealρ⟩ := analytic_fixedPoint_near_one
    (Φ := characteristic a m) hd' hu hC.le (show C * d' ≤ u from by
      have hdC : d' ≤ u / C := (min_le_right ..).trans (min_le_left ..)
      exact (mul_comm d' C ▸ (le_div_iff₀ hC).mp hdC))
    (fun g hg z hz => by
      have hab := habs g hg (hguard hz)
      have hts := (hgeom.mul_left (A * ‖g‖)).tsum_eq
      calc
        ‖characteristic a m g z - 1‖ ≤ ‖a g - 1‖ + ‖∑' l, m l g * (z⁻¹) ^ l‖ := by
          rw [characteristic, add_sub_right_comm]
          exact norm_add_le _ _
        _ ≤ A * ‖g‖ + ∑' l, (A * ‖g‖) * s ^ l := add_le_add (hsize g (hsub hg)).1
          ((norm_tsum_le_tsum_norm hab).trans
            (hab.tsum_le_tsum (characteristic_term_le (hsize g (hsub hg)).2 (hguard hz))
              (hgeom.mul_left _).summable))
        _ = C * ‖g‖ := by rw [hts]; dsimp [C]; simp only [one_div]; ring)
    (fun g hg z hz w hw => by
      have hz' := hguard hz
      have hw' := hguard hw
      have habz := habs g hg hz'
      have habw := habs g hg hw'
      let F := A * ‖g‖ / rootRadius * ‖z - w‖
      have hdiff (l : ℕ) :
          ‖m l g * (z⁻¹) ^ l - m l g * (w⁻¹) ^ l‖ ≤ F * ((l : ℝ) * s ^ l) := by
        rw [← mul_sub, norm_mul]
        calc
          _ ≤ (A * ‖g‖ * decay (3 / 4) ^ l) *
              ((l : ℝ) * rootRadius⁻¹ ^ l / rootRadius * ‖z - w‖) :=
            mul_le_mul ((hsize g (hsub hg)).2 l) (norm_inv_pow_sub_inv_pow hz' hw' l)
              (norm_nonneg _) (by positivity [decay_pos (3 / 4)])
          _ = F * ((l : ℝ) * s ^ l) := by
            dsimp [F, s]
            rw [← memory_div_rootRadius, div_pow, div_eq_mul_inv, inv_pow]
            ring
      have hnorm : Summable (fun l => ‖m l g * (z⁻¹) ^ l - m l g * (w⁻¹) ^ l‖) :=
        (hLsum.mul_left F).of_nonneg_of_le (fun _ => norm_nonneg _) hdiff
      have hsmall : A * ‖g‖ / rootRadius * L ≤ 1 / 2 := by
        have hgd : ‖g‖ ≤ rootRadius / (2 * A * (L + 1)) :=
          (mem_ball_zero_iff.mp hg).le.trans ((min_le_right ..).trans (min_le_right ..))
        have hden : 0 < 2 * A * (L + 1) := by positivity
        have h := (le_div_iff₀ hden).mp hgd
        rw [div_mul_eq_mul_div, div_le_iff₀ rootRadius_pos]
        nlinarith [mul_nonneg (norm_nonneg g) hA.le]
      rw [characteristic, characteristic, add_sub_add_left_eq_sub]
      have heq := (habz.of_norm.hasSum.sub habw.of_norm.hasSum).tsum_eq
      rw [← heq]
      calc
        _ ≤ ∑' l, ‖m l g * (z⁻¹) ^ l - m l g * (w⁻¹) ^ l‖ := norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' l : ℕ, F * ((l : ℝ) * s ^ l) := hnorm.tsum_le_tsum hdiff (hLsum.mul_left F)
        _ = (A * ‖g‖ / rootRadius * L) * ‖z - w‖ := by
          rw [(hLsum.hasSum.mul_left F).tsum_eq]; dsimp [F]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    (fun f hf hfmem => by
      apply DifferentiableOn.add (ha.differentiableOn.mono hsub)
      refine Complex.differentiableOn_tsum_of_summable_norm
        (hgeom.mul_left (A * d')).summable ?_ isOpen_ball ?_
      · intro l
        exact ((hm l).differentiableOn.mono hsub).mul
          ((hf.inv fun g hg => norm_pos_iff.mp (rootRadius_pos.trans_le (hguard (hfmem g hg)))).pow l)
      · intro l g hg
        apply (characteristic_term_le (hsize g (hsub hg)).2 (hguard (hfmem g hg)) l).trans
        gcongr
        exact (mem_ball_zero_iff.mp hg).le)
    (fun g hg z _ hz => by
      obtain ⟨ha', hm'⟩ := hreal g (hsub hg)
      have haz : ((a g).re : ℂ) = a g := Complex.ext (by simp) (by simp [ha'])
      have hcz : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz])
      have hcm (l : ℕ) : ((m l g).re : ℂ) = m l g :=
        Complex.ext (by simp) (by simp [hm' l])
      rw [characteristic, ← haz]
      have hc : (∑' l, m l g * (z⁻¹) ^ l) =
          ((∑' l, (m l g).re * (z.re⁻¹) ^ l : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        congr 1
        funext l
        change _ = (((m l g).re * (z.re⁻¹) ^ l : ℝ) : ℂ)
        push_cast
        rw [hcm, hcz]
      rw [hc, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero])
  exact ⟨hd', ρ, hρ, fun g hg => ⟨hguard (hr g hg).1, (hr g hg).2⟩, hrealρ⟩

end TiltedIsing.Impl.Reference.Packet7R1

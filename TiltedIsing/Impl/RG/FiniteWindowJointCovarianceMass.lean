-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
import TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem jointCutoffRadius_lt (w : Window) :
    w.L * (packet7InitialRadius w.D / (2 : ℝ) ^ jointStop w) < 32 := by
  have hs : 0 < Real.sqrt (referenceLatticeOrientedMatrix w.D).det :=
    Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos w.D)
  let x := packet9TorusSize w.D w.L 0 / 8
  have hx : x < (2 : ℝ) ^ (jointStop w + 1) := by
    have hn : ⌊x⌋₊ + 1 ≤ 2 ^ (Nat.log2 ⌊x⌋₊ + 1) := Nat.lt_log2_self
    exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hn)
  dsimp [x] at hx
  rw [packet9TorusSize, infraredScale, pow_zero, div_one, pow_succ] at hx
  rw [packet7InitialRadius, ← mul_div_assoc,
    div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ jointStop w)]
  calc
    w.L * (2 * w.D.shell.dStar.val / Real.sqrt (referenceLatticeOrientedMatrix w.D).det) =
      16 * ((w.L * w.D.shell.dStar.val / Real.sqrt (referenceLatticeOrientedMatrix w.D).det) / 8) := by
        ring
    _ < 16 * ((2 : ℝ) ^ jointStop w * 2) := mul_lt_mul_of_pos_left hx (by norm_num)
    _ = 32 * (2 : ℝ) ^ jointStop w := by ring

private theorem pi_div_le_adaptedNorm (w : Window) (n : ℤ × ℤ) :
    Real.pi / w.L ≤ planeNorm (adaptedMode w.L n) := by
  have hL := w.pos
  have hhalf : (1 / 2 : ℝ) ≤ |(n.1 : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 n.1 with h | h
    · have hn : (0 : ℝ) ≤ n.1 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hn : (n.1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_nonpos (by linarith)]
      linarith
  refine le_trans ?_ (abs_fst_le_planeNorm _)
  simp only [adaptedMode, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi / w.L)]
  calc
    Real.pi / w.L = (2 * Real.pi / w.L) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- The normalized absolute spectral mass of the joint last covariance is (O(L^{-1})).
The bounded mode count comes from the antiperiodic grid at the joint stop, and the
lower bound on the norm of a grid momentum controls the chiral denominator. -/
theorem packet9_jointLastCovariance_spectralMass_le (w : Window) (ω : ℤˣ) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    (w.L ^ 2)⁻¹ * (∑ n ∈ irModes c w.L,
      ‖(P.irCutoff c (jointStop w) (adaptedMode w.L n) : ℂ) /
        P.dispersion ω (P.modeMomentum w.L n)‖) ≤
      169 / (P.sqrtDisc * Real.pi * w.L) := by
  classical
  have hL : 0 < w.L := w.pos
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  have hc : 0 < c := by
    dsimp [c, packet7InitialRadius]
    exact div_pos (mul_pos (by norm_num) w.D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos w.D))
  let f (n : ℤ × ℤ) := ‖(P.irCutoff c (jointStop w) (adaptedMode w.L n) : ℂ) /
      P.dispersion ω (P.modeMomentum w.L n)‖
  let box := Finset.Icc (-6 : ℤ) 6 ×ˢ Finset.Icc (-6 : ℤ) 6
  have hcap (n : ℤ × ℤ) : f n ≤ w.L / (P.sqrtDisc * Real.pi) := by
    have hp := pi_div_le_adaptedNorm w n
    have hqp : 0 < planeNorm (adaptedMode w.L n) :=
      (div_pos Real.pi_pos hL).trans_le hp
    have hpos := P.sqrtDisc_pos
    have hχ : |P.irCutoff c (jointStop w) (adaptedMode w.L n)| ≤ 1 := by
      unfold irCutoff irProfile
      rw [abs_of_nonneg (P.chi.nonneg _)]
      exact P.chi.le_one _
    dsimp [f]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      show P.modeMomentum w.L n = P.chart (adaptedMode w.L n) from rfl,
      P.norm_dispersion_chart]
    calc
      _ ≤ 1 / (P.sqrtDisc * (Real.pi / w.L)) :=
        div_le_div₀ (by positivity) hχ (by positivity)
          (mul_le_mul_of_nonneg_left hp hpos.le)
      _ = _ := by field_simp
  have hbox (n : ℤ × ℤ) (hn : f n ≠ 0) : n ∈ box := by
    have hz : P.irCutoff c (jointStop w) (adaptedMode w.L n) ≠ 0 := by
      intro h
      exact hn (by simp [f, h])
    have hq := P.chi.lt_two_of_ne_zero hz
    change 2 * ((2 : ℝ) ^ jointStop w * planeNorm (adaptedMode w.L n)) / c < 2 at hq
    rw [div_lt_iff₀ hc] at hq
    have hpow : 0 < (2 : ℝ) ^ jointStop w := by positivity
    have ht : planeNorm (adaptedMode w.L n) < c / (2 : ℝ) ^ jointStop w :=
      (lt_div_iff₀ hpow).mpr (by linarith only [hq])
    have hr : w.L * planeNorm (adaptedMode w.L n) < 32 :=
      (mul_lt_mul_of_pos_left ht hL).trans (jointCutoffRadius_lt w)
    have hcoord (a : ℤ) (ha : (2 * Real.pi / w.L) * |(a : ℝ) + 1 / 2| ≤
        planeNorm (adaptedMode w.L n)) : a ∈ Finset.Icc (-6 : ℤ) 6 := by
      have hh := (mul_le_mul_of_nonneg_left ha hL.le).trans_lt hr
      have heq : w.L * ((2 * Real.pi / w.L) * |(a : ℝ) + 1 / 2|) =
          2 * Real.pi * |(a : ℝ) + 1 / 2| := by field_simp
      rw [heq] at hh
      have ha' : |(a : ℝ) + 1 / 2| < 6 := by
        nlinarith [Real.pi_gt_three, abs_nonneg ((a : ℝ) + 1 / 2)]
      have hlow : (-6 : ℤ) ≤ a := by
        by_contra! h
        have hh' : (a : ℝ) ≤ -7 := by exact_mod_cast Int.le_sub_one_of_lt h
        linarith [neg_abs_le ((a : ℝ) + 1 / 2)]
      have hhigh : a ≤ (6 : ℤ) := by
        by_contra! h
        have hh' : (7 : ℝ) ≤ a := by exact_mod_cast Int.add_one_le_of_lt h
        linarith [le_abs_self ((a : ℝ) + 1 / 2)]
      exact Finset.mem_Icc.mpr ⟨hlow, hhigh⟩
    have hfactor : 0 < 2 * Real.pi / w.L := by positivity
    apply Finset.mem_product.mpr
    exact ⟨hcoord n.1 (by simpa only [adaptedMode, abs_mul, abs_of_pos hfactor] using
      abs_fst_le_planeNorm (adaptedMode w.L n)),
      hcoord n.2 (by simpa only [adaptedMode, abs_mul, abs_of_pos hfactor] using
        abs_snd_le_planeNorm (adaptedMode w.L n))⟩
  have hsum : (∑ n ∈ irModes c w.L, f n) ≤ 169 * (w.L / (P.sqrtDisc * Real.pi)) := by
    calc
      _ = ∑ n ∈ (irModes c w.L).filter (fun n => f n ≠ 0), f n := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun n _ => by split <;> simp_all)
      _ ≤ ∑ n ∈ box, f n :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => hbox n (Finset.mem_filter.mp hn).2) (fun n _ _ => norm_nonneg _)
      _ ≤ ∑ _n ∈ box, w.L / (P.sqrtDisc * Real.pi) :=
        Finset.sum_le_sum (fun n _ => hcap n)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, show box.card = 169 by
          simp [box, Finset.card_product, Int.card_Icc]]
        norm_num
  change (w.L ^ 2)⁻¹ * (∑ n ∈ irModes c w.L, f n) ≤ 169 / (P.sqrtDisc * Real.pi * w.L)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  have hD := P.sqrtDisc_pos
  field_simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

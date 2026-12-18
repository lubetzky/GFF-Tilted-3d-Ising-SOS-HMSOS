-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeFieldScale
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Engineering dimensions of the terminal zero-source polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_norm_le_coordinateSum {d : ℕ} (X : Algebra d) :
    ‖X‖ ≤ ∑ A : Finset (Fin (2 * d)), ‖(monomialBasis d).coord A X‖ * ‖monomialBasis d A‖ := by
  let f (A : Finset (Fin (2 * d))) : Algebra d :=
    (monomialBasis d).coord A X • monomialBasis d A
  have hrepr : ∑ A, f A = X := (monomialBasis d).sum_repr X
  calc
    ‖X‖ = ‖∑ A, f A‖ := congrArg norm hrepr.symm
    _ ≤ ∑ A, ‖f A‖ := norm_sum_le _ _
    _ = _ := by simp only [f, norm_smul]

set_option backward.isDefEq.respectTransparency false in
/-- At a stopping scale with bounded `N*s`, the anchor volume and the
normalized Fourier fields turn the unmarked degree-`2m) row bound
into a uniform terminal norm bound (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The number of kept modes is bounded by `b`. The coordinate bound on
each slot counts their Fourier phases in the rescaled variables. -/
theorem lastMode_terminalReadout_le_of_anchoredRows
    (b : ℕ) (H lo hi L : ℝ) (hlo : 0 < lo) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (T : RGTorusShape) (s δ C : ℝ), rgTorusShapeNorm T ≤ H →
        lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
        0 ≤ δ → 0 ≤ C →
      ∀ (d : ℕ), d ≤ b →
      ∀ (I : Fin d → Type) [∀ k, Fintype (I k)]
        (K : ∀ k, I k → ℂ) (v : ∀ k, I k → Fin (2 * (k.val + 1)) → GeneratorSpace d),
      (∀ k i j, (∑ a, ‖v k i j a‖) ≤ L *
        Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)) →
      (∀ k, (∑ i, ‖K k i‖) ≤ (rgTorusVolume T : ℝ) * (C * δ) * s ^ (1 - (k.val : ℝ))) →
      ‖∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (v k i)‖ ≤ B * (C * δ) := by
  let M (d : ℕ) : ℝ := ∑ U : Finset (Fin (2 * d)), ‖monomialBasis d U‖
  let U (k : ℕ) : ℝ := (L ^ 2) ^ (k + 1) * (H ^ 2 / 2) ^ k *
    max (lo ^ (1 - (k : ℝ))) (hi ^ (1 - (k : ℝ)))
  have hM (d : ℕ) : 0 ≤ M d := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hU (k : ℕ) : 0 ≤ U k := by
    dsimp only [U]
    exact mul_nonneg (by positivity) ((Real.rpow_nonneg hlo.le _).trans (le_max_left _ _))
  refine ⟨(∑ d ∈ Finset.range (b + 1), M d) * (∑ k ∈ Finset.range b, U k),
    mul_nonneg (Finset.sum_nonneg fun _ _ => hM _)
      (Finset.sum_nonneg fun _ _ => hU _), ?_⟩
  intro T s δ C hshape hstop htop hδ hC d hd I _ K v hv hK
  let N : ℝ := T.scale
  let V : ℝ := rgTorusVolume T
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast T.scale.pos
  have hV : 0 < V := by dsimp only [V]; exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hNs : 0 < N * s := hlo.trans_le hstop
  have hs : 0 < s := pos_of_mul_pos_right hNs hN.le
  have hhi : 0 < hi := hNs.trans_le htop
  have hNV : N / V ≤ (H ^ 2 / 2) / N := by
    calc
      N / V = (N ^ 2 / V) / N := by field_simp
      _ ≤ (H ^ 2 / 2) / N :=
        div_le_div_of_nonneg_right (witnessLastMode_inverseVolume_le T H hshape) hN.le
  let E (k : Fin d) (i : I k) : Algebra d := ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (v k i)
  let a := L * Real.sqrt (N / V)
  have hword (k : Fin d) (i : I k) :
      ‖E k i‖ ≤ M d * a ^ (2 * (k.val + 1)) := by
    have hw := firstTreeExternalWord_product_bound (v k i) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ _ => 1) 1 (fun _ => by simp)
    simp only [mul_one, one_mul] at hw
    calc
      ‖E k i‖ ≤ ∑ A : Finset (Fin (2 * d)), ‖(monomialBasis d).coord A (E k i)‖ *
          ‖monomialBasis d A‖ := lastMode_norm_le_coordinateSum (E k i)
      _ ≤ M d * ∑ A : Finset (Fin (2 * d)), ‖(monomialBasis d).coord A (E k i)‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun A _ => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun U _ => norm_nonneg (monomialBasis d U))
              (Finset.mem_univ A)) (norm_nonneg _)
      _ ≤ M d * a ^ (2 * (k.val + 1)) := by
        apply mul_le_mul_of_nonneg_left (hw.trans _) (hM d)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          Finset.prod_le_prod₀ (s := Finset.univ)
            (fun j _ => Finset.sum_nonneg fun a _ => norm_nonneg (v k i j a))
            (fun j _ => hv k i j)
  have hdegree (k : Fin d) :
      (∑ i, ‖K k i • E k i‖) ≤ M d * U k.val * (C * δ) := by
    let e : ℝ := 1 - (k.val : ℝ)
    have hscale : (N * s) ^ e ≤ max (lo ^ e) (hi ^ e) := by
      rcases le_total 0 e with he | he
      · exact (Real.rpow_le_rpow hNs.le htop he).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hlo hstop he).trans (le_max_left _ _)
    have hea : a ^ (2 * (k.val + 1)) = (L ^ 2) ^ (k.val + 1) * (N / V) ^ (k.val + 1) := by
      rw [pow_mul, show a ^ 2 = L ^ 2 * (N / V) by
        simp only [a, mul_pow, Real.sq_sqrt (div_nonneg hN.le hV.le)], mul_pow]
    have hscale' : (N / V) ^ k.val * (N * s ^ e) ≤
        (H ^ 2 / 2) ^ k.val * (N * s) ^ e := by
      calc
        _ ≤ ((H ^ 2 / 2) / N) ^ k.val * (N * s ^ e) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (div_nonneg hN.le hV.le) hNV _) (by positivity)
        _ = _ := by
          rw [div_pow, Real.mul_rpow hN.le hs.le]
          have he : N ^ e = N / N ^ k.val := by
            rw [show e = 1 - (k.val : ℝ) from rfl, Real.rpow_sub hN,
              Real.rpow_one, Real.rpow_natCast]
          rw [he]
          ring
    calc
      _ ≤ (∑ i, ‖K k i‖) * (M d * a ^ (2 * (k.val + 1))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hword k i) (norm_nonneg _)
      _ ≤ (V * (C * δ) * s ^ e) * (M d * a ^ (2 * (k.val + 1))) :=
        mul_le_mul_of_nonneg_right (hK k) (by positivity)
      _ = M d * (L ^ 2) ^ (k.val + 1) * (C * δ) * ((N / V) ^ k.val * (N * s ^ e)) := by
        rw [hea, pow_succ (N / V)]
        field_simp
      _ ≤ M d * (L ^ 2) ^ (k.val + 1) * (C * δ) *
          ((H ^ 2 / 2) ^ k.val * max (lo ^ e) (hi ^ e)) :=
        mul_le_mul_of_nonneg_left (hscale'.trans
          (mul_le_mul_of_nonneg_left hscale (by positivity))) (by positivity)
      _ = M d * U k.val * (C * δ) := by dsimp only [U, e]; ring
  have hsum : (∑ k : Fin d, U k.val) ≤ ∑ k ∈ Finset.range b, U k := by
    rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) (fun k _ _ => hU k)
  have hdim : M d ≤ ∑ j ∈ Finset.range (b + 1), M j :=
    Finset.single_le_sum (fun j _ => hM j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  calc
    _ ≤ ∑ k : Fin d, ∑ i, ‖K k i • E k i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ M d * (∑ k : Fin d, U k.val) * (C * δ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => hdegree k
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hdim hsum (Finset.sum_nonneg fun k _ => hU k) (by positivity)) (by positivity)

end TiltedIsing.Impl.Transfer

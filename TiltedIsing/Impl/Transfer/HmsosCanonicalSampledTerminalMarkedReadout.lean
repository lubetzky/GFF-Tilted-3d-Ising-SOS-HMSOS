-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellNormalConvergence
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalTaylor
public import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import all TiltedIsing.Impl.Transfer.LastModeMovingTerminalReadout
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Fixed-source terminal masses in the bounded active mode chart -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The mass of a fixed-source incoming field row is summed over every
fermion position. In the active terminal chart each Fourier field is
bounded by a constant times (s^{1/2}), since (Ns) is bounded below
and the torus shapes are bounded. This cancels the external-degree
factor in the marked bound. The constant is fixed before the finite
coordinates and the source (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledTerminal_readout_le_of_fixedSourceRows
    (b : ℕ) (H lo L : ℝ) (hlo : 0 < lo) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (T : RGTorusShape) (s C : ℝ), rgTorusShapeNorm T ≤ H →
        lo ≤ (T.scale : ℝ) * s → 0 ≤ C →
      ∀ (d : ℕ), d ≤ b →
      ∀ (I : Fin d → Type) [∀ k, Fintype (I k)]
        (K : ∀ k, I k → ℂ) (v : ∀ k, I k → Fin (2 * (k.val + 1)) → GeneratorSpace d),
      (∀ k i j, (∑ a, ‖v k i j a‖) ≤ L *
        Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)) →
      (∀ k, (∑ i, ‖K k i‖) ≤ C * s ^ (1 / 2 - (k.val + 1 : ℝ))) →
      ‖∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (v k i)‖ ≤
        B * C * s ^ (1 / 2 : ℝ) := by
  let M (d : ℕ) : ℝ := ∑ U : Finset (Fin (2 * d)), ‖monomialBasis d U‖
  let a := L * Real.sqrt ((H ^ 2 / 2) / lo)
  have ha : 0 ≤ a := mul_nonneg hL (Real.sqrt_nonneg _)
  have hM (d : ℕ) : 0 ≤ M d := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let B := (∑ d ∈ Finset.range (b + 1), M d) *
    (∑ k ∈ Finset.range b, a ^ (2 * (k + 1)))
  have hB : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun d _ => hM d)
    (Finset.sum_nonneg fun k _ => pow_nonneg ha _)
  refine ⟨B, hB, ?_⟩
  intro T s C hshape hstop hC d hd I _ K v hv hK
  let N : ℝ := T.scale
  let V : ℝ := rgTorusVolume T
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast T.scale.pos
  have hV : 0 < V := by dsimp only [V]; exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hs : 0 < s := pos_of_mul_pos_right (hlo.trans_le hstop) hN.le
  have hNV : N / V ≤ ((H ^ 2 / 2) / lo) * s := by
    calc
      _ = (N ^ 2 / V) * N⁻¹ := by field_simp
      _ ≤ (H ^ 2 / 2) * (s / lo) := by
        have hscale : N⁻¹ ≤ s / lo := by
          apply (le_div_iff₀ hlo).mpr
          rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hN]
          simpa only [mul_comm] using hstop
        exact mul_le_mul (witnessLastMode_inverseVolume_le T H hshape) hscale
          (inv_nonneg.mpr hN.le) (by positivity)
      _ = _ := by ring
  have hv' (k : Fin d) (i : I k) (j : Fin (2 * (k.val + 1))) :
      (∑ l, ‖v k i j l‖) ≤ a * Real.sqrt s := by
    refine (hv k i j).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNV) hL).trans_eq ?_)
    rw [Real.sqrt_mul (div_nonneg (by positivity) hlo.le)]
    rw [mul_assoc]
  let E (k : Fin d) (i : I k) : Algebra d :=
    ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (v k i)
  have hword (k : Fin d) (i : I k) :
      ‖E k i‖ ≤ M d * (a * Real.sqrt s) ^ (2 * (k.val + 1)) := by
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
      _ ≤ M d * (a * Real.sqrt s) ^ (2 * (k.val + 1)) := by
        apply mul_le_mul_of_nonneg_left (hw.trans _) (hM d)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          Finset.prod_le_prod₀ (s := Finset.univ)
            (fun j _ => Finset.sum_nonneg fun l _ => norm_nonneg (v k i j l))
            (fun j _ => hv' k i j)
  have hdegree (k : Fin d) :
      (∑ i, ‖K k i • E k i‖) ≤ (M d * a ^ (2 * (k.val + 1))) * C * s ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (∑ i, ‖K k i‖) * (M d * (a * Real.sqrt s) ^ (2 * (k.val + 1))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hword k i) (norm_nonneg _)
      _ ≤ (C * s ^ (1 / 2 - (k.val + 1 : ℝ))) *
          (M d * (a * Real.sqrt s) ^ (2 * (k.val + 1))) :=
        mul_le_mul_of_nonneg_right (hK k) (by positivity)
      _ = _ := by
        have hw : (Real.sqrt s) ^ (2 * (k.val + 1)) = s ^ (k.val + 1) := by
          rw [pow_mul, Real.sq_sqrt hs.le]
        rw [mul_pow, hw, ← Real.rpow_natCast s (k.val + 1)]
        simp only [Nat.cast_add, Nat.cast_one]
        calc
          _ = (M d * a ^ (2 * (k.val + 1))) * C *
              (s ^ (1 / 2 - (k.val + 1 : ℝ)) * s ^ (k.val + 1 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hs, sub_add_cancel]
  have hsum : (∑ k : Fin d, a ^ (2 * (k.val + 1))) ≤
      ∑ k ∈ Finset.range b, a ^ (2 * (k + 1)) := by
    let U (k : ℕ) := a ^ (2 * (k + 1))
    change (∑ k : Fin d, U k.val) ≤ ∑ k ∈ Finset.range b, U k
    rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) (fun k _ _ => pow_nonneg ha _)
  have hdim : M d ≤ ∑ j ∈ Finset.range (b + 1), M j :=
    Finset.single_le_sum (fun j _ => hM j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  calc
    _ ≤ ∑ k : Fin d, ∑ i, ‖K k i • E k i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ (M d * (∑ k : Fin d, a ^ (2 * (k.val + 1)))) * C * s ^ (1 / 2 : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => hdegree k
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hdim hsum (Finset.sum_nonneg fun k _ => pow_nonneg ha _)
        (Finset.sum_nonneg fun j _ => hM j)) hC) (by positivity)

end TiltedIsing.Impl.Transfer

end

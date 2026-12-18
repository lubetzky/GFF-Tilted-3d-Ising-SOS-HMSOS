-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPositiveBasisControl
import Mathlib.Tactic

/-! # Separate coupling and source budgets in multilinear coordinates -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open scoped BigOperators

/-- The expansion in basis words controls the norm without charging the number of source
coordinates to the coupling slots. A word containing a source slot retains its weight. -/
theorem packet9UV_multilinear_norm_le_weightedBasisWords
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] {n : ℕ}
    (b : Module.Basis ι ℂ E) (p : E [×n]→L[ℂ] ℂ)
    (T : E →L[ℂ] E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hCoord : ∀ i x, ‖b.coord i (T x)‖ ≤ w i * ‖x‖) :
    ‖p.compContinuousLinearMap (fun _ => T)‖ ≤ ∑ i : Fin n → ι, ‖p (b ∘ i)‖ * ∏ j, w (i j) := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ => hw _))
  intro x
  change ‖p (fun j => T (x j))‖ ≤ _
  have hx : (fun j => T (x j)) = fun j => ∑ i, b.coord i (T (x j)) • b i := by
    funext j
    exact (b.sum_repr (T (x j))).symm
  have hExpand : p (fun j => T (x j)) = ∑ i : Fin n → ι, (∏ j, b.coord (i j) (T (x j))) * p (b ∘ i) := by
    conv_lhs => rw [hx]
    rw [show p (fun j => ∑ i, b.coord i (T (x j)) • b i) =
        p.toMultilinearMap (fun j => ∑ i, b.coord i (T (x j)) • b i) from rfl,
      p.toMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [p.toMultilinearMap.map_smul_univ]
      rfl
  rw [hExpand, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_prod]
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun (j : Fin n) _ =>
    norm_nonneg (b.coord (i j) (T (x j)))) fun j _ =>
    hCoord (i j) (x j)
  rw [Finset.prod_mul_distrib] at h
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)

/-- Scaling the finite source coordinates keeps the joint growth factor bounded by
two. For a centred scalar, the pure coupling word vanishes, leaving one additional
factor of the source scale in the operator norm. -/
theorem packet9UV_sourceScaled_jointBasis_bounds
    {m n : ℕ} (p : (ℂ × (Fin m → ℂ)) [×n]→L[ℂ] ℂ)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hWord : ∀ i : Fin n → Unit ⊕ Fin m, ‖p (packet9UV_jointBasis m ∘ i)‖ ≤ C) :
    let E := ℂ × (Fin m → ℂ)
    let T : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod
      (((δ/(m+1) : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ _)
    ‖p.compContinuousLinearMap (fun _ => T)‖ ≤ C * 2^n ∧
    (p (fun _ => ((1, 0) : E)) = 0 →
      ‖p.compContinuousLinearMap (fun _ => T)‖ ≤ δ * C * 2^n) := by
  classical
  intro E T
  let w (d : ℝ) : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ => 1) (fun _ => d/(m+1))
  have hw (d : ℝ) (hd : 0 ≤ d) (i : Unit ⊕ Fin m) : 0 ≤ w d i := by
    cases i with
    | inl i => exact zero_le_one
    | inr i => exact div_nonneg hd (by positivity)
  have hc (i : Unit ⊕ Fin m) (z : E) :
      ‖(packet9UV_jointBasis m).coord i (T z)‖ ≤ w δ i * ‖z‖ := by
    cases i with
    | inl i =>
        change ‖(packet9UV_jointBasis m).repr (T z) (.inl i)‖ ≤ _
        rw [packet9UV_jointBasis, Module.Basis.prod_repr_inl, Module.Basis.singleton_repr]
        change ‖z.1‖ ≤ 1 * ‖z‖
        simpa using norm_fst_le z
    | inr i =>
        change ‖(packet9UV_jointBasis m).repr (T z) (.inr i)‖ ≤ _
        rw [packet9UV_jointBasis, Module.Basis.prod_repr_inr, Pi.basisFun_repr]
        change ‖(((δ/(m+1) : ℝ) : ℂ) • z.2) i‖ ≤ (δ/(m+1)) * ‖z‖
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (by positivity)]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (norm_snd_le _))
          (by positivity)
  have hp := packet9UV_multilinear_norm_le_weightedBasisWords
    (packet9UV_jointBasis m) p T (w δ) (hw δ hδ) hc
  have hWeight (i : Unit ⊕ Fin m) : w δ i ≤ w 1 i := by
    cases i with
    | inl i => exact le_rfl
    | inr i => exact div_le_div_of_nonneg_right hδ₁ (by positivity)
  have hSum : (∑ i : Fin n → Unit ⊕ Fin m, ∏ j, w 1 (i j)) ≤ (2 : ℝ)^n := by
    rw [← Fintype.prod_sum]
    have h : (∑ i : Unit ⊕ Fin m, w 1 i) ≤ 2 := by
      rw [Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_one]
      have hden : (0 : ℝ) < m + 1 := by positivity
      rw [← mul_div_assoc]
      have hm : (m : ℝ) * 1 / (m + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
      calc
        _ ≤ (1 : ℝ) + 1 := by rw [one_mul]; exact add_le_add le_rfl hm
        _ = 2 := by norm_num
    rw [Fin.prod_const]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hw 1 zero_le_one i) h n
  constructor
  · refine hp.trans ?_
    calc
      _ ≤ ∑ i : Fin n → Unit ⊕ Fin m, C * ∏ j, w 1 (i j) :=
        Finset.sum_le_sum fun i _ => mul_le_mul (hWord i)
          (Finset.prod_le_prod₀ (fun j _ => hw δ hδ _) (fun j _ => hWeight (i j)))
          (Finset.prod_nonneg fun j _ => hw δ hδ _) hC
      _ ≤ C * 2^n := by rw [← Finset.mul_sum]; gcongr
  · intro hPure
    refine hp.trans ?_
    calc
      _ ≤ ∑ i : Fin n → Unit ⊕ Fin m, (δ*C) * ∏ j, w 1 (i j) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : ∀ j, i j = Sum.inl ()
        · have hb : packet9UV_jointBasis m ∘ i = fun _ => ((1, 0) : E) := by
            funext j
            simp [Function.comp_apply, hi j, packet9UV_jointBasis, Module.Basis.prod_apply]
          rw [hb, hPure, norm_zero, zero_mul]
          exact mul_nonneg (mul_nonneg hδ hC) (Finset.prod_nonneg fun j _ => hw 1 zero_le_one _)
        · obtain ⟨j, hj⟩ := not_forall.mp hi
          have hj' : w δ (i j) = δ * w 1 (i j) := by
            cases h : i j with
            | inl u => exact (hj (by simp [h])).elim
            | inr a => simp [w, div_eq_mul_inv]
          let U := Finset.univ.erase j
          have hProd : (∏ k, w δ (i k)) ≤ δ * ∏ k, w 1 (i k) := calc
            _ = (δ * w 1 (i j)) * ∏ k ∈ U, w δ (i k) := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hj']
            _ ≤ (δ * w 1 (i j)) * ∏ k ∈ U, w 1 (i k) :=
              mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
                (fun k _ => hw δ hδ _) (fun k _ => hWeight (i k)))
                (mul_nonneg hδ (hw 1 zero_le_one _))
            _ = _ := by
              rw [mul_assoc]
              exact congrArg (δ * ·)
                (Finset.mul_prod_erase Finset.univ (fun k => w 1 (i k)) (Finset.mem_univ j))
          exact (mul_le_mul (hWord i) hProd
            (Finset.prod_nonneg fun k _ => hw δ hδ _) hC).trans_eq (by ring)
      _ ≤ (δ*C) * 2^n := by rw [← Finset.mul_sum]; gcongr

end TiltedIsing.Impl.RG.Weak51

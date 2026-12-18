-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch
import Mathlib.Tactic

/-! # The small pressure cost of the absorbed covariance addition -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem vacuumPlanar_sqrt_sq_add_le (x t : ℝ) (hx : 1 ≤ x) (ht : 0 ≤ t) :
    Real.sqrt (x^2 + 2*t) ≤ x * Real.exp t := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨mul_nonneg (by linarith) (Real.exp_pos _).le, ?_⟩
  rw [mul_pow, ← Real.exp_nat_mul]
  have h₁ := Real.add_one_le_exp (2*t)
  norm_num only [Nat.cast_ofNat]
  have hx₂ : 1 ≤ x^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg x)
  nlinarith [mul_le_mul_of_nonneg_right hx₂ (show 0 ≤ 2*t by positivity)]

/-- The absorbed Fourier-mass addition costs at most exp(10mn)
over the usual interior and residual Gram budgets. The residual factor
is still paid only on the original exceptional slots. -/
theorem vacuumPlanarPatchGramCost_le_of_gram
    {ι : Type*} {C₀ : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C₀)
    (z : ι) (u m : ℝ) (hm : 0 ≤ m)
    (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    {n t : ℕ} (P : SelectedPatchSupport n t) :
    vacuumPlanarPatchGramCost (u := u) (M := m) P K.weights B ≤
      Real.exp ((u^2/2 + 10*m) * n) *
        (max 1 ((3*C₀.ordinaryMass)/u)) ^ Fintype.card P.dual.Residual := by
  classical
  let A := max 1 ((3*C₀.ordinaryMass)/u)
  let v := u^2 / 2 + m
  have hA : 0 ≤ A := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hwhite : Real.sqrt (1 + u^2 + 2*m) ≤ Real.exp v := by
    have h := vacuumPlanar_sqrt_sq_add_le 1 v le_rfl hv
    rw [one_pow, one_mul] at h
    convert h using 2 <;> dsimp [v] <;> ring
  have hblack (j : Fin n) :
      Real.sqrt ((max 1 ‖B (firstNodePatchForm P K.weights j)‖) ^ 2 + 18*m) ≤
        (if P.IsWhiteInterior j then 1 else A) * Real.exp (9*m) := by
    have h := vacuumPlanar_sqrt_sq_add_le
      (max 1 ‖B (firstNodePatchForm P K.weights j)‖) (9*m) (le_max_left _ _) (by positivity)
    rw [show 2 * (9*m) = 18*m by ring] at h
    apply h.trans (mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le)
    have hg := firstStepFamily_patchGram K z u W B hGram P j
    by_cases hj : P.IsWhiteInterior j
    · rw [if_pos hj] at hg ⊢
      exact max_le le_rfl hg
    · rw [if_neg hj] at hg ⊢
      exact max_le (le_max_left _ _) (hg.trans (le_max_right _ _))
  have hwhiteProd :
      (∏ _j : Fin n, Real.sqrt (1 + u^2 + 2*m)) ≤ ∏ _j : Fin n, Real.exp v := by
    exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => hwhite)
  have hblackProd :
      (∏ j : Fin n, Real.sqrt ((max 1 ‖B (firstNodePatchForm P K.weights j)‖) ^ 2 + 18*m)) ≤
        ∏ j : Fin n, (if P.IsWhiteInterior j then 1 else A) * Real.exp (9*m) := by
    exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun j _ => hblack j)
  unfold vacuumPlanarPatchGramCost
  apply (mul_le_mul hwhiteProd hblackProd (by positivity) (by positivity)).trans_eq
  have hres : (∏ j : Fin n, if P.IsWhiteInterior j then 1 else A) =
      A ^ Fintype.card P.dual.Residual := by
    let E := Finset.univ.filter (fun j => ¬ P.IsWhiteInterior j)
    have hm : (∏ j ∈ E, A) = ∏ j : Fin n, if P.IsWhiteInterior j then 1 else A := by
      unfold E
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : P.IsWhiteInterior j
      · simp only [hj, not_true_eq_false, ite_false, ite_true]
      · simp only [hj, not_false_eq_true, ite_true, ite_false]
    rw [← hm, Finset.prod_const]
    congr 1
    unfold E
    simp only [SelectedPatchSupport.Residual, SelectedPatchSupport.IsWhiteInterior, Fintype.card_subtype]
    congr 1
  rw [Finset.prod_mul_distrib, hres, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  calc
    _ = (Real.exp v ^ n * Real.exp (9*m) ^ n) * A ^ Fintype.card P.dual.Residual := by ac_rfl
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      dsimp [v]
      ring

/-- A factor 1+n for the complete relative-image sum costs a fixed
constant and an arbitrarily small exponential size margin. -/
theorem vacuumPlanar_edgeCount_le_exp (η : ℝ) (hη : 0 < η) (n : ℕ) :
    (1 + (n : ℝ)) ≤ (1 + η⁻¹) * Real.exp (η * n) := by
  have h₁ := Real.add_one_le_exp (η * n)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h₂ : (n : ℝ) ≤ η⁻¹ * Real.exp (η * n) := by
    apply (le_inv_mul_iff₀ hη).mpr
    linarith
  have h₃ : 1 ≤ Real.exp (η * n) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hη.le hn)
  rw [add_mul, one_mul]
  exact add_le_add h₃ h₂

/-- The selected image reserve can be absorbed in the fat pressure
exponent at the existing eventual lower bound on fat size. -/
theorem vacuumPlanar_fatActivity_edgeCount_le_of_pressure
    (p : ℝ) (hp : 0 < p) (n : ℕ) (activity : ℝ)
    (hactivity : activity ≤ Real.exp (-(p/2) * n))
    (hn : Real.log (1 + (p/8)⁻¹) ≤ (p/8) * n) :
    activity * (1 + (n : ℝ)) ≤ Real.exp (-(p/4) * n) := by
  let η := p/8
  have hη : 0 < η := by dsimp [η]; positivity
  have hlog : 0 < 1 + η⁻¹ := by positivity
  have hl : 1 + η⁻¹ ≤ Real.exp (η * n) := by
    rw [← Real.exp_log hlog]
    exact Real.exp_le_exp.mpr hn
  calc
    _ ≤ Real.exp (-(p/2) * n) * (1 + (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hactivity (by positivity)
    _ ≤ Real.exp (-(p/2) * n) * ((1 + η⁻¹) * Real.exp (η * n)) :=
      mul_le_mul_of_nonneg_left (vacuumPlanar_edgeCount_le_exp η hη n) (Real.exp_pos _).le
    _ ≤ Real.exp (-(p/2) * n) * (Real.exp (η*n) * Real.exp (η*n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [η]; ring

/-- The polynomial image reserve spends just a fixed factor in the
thin activity's per-vertex constant. -/
theorem vacuumPlanar_thinActivity_edgeCount_le (rate : ℝ) (hrate : 0 ≤ rate)
    (n : ℕ) : rate^(2*n) * (1 + (n : ℝ)) ≤ (2*rate)^(2*n) := by
  have htwo (k : ℕ) : (1 + (k : ℝ)) ≤ (2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      linarith
  have hreserve : 1 + (n : ℝ) ≤ (2 : ℝ)^(2*n) :=
    (htwo n).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [mul_pow, mul_comm ((2 : ℝ)^(2*n))]
  exact mul_le_mul_of_nonneg_left hreserve (pow_nonneg hrate _)

/-- A positive lower bound on the selected determinant and a count of
the exceptional slots give the fat activity with the full absorption
cost. The pressure margin may be taken uniformly below the pressure
of the selected weight. -/
theorem vacuumPlanar_fatActivity_le_of_packing
    (n r : ℕ) (coeff det cost p P η ε v A : ℝ)
    (hc : 0 ≤ coeff) (hA : 1 ≤ A)
    (hcoeff : coeff ≤ Real.exp (2*ε*n))
    (hdet : Real.exp ((P-η)*n) ≤ det)
    (hcost : cost ≤ Real.exp (v*n) * A^r)
    (hr : (r : ℝ) ≤ η * n)
    (hmargin : 2*ε - (P-η) + v + η*Real.log A ≤ -p/2) :
    coeff / det * cost ≤ Real.exp (-(p/2)*n) := by
  have hd := (Real.exp_pos _).trans_le hdet
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA
  have hc' : coeff / det ≤ Real.exp (2*ε*n) / Real.exp ((P-η)*n) :=
    (div_le_div_of_nonneg_right hcoeff hd.le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hdet)
  have hpow : A^r ≤ Real.exp ((η*n)*Real.log A) := by
    rw [← Real.exp_log (zero_lt_one.trans_le hA), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [Real.log_exp]
    exact mul_le_mul_of_nonneg_right hr hlog
  calc
    _ ≤ (coeff / det) * (Real.exp (v*n) * A^r) :=
      mul_le_mul_of_nonneg_left hcost (div_nonneg hc hd.le)
    _ ≤ (Real.exp (2*ε*n) / Real.exp ((P-η)*n)) *
        (Real.exp (v*n) * Real.exp ((η*n)*Real.log A)) :=
      mul_le_mul hc' (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg n)]

end TiltedIsing.Impl.RG.Packet3


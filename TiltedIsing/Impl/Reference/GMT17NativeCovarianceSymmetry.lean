-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKineticTranslation
import Mathlib.Tactic

/-! # Exact symmetries of the antiperiodic Majorana covariance

The half-shifted grid is preserved by inversion. The dressed cutoff is
even and the Dirac sine denominator is odd, giving the alternating
two-point form needed by the signed Wick expectation. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

private theorem torusTopFactor_neg (x : ℝ) : torusTopFactor (-x) = torusTopFactor x := by
  unfold torusTopFactor
  calc
    _ = ∑' k : ℤ, topFactor (-x + 2 * Real.pi * ((-k : ℤ) : ℝ)) :=
      ((Equiv.neg ℤ).tsum_eq _).symm
    _ = _ := by
      congr with k
      rw [show -x + 2 * Real.pi * ((-k : ℤ) : ℝ) =
        -(x + 2 * Real.pi * (k : ℝ)) by push_cast; ring, topFactor_even]

private theorem torusInner_neg (j : ℕ) (p : ℝ × ℝ) :
    torusInner j (-p) = torusInner j p := by
  unfold torusInner
  calc
    _ = ∑' k : Position, GMT17NativeShell.cutoff j (-p + momentumShift (-k)) :=
      ((Equiv.neg Position).tsum_eq _).symm
    _ = _ := by
      congr with k
      have h : -p + momentumShift (-k) = -(p + momentumShift k) := by
        apply Prod.ext <;> simp [momentumShift, add_comm]
      rw [h]
      simp only [GMT17NativeShell.cutoff, TiltedIsing.Impl.RG.momentumNorm,
        Prod.fst_neg, Prod.snd_neg, neg_sq]

theorem cutoff_neg (j : ℕ) (p : ℝ × ℝ) : cutoff j (-p) = cutoff j p := by
  cases j with
  | zero => simp only [cutoff, torusTop, Prod.fst_neg, Prod.snd_neg, torusTopFactor_neg]
  | succ j => exact torusInner_neg _ _

/-- The massless shell multiplier in (6.43) is odd for every dressing ratio. -/
theorem covarianceMultiplier_neg (j : ℕ) (z : ℂ) (γ : Fin 4) (p : ℝ × ℝ) :
    covarianceMultiplier j z γ (-p) = -covarianceMultiplier j z γ p := by
  have hd : GMT17NativeShell.dirac (plusChirality γ) (GMT17NativeShell.sineMomentum (-p)) =
      -GMT17NativeShell.dirac (plusChirality γ) (GMT17NativeShell.sineMomentum p) := by
    cases plusChirality γ <;> apply Complex.ext <;>
      simp [GMT17NativeShell.dirac, GMT17NativeShell.sineMomentum]
  simp only [covarianceMultiplier, dressedShell, shell, cutoff_neg, hd, mul_neg, div_neg]

private def reflectModeAxis (L : ℕ) : Equiv.Perm (ZMod L) where
  toFun a := -1 - a
  invFun a := -1 - a
  left_inv a := by simp
  right_inv a := by simp

private theorem reflectModeAxis_val (L : ℕ) [NeZero L] (a : ZMod L) :
    (reflectModeAxis L a).val = L - 1 - a.val := by
  have hL : 0 < L := NeZero.pos L
  have ha : a.val < L := ZMod.val_lt a
  change (-1 - a : ZMod L).val = _
  rw [ZMod.val_sub]
  · cases L with
    | zero => omega
    | succ L => simp [ZMod.val_neg_one]
  · cases L with
    | zero => omega
    | succ L => rw [ZMod.val_neg_one]; omega

/-- Reversal of both half-shifted momentum coordinates in the centered cell. -/
def reflectMode (n : ℕ) : Equiv.Perm (Site n) :=
  (reflectModeAxis (side n)).prodCongr (reflectModeAxis (side n))

private theorem centeredAxis_reflect (n : ℕ) (a : ZMod (side n)) :
    2 * Real.pi / side n * ((reflectModeAxis (side n) a).val + 1 / 2 : ℝ) - Real.pi =
      -(2 * Real.pi / side n * (a.val + 1 / 2 : ℝ) - Real.pi) := by
  have ha : ((reflectModeAxis (side n) a).val : ℝ) = side n - 1 - (a.val : ℝ) := by
    have hb := ZMod.val_lt a
    rw [reflectModeAxis_val, Nat.cast_sub (by omega), Nat.cast_sub (by
      exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne (side n)))]
    norm_num
  have hL : (side n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (side n)
  rw [ha]
  field_simp
  ring

theorem finiteModeMomentum_reflect (n : ℕ) (a : Site n) :
    finiteModeMomentum (reflectMode n a) = -finiteModeMomentum a :=
  Prod.ext (centeredAxis_reflect n a.1) (centeredAxis_reflect n a.2)

private theorem positionCharacter_neg_both (p : ℝ × ℝ) (x : Position) :
    positionCharacter (-p) (-x) = positionCharacter p x := by
  simp [positionCharacter]

/-- The actual site covariance of (6.43) is skew at each finite regulator. -/
theorem finiteCovariance_skew (n j : ℕ) (z : ℂ) (a b : Leg) :
    finiteCovariance n j z b a = -finiteCovariance n j z a b := by
  by_cases hab : a.2 = b.2
  · simp only [finiteCovariance, ite_eq_left hab.symm, ite_eq_left hab]
    rw [← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (reflectMode n) _ _ ?_
    intro k
    rw [finiteModeMomentum_reflect, covarianceMultiplier_neg, mul_neg, neg_neg, ← hab]
    rw [← neg_sub, positionCharacter_neg_both, neg_neg]
  · rw [finiteCovariance, finiteCovariance, ite_eq_right (Ne.symm hab), ite_eq_right hab, neg_zero]

/-- Reflection across the horizontal axis, used in (B.1) and (B.3). -/
@[expose] def reflectY {A : Type*} [Neg A] (x : A × A) : A × A := (x.1, -x.2)

private def reflectYMode (n : ℕ) : Equiv.Perm (Site n) :=
  (Equiv.refl _).prodCongr (reflectModeAxis (side n))

private theorem finiteModeMomentum_reflectY (n : ℕ) (a : Site n) :
    finiteModeMomentum (reflectYMode n a) = reflectY (finiteModeMomentum a) :=
  Prod.ext rfl (centeredAxis_reflect n a.2)

theorem cutoff_reflectY (j : ℕ) (p : ℝ × ℝ) : cutoff j (reflectY p) = cutoff j p := by
  cases j with
  | zero => simp only [cutoff, torusTop, reflectY, torusTopFactor_neg]
  | succ j =>
    unfold cutoff torusInner
    let e : Position ≃ Position := (Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)
    calc
      _ = ∑' k : Position, GMT17NativeShell.cutoff (j + 1)
          (reflectY p + momentumShift (e k)) := (e.tsum_eq _).symm
      _ = _ := by
        congr with k
        have h : reflectY p + momentumShift (e k) = reflectY (p + momentumShift k) := by
          apply Prod.ext
          · rfl
          · simp [e, reflectY, momentumShift, add_comm]
        rw [h]
        simp only [GMT17NativeShell.cutoff, TiltedIsing.Impl.RG.momentumNorm, reflectY, neg_sq]

private theorem positionCharacter_reflectY (p : ℝ × ℝ) (x : Position) :
    positionCharacter p (reflectY x) = positionCharacter (reflectY p) x := by
  simp [positionCharacter, reflectY]

private theorem reflectY_sub (x y : Position) : reflectY x - reflectY y = reflectY (x - y) := by
  apply Prod.ext <;> simp [reflectY, sub_eq_add_neg, add_comm]

/-- Flavor permutation of the two identical Majorana blocks in (B.2). -/
@[expose] def interchangeBlocks : Equiv.Perm (Fin 4) where
  toFun a := a + 2
  invFun a := a + 2
  left_inv a := by fin_cases a <;> decide
  right_inv a := by fin_cases a <;> decide

/-- The color permutation of (B.3), exchanging the two chiralities in each block. -/
@[expose] def interchangeChiralities : Equiv.Perm (Fin 4) where
  toFun a := ![1, 0, 3, 2] a
  invFun a := ![1, 0, 3, 2] a
  left_inv a := by fin_cases a <;> decide
  right_inv a := by fin_cases a <;> decide

private theorem plusChirality_interchangeBlocks (γ : Fin 4) :
    plusChirality (interchangeBlocks γ) = plusChirality γ := by fin_cases γ <;> decide

private theorem plusChirality_interchangeChiralities (γ : Fin 4) :
    plusChirality (interchangeChiralities γ) = !(plusChirality γ) := by fin_cases γ <;> decide

/-- The (B.2) color exchange preserves both diagonal blocks of the actual
finite covariance. Each nonzero pair sees a square of its field sign. -/
theorem finiteCovariance_interchangeBlocks (n j : ℕ) (z : ℂ) (a b : Leg) :
    finiteCovariance n j z (a.1, interchangeBlocks a.2) (b.1, interchangeBlocks b.2) =
      finiteCovariance n j z a b := by
  simp only [finiteCovariance, Equiv.apply_eq_iff_eq, covarianceMultiplier,
    plusChirality_interchangeBlocks]

private theorem covarianceMultiplier_interchangeChiralities (j : ℕ) (z : ℂ)
    (γ : Fin 4) (p : ℝ × ℝ) :
    covarianceMultiplier j z (interchangeChiralities γ) p =
      covarianceMultiplier j z γ (reflectY p) := by
  have hd : GMT17NativeShell.dirac (!(plusChirality γ)) (GMT17NativeShell.sineMomentum p) =
      GMT17NativeShell.dirac (plusChirality γ) (GMT17NativeShell.sineMomentum (reflectY p)) := by
    cases plusChirality γ <;> apply Complex.ext <;>
      simp [GMT17NativeShell.dirac, GMT17NativeShell.sineMomentum, reflectY]
  simp only [covarianceMultiplier, dressedShell, shell, cutoff_reflectY,
    plusChirality_interchangeChiralities, hd]

/-- The reflected covariance of (B.3). The chirality flip cancels the
reflection in the second component of the sine Dirac denominator. -/
theorem finiteCovariance_interchangeChiralities_reflectY (n j : ℕ) (z : ℂ) (a b : Leg) :
    finiteCovariance n j z (reflectY a.1, interchangeChiralities a.2)
        (reflectY b.1, interchangeChiralities b.2) =
      finiteCovariance n j z a b := by
  simp only [finiteCovariance, Equiv.apply_eq_iff_eq]
  split_ifs <;> try rfl
  congr 1
  refine Fintype.sum_equiv (reflectYMode n) _ _ ?_
  intro k
  rw [finiteModeMomentum_reflectY, covarianceMultiplier_interchangeChiralities,
    reflectY_sub, positionCharacter_reflectY]
  rfl

private theorem positionCharacter_star (p : ℝ × ℝ) (x : Position) :
    star (positionCharacter p x) = positionCharacter (-p) x := by
  unfold positionCharacter
  rw [show star (Complex.exp _) = Complex.exp (star _) from (Complex.exp_conj _).symm]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem star_complex_ofReal (x : ℝ) : star (x : ℂ) = (x : ℂ) :=
  Complex.conj_ofReal x

private theorem covarianceMultiplier_reflectX_star (j : ℕ) (z : ℂ) (γ : Fin 4)
    (p : ℝ × ℝ) :
    covarianceMultiplier j z γ (-(reflectY p)) = star (covarianceMultiplier j (star z) γ p) := by
  have hd : GMT17NativeShell.dirac (plusChirality γ)
        (GMT17NativeShell.sineMomentum (-(reflectY p))) =
      star (GMT17NativeShell.dirac (plusChirality γ) (GMT17NativeShell.sineMomentum p)) := by
    cases plusChirality γ <;> apply Complex.ext <;>
      simp [GMT17NativeShell.dirac, GMT17NativeShell.sineMomentum, reflectY, Complex.star_def]
  simp only [covarianceMultiplier, dressedShell, shell, cutoff_neg, cutoff_reflectY, hd,
    star_div₀, star_mul, star_add, star_star, star_one, star_ofNat, star_complex_ofReal]
  ring

/-- The covariance transforms under the conjugation and horizontal
reflection in (B.1), with the ratio conjugated together with the action. -/
theorem finiteCovariance_reflectY_star (n j : ℕ) (z : ℂ) (a b : Leg) :
    finiteCovariance n j z (reflectY a.1, a.2) (reflectY b.1, b.2) =
      star (finiteCovariance n j (star z) a b) := by
  simp only [finiteCovariance]
  split_ifs
  · rw [star_mul, star_inv₀, star_pow, star_natCast, star_sum]
    rw [mul_comm]
    congr 1
    refine Fintype.sum_equiv ((reflectYMode n).trans (reflectMode n)) _ _ ?_
    intro k
    simp only [Equiv.trans_apply, finiteModeMomentum_reflect, finiteModeMomentum_reflectY,
      reflectY_sub, positionCharacter_reflectY, star_mul, positionCharacter_star, neg_neg]
    rw [covarianceMultiplier_reflectX_star, star_star, star_star, mul_comm]
    congr 2
  · rw [star_zero]

theorem cutoff_swap (j : ℕ) (p : ℝ × ℝ) : cutoff j p.swap = cutoff j p := by
  cases j with
  | zero => simp [cutoff, torusTop, Prod.swap, mul_comm]
  | succ j =>
    unfold cutoff torusInner
    let e := Equiv.prodComm ℤ ℤ
    calc
      _ = ∑' k : Position, GMT17NativeShell.cutoff (j + 1)
          (p.swap + momentumShift (e k)) := (e.tsum_eq _).symm
      _ = _ := by
        congr with k
        have h : p.swap + momentumShift (e k) = (p + momentumShift k).swap := by
          apply Prod.ext <;> rfl
        rw [h]
        simp [GMT17NativeShell.cutoff, TiltedIsing.Impl.RG.momentumNorm, Prod.swap, add_comm]

/-- The color permutation of the diagonal reflection in (B.4). -/
@[expose] def interchangeDiagonal : Equiv.Perm (Fin 4) := Equiv.swap 1 3

private theorem plusChirality_interchangeDiagonal (γ : Fin 4) :
    plusChirality (interchangeDiagonal γ) = plusChirality γ := by fin_cases γ <;> decide

/-- The square of the field multiplier in (B.4), equal to i or −i. -/
@[expose] def diagonalPairFactor (γ : Fin 4) : ℂ :=
  if plusChirality γ then Complex.I else -Complex.I

private theorem dressedShell_diagonal_star (j : ℕ) (z : ℂ) (p : ℝ × ℝ) :
    star (dressedShell j (star z) (-p.swap)) = dressedShell j z p := by
  unfold dressedShell
  simp only [star_div₀, star_mul, star_add, star_one, star_star, star_complex_ofReal,
    shell, cutoff_neg, cutoff_swap, mul_comm]

private theorem covarianceMultiplier_diagonal_star (j : ℕ) (z : ℂ) (γ : Fin 4)
    (p : ℝ × ℝ) :
    diagonalPairFactor γ * covarianceMultiplier j z (interchangeDiagonal γ) p =
      star (covarianceMultiplier j (star z) γ (-p.swap)) := by
  let D := GMT17NativeShell.dirac (plusChirality γ) (GMT17NativeShell.sineMomentum p)
  let s := diagonalPairFactor γ
  have hd : star (GMT17NativeShell.dirac (plusChirality γ)
        (GMT17NativeShell.sineMomentum (-p.swap))) = -(s * D) := by
    dsimp only [D, s, diagonalPairFactor]
    cases plusChirality γ <;> apply Complex.ext <;>
      simp [GMT17NativeShell.dirac, GMT17NativeShell.sineMomentum, Prod.swap,
        Complex.star_def, Complex.mul_re, Complex.mul_im]
  have hs : s ≠ 0 := by
    dsimp only [s, diagonalPairFactor]
    split_ifs <;> simp [Complex.I_ne_zero]
  have hss : s * s = -1 := by
    dsimp only [s, diagonalPairFactor]
    split_ifs <;> simp [Complex.I_mul_I]
  simp only [covarianceMultiplier, plusChirality_interchangeDiagonal, star_div₀, star_mul,
    star_ofNat, dressedShell_diagonal_star, hd]
  change s * (dressedShell j z p / (2 * D)) = dressedShell j z p / (-(s * D) * 2)
  have ht : s * (-(s * D) * 2) = 2 * D := by
    calc
      _ = -(s * s) * D * 2 := by ring
      _ = _ := by rw [hss]; ring
  rw [← ht, ← mul_div_assoc, mul_div_mul_left _ _ hs]

private theorem positionCharacter_swap (p : ℝ × ℝ) (x : Position) :
    positionCharacter p x.swap = positionCharacter p.swap x := by
  unfold positionCharacter
  congr 1
  simp [Prod.swap, add_comm]

/-- The diagonal reflection and conjugation of (B.4) on the finite
covariance. The field multipliers occur through their square on the
nonzero diagonal pairs. -/
theorem finiteCovariance_diagonal_star (n j : ℕ) (z : ℂ) (a b : Leg) :
    diagonalPairFactor a.2 *
      finiteCovariance n j z (a.1.swap, interchangeDiagonal a.2) (b.1.swap, interchangeDiagonal b.2) =
      star (finiteCovariance n j (star z) a b) := by
  simp only [finiteCovariance, Equiv.apply_eq_iff_eq]
  split_ifs
  · rw [star_mul, star_inv₀, star_pow, star_natCast, star_sum]
    let S : Site n ≃ Site n := (Equiv.prodComm _ _).trans (reflectMode n)
    have hp (k : Site n) :
        finiteModeMomentum (S k) = -(finiteModeMomentum k).swap :=
      finiteModeMomentum_reflect n k.swap
    have hswap : a.1.swap - b.1.swap = (a.1 - b.1).swap := rfl
    rw [← mul_assoc, mul_comm (diagonalPairFactor a.2), mul_assoc, Finset.mul_sum,
      mul_comm (((side n : ℂ) ^ 2)⁻¹)]
    congr 1
    refine Fintype.sum_equiv S _ _ ?_
    intro k
    rw [hp, star_mul, positionCharacter_star, neg_neg, hswap, positionCharacter_swap]
    rw [← covarianceMultiplier_diagonal_star]
    have hc : (-finiteModeMomentum k).swap = -(finiteModeMomentum k).swap := rfl
    rw [hc]
    ring
  · simp

end TiltedIsing.Impl.Reference.GMT17Native

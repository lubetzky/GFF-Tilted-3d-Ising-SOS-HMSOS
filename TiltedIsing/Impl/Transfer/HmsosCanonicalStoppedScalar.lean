-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
public import TiltedIsing.Impl.RG.DefsAnalytic
public import TiltedIsing.Impl.RG.Elementary

/-! # Source-only scalar comparison on a prescribed stopping scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem infraredScale_eq_mul_dyadicScale (D : InfraredShellData) (j : ℕ) :
    infraredScale D j = D.dStar.val * dyadicScale j := by
  rw [infraredScale, dyadicScale_eq_rpow, Real.rpow_neg zero_le_two, Real.rpow_natCast,
    div_eq_mul_inv]

private theorem dyadicWeight_half_eq (j : ℕ) :
    dyadicWeight (1 / 2) j = dyadicScale j ^ (1 / 2 : ℝ) := by
  rw [dyadicWeight_eq_rpow, dyadicScale_eq_rpow, ← Real.rpow_mul zero_le_two]
  congr 1
  ring

private theorem dyadicSourceTerm_summable {c : ℝ} (hc : 0 ≤ c) (R : ℝ) :
    Summable (fun j => dyadicSourceTerm (1 / 2) c R j) := by
  have hratio : Real.exp (-(1 / 2) * Real.log 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))
  apply (summable_geometric_of_lt_one (Real.exp_pos _).le hratio).of_nonneg_of_le
    (fun j => by unfold dyadicSourceTerm dyadicWeight; positivity)
  intro j
  have hw : dyadicWeight (1 / 2) j = Real.exp (-(1 / 2) * Real.log 2) ^ j := by
    rw [← Real.exp_nat_mul]
    unfold dyadicWeight
    congr 1
    ring
  rw [dyadicSourceTerm, ← hw]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (dyadicScale j * R)]))

/-- Summing the winding-marked scalar differences and the omitted bulk
tail gives the stopped scalar error, uniformly in the actual dyadic
stop. eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. The upper stop bound alone
suffices for the tail, and the ultraviolet and last integrations are
included separately. -/
theorem hmsosStoppedScalar_sub_le_of_shells (d h c : ℝ)
    (hd : 0 < d) (hh : 0 < h) (hc : 0 < c) :
    ∃ L > 0, ∀ (D : InfraredShellData) (N : ℝ) (J : ℕ),
      d ≤ D.dStar.val → 0 < N → N * infraredScale D J ≤ h →
      ∀ {E : Finset CoefficientRgEdge} (B : CoefficientRgFiniteSourceFunctional E)
        (A : CoefficientRgFiniteSource E), ‖A‖ ≤ B.smallerRadius →
      ∀ (U V : ℂ) (W : ℕ → ℂ) (M : ℝ), 0 ≤ M → B.tailConstant ≤ M →
        ‖U - B.ultraviolet A‖ ≤ M * N ^ (-(1 / 2) : ℝ) →
        ‖V‖ ≤ M * N ^ (-(1 / 2) : ℝ) →
        (∀ j < J, ‖W j - B.scaleTerm j A‖ ≤ M * dyadicSourceTerm (1 / 2) c
          (N * D.dStar.val) j) →
        ‖U + (∑ j ∈ Finset.range J, W j) + V - B.limit A‖ ≤
          M * L * N ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC⟩ := eq_dyadic_source_sum (1 / 2) c (by norm_num) hc
  let L := 2 + max C 0 * d ^ (-(1 / 2) : ℝ) + (h / d) ^ (1 / 2 : ℝ)
  have hC₀ : 0 ≤ max C 0 := le_max_right _ _
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro D N J hdD hN hstop E B A hA U V W M hM htail hU hV hW
  let x := N ^ (-(1 / 2) : ℝ)
  have hND : 0 ≤ N * D.dStar.val := mul_nonneg hN.le D.dStar.property.le
  have hpoly : polyDecay (1 / 2) (N * D.dStar.val) ≤ d ^ (-(1 / 2) : ℝ) * x := by
    dsimp only [x]
    rw [polyDecay_eq_rpow _ _ hND, ← Real.mul_rpow hd.le hN.le]
    apply Real.rpow_le_rpow_of_nonpos (mul_pos hd hN) _ (by norm_num)
    rw [mul_comm d N]
    exact (mul_le_mul_of_nonneg_left hdD hN.le).trans (le_add_of_nonneg_left zero_le_one)
  have hprefix : ‖∑ j ∈ Finset.range J, (W j - B.scaleTerm j A)‖ ≤
      M * (max C 0 * d ^ (-(1 / 2) : ℝ)) * x := by
    have hs := dyadicSourceTerm_summable hc.le (N * D.dStar.val)
    have hnn (j : ℕ) : 0 ≤ dyadicSourceTerm (1 / 2) c (N * D.dStar.val) j := by
      unfold dyadicSourceTerm dyadicWeight
      positivity
    have hp : 0 ≤ polyDecay (1 / 2) (N * D.dStar.val) := (Real.exp_pos _).le
    calc
      _ ≤ ∑ j ∈ Finset.range J, ‖W j - B.scaleTerm j A‖ := norm_sum_le _ _
      _ ≤ M * ∑ j ∈ Finset.range J, dyadicSourceTerm (1 / 2) c (N * D.dStar.val) j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => hW j (Finset.mem_range.mp hj)
      _ ≤ M * (C * polyDecay (1 / 2) (N * D.dStar.val)) :=
        mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun j _ => hnn j)).trans
          (hC _ hND)) hM
      _ ≤ M * (max C 0 * d ^ (-(1 / 2) : ℝ)) * x := by
        rw [mul_assoc M, mul_assoc (max C 0)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) hpoly hp hC₀) hM
  have hds : 0 ≤ dyadicScale J := (Real.exp_pos _).le
  have htailScale : (2 : ℝ) ^ (-(3 : ℝ) * (J : ℝ) / 4) ≤
      (h / d) ^ (1 / 2 : ℝ) * x := by
    calc
      _ ≤ (2 : ℝ) ^ (-((1 / 2 : ℝ) * (J : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
        linarith
      _ = dyadicScale J ^ (1 / 2 : ℝ) := by rw [← dyadicWeight_eq_rpow, dyadicWeight_half_eq]
      _ ≤ ((h / d) * N⁻¹) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow hds _ (by norm_num)
        rw [← div_eq_mul_inv, le_div_iff₀ hN, le_div_iff₀ hd]
        rw [infraredScale_eq_mul_dyadicScale] at hstop
        calc
          _ = N * (d * dyadicScale J) := by ring
          _ ≤ N * (D.dStar.val * dyadicScale J) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdD hds) hN.le
          _ ≤ h := hstop
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hN.le,
          ← Real.rpow_neg hN.le]
  let T := coefficientRgSourceTruncation E B.ultraviolet B.scaleTerm J A
  have htail' : ‖B.limit A - T‖ ≤ M * (h / d) ^ (1 / 2 : ℝ) * x := by
    rw [mul_assoc]
    exact (B.infrared_tail A hA J).trans (mul_le_mul htail htailScale (by positivity) hM)
  have heq : U + (∑ j ∈ Finset.range J, W j) + V - B.limit A =
      ((U - B.ultraviolet A) + (∑ j ∈ Finset.range J, (W j - B.scaleTerm j A))) +
        V - (B.limit A - T) := by
    rw [Finset.sum_sub_distrib]
    dsimp [T, coefficientRgSourceTruncation]
    ring
  rw [heq]
  calc
    _ ≤ (‖U - B.ultraviolet A‖ + ‖∑ j ∈ Finset.range J, (W j - B.scaleTerm j A)‖) +
        ‖V‖ + ‖B.limit A - T‖ :=
      (norm_sub_le _ _).trans (add_le_add_left
        ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ (M * x + M * (max C 0 * d ^ (-(1 / 2) : ℝ)) * x) + M * x +
        M * (h / d) ^ (1 / 2 : ℝ) * x :=
      add_le_add (add_le_add (add_le_add hU hprefix) hV) htail'
    _ = _ := by dsimp [L, x]; ring

end TiltedIsing.Impl.Transfer

end

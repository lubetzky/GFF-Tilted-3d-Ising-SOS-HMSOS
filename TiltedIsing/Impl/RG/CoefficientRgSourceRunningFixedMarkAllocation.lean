-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAllocationProfiles
import Mathlib.Tactic

/-! # Allocation sums with the fixed-tuple pinning factors -/

public section

namespace TiltedIsing.Impl.RG

/-- The full sum in positive source orders at a fixed arity. A nonempty
child costs a factor `θ`, except the root. The labelled Taylor
factorials give the exact binomial expression, even for repeated
edge labels. The formula applies to a radius-weighted child majorant
with its source radius already included in `B`. -/
theorem sourceAllocation_fixedMark_tsum_of_summable {k : ℕ} {θ U : ℝ}
    (hθ : 0 < θ) (hU : 0 ≤ U) (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hSum : Summable (fun m => B (m + 1))) :
    let row (m : ℕ) :=
      ∑ o : Fin (m + 1) → Fin k,
        ((∏ i, ((Fintype.card {a : Fin (m + 1) // o a = i}).factorial : ℝ)) /
          ((m + 1).factorial : ℝ)) *
        θ ^ ((Finset.univ.image o).card - 1) *
        ∏ i, if i ∈ Finset.univ.image o then B (Fintype.card {a : Fin (m + 1) // o a = i}) else U
    Summable row ∧ ∑' m, row m = ((U + θ * ∑' m, B (m + 1)) ^ k - U ^ k) / θ := by
  classical
  intro row
  let C (m : ℕ) := if m = 0 then U else θ * B m
  let profile (m : ℕ) :=
    ∑ c ∈ (Finset.univ : Finset (Fin k)).piAntidiag m, ∏ i, C (c i)
  have hC₀ (m : ℕ) : 0 ≤ C m := by
    unfold C
    split_ifs
    · exact hU
    · exact mul_nonneg hθ.le (hB m)
  have hTail : (fun m => C (m + 1)) = fun m => θ * B (m + 1) := by
    funext m
    simp [C]
  have hC : Summable C := (summable_nat_add_iff 1).mp (hTail.symm ▸ hSum.mul_left θ)
  have hCsum : (∑' m, C m) = U + θ * ∑' m, B (m + 1) := by
    rw [← hC.sum_add_tsum_nat_add 1, Finset.sum_range_one, hTail, tsum_mul_left]
    simp [C]
  have hProfile := sourceAllocation_profile_tsum_of_summable
    (fun _ : Fin k => C) (fun _ => hC₀) (fun _ => hC)
  change Summable profile ∧ (∑' m, profile m) = ∏ _ : Fin k, ∑' a, C a at hProfile
  have hProfileSum : (∑' m, profile m) = (U + θ * ∑' m, B (m + 1)) ^ k := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hCsum] using hProfile.2
  have hProfileZero : profile 0 = U ^ k := by
    unfold profile
    rw [← sourceAllocation_factorialWeight_sum_eq_profiles 0 (fun _ : Fin k => C)]
    simp only [Fintype.card_of_isEmpty, Nat.factorial_zero, Nat.cast_one, C, ite_true,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_one, one_pow, one_mul,
      Finset.sum_const, Fintype.card_fun, pow_zero, one_smul]
  have hrow (m : ℕ) : profile (m + 1) = θ * row m := by
    unfold profile
    rw [← sourceAllocation_factorialWeight_sum_eq_profiles (m + 1) (fun _ : Fin k => C)]
    unfold row
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    let S := Finset.univ.image o
    let c (i : Fin k) := Fintype.card {a : Fin (m + 1) // o a = i}
    have hc (i : Fin k) : c i ≠ 0 ↔ i ∈ S := by
      rw [← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
      constructor
      · rintro ⟨⟨l, hl⟩⟩
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩
      · intro hi
        obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hi
        exact ⟨⟨l, hl⟩⟩
    have hCeq (i : Fin k) : C (c i) =
        (if i ∈ S then θ else 1) * (if i ∈ S then B (c i) else U) := by
      by_cases hi : i ∈ S
      · simp only [C, ite_eq_right ((hc i).mpr hi), hi, ite_true]
      · have hz : c i = 0 := not_not.mp (mt (hc i).mp hi)
        simp only [C, hz, ite_true, hi, ite_false, one_mul]
    have hprod : (∏ i, C (c i)) =
        θ ^ S.card * ∏ i, if i ∈ S then B (c i) else U := by
      simp_rw [hCeq]
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
    have hp : 0 < S.card := Finset.card_pos.mpr
      ⟨o 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    change ((∏ i, ((c i).factorial : ℝ)) / ((m + 1).factorial : ℝ)) * (∏ i, C (c i)) =
      θ * (((∏ i, ((c i).factorial : ℝ)) / ((m + 1).factorial : ℝ)) *
        θ ^ (S.card - 1) * ∏ i, if i ∈ S then B (c i) else U)
    rw [hprod, show θ ^ S.card = θ ^ (S.card - 1) * θ by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ S.card)]]
    ring
  have hShift : (fun m => profile (m + 1)) = fun m => θ * row m := funext hrow
  have hShifted : Summable (fun m => θ * row m) :=
    hShift ▸ (summable_nat_add_iff 1).mpr hProfile.1
  have hRow : Summable row := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul] using hShifted.mul_left θ⁻¹
  have h := hProfile.1.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hProfileZero, hShift, tsum_mul_left, hProfileSum] at h
  refine ⟨hRow, (eq_div_iff hθ.ne').mpr ?_⟩
  linarith only [h]

/-- The positive-order branching envelope is summable over all arities.
The quantity `u + θ * b` includes the sampled ordinary mass and the
running marked mass with one pinning factor. -/
theorem sourceAllocation_fixedMark_branchingMajorant_le {θ u b lam : ℝ}
    (hθ : 0 < θ) (hu : 0 ≤ u) (hb : 0 ≤ b) (hlam : 0 ≤ lam)
    (hsmall : lam / 2 * (u + θ * b) < 1) :
    let t := lam / 2 * (u + θ * b)
    let a (r : ℕ) :=
      ((lam / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
        (((u + θ * b) ^ (r + 2) - u ^ (r + 2)) / θ)
    Summable a ∧ ∑' r, a r ≤ b * t / (1 - t) := by
  intro t a
  let v := u + θ * b
  have huv : u ≤ v := le_add_of_nonneg_right (mul_nonneg hθ.le hb)
  have hv := hu.trans huv
  have ht : 0 ≤ t := by unfold t; positivity
  have hpow (n : ℕ) : (v ^ n - u ^ n) / θ ≤ (n : ℝ) * v ^ (n - 1) * b := by
    have he := geom_sum₂_mul_of_ge huv n
    have hfactor : v - u = θ * b := by unfold v; ring
    rw [hfactor] at he
    have hgeom : (∑ i ∈ Finset.range n, v ^ i * u ^ (n - 1 - i)) ≤ (n : ℝ) * v ^ (n - 1) := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, v ^ (n - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hn := Finset.mem_range.mp hi
          calc
            v ^ i * u ^ (n - 1 - i) ≤ v ^ i * v ^ (n - 1 - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _) (pow_nonneg hv _)
            _ = v ^ (n - 1) := by rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]
        _ = _ := by simp
    apply (div_le_iff₀ hθ).mpr
    rw [← he]
    exact (mul_le_mul_of_nonneg_right hgeom (mul_nonneg hθ.le hb)).trans_eq (by ring)
  have h₀ (r : ℕ) : 0 ≤ a r := by
    unfold a
    exact mul_nonneg (by positivity)
      (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu huv _)) hθ.le)
  have hbound (r : ℕ) : a r ≤ b * t ^ (r + 1) := by
    unfold a
    refine (mul_le_mul_of_nonneg_left (hpow (r + 2)) (by positivity)).trans ?_
    have hr : (0 : ℝ) < (r + 1 : ℕ) := by positivity
    have hr' : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    have hEq : ((lam / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
        (((r + 2 : ℕ) : ℝ) * v ^ (r + 2 - 1) * b) =
        b * t ^ (r + 1) / (r + 1 : ℕ) := by
      rw [show r + 2 - 1 = r + 1 by omega]
      change _ = b * (lam / 2 * v) ^ (r + 1) / _
      rw [mul_pow]
      field_simp
    rw [hEq]
    exact div_le_self (by positivity) hr'
  have hGeom := summable_geometric_of_lt_one ht hsmall
  have hMajor : Summable (fun r : ℕ => b * t ^ (r + 1)) :=
    ((summable_nat_add_iff 1).mpr hGeom).mul_left b
  have hA := hMajor.of_nonneg_of_le h₀ hbound
  refine ⟨hA, (hA.tsum_le_tsum hbound hMajor).trans_eq ?_⟩
  simp only [pow_succ t, ← mul_assoc, tsum_mul_left, tsum_mul_right,
    tsum_geometric_of_lt_one ht hsmall, div_eq_mul_inv]
  ring

/-- A fixed-mark Taylor majorant with a half-scale pinning factor
stays in the same branching convergence interval. The marked mass
may grow by `growth` at each step. The quantity entering the next
branching sum is weighted by the decaying shell scale. -/
theorem sourceAllocation_fixedMark_growth_of_step
    {lam theta U B linear growth : ℝ}
    (hlam : 0 ≤ lam) (htheta : 0 ≤ theta) (hB : 0 ≤ B)
    (hg : 0 ≤ growth) (hg₂ : growth ≤ 2)
    {eta : ℝ} (heta₂ : eta ≤ 1 / 2)
    (hreserve : linear + 2 * eta ≤ growth)
    (hinit : lam / 2 * (U + theta * B) ≤ eta)
    (ordinary marked : ℕ → ℝ) (hordinary : ∀ j, 0 ≤ ordinary j ∧ ordinary j ≤ U)
    (hmarked : ∀ j, 0 ≤ marked j) (hzero : marked 0 ≤ B)
    (hstep : ∀ j,
      let t := lam / 2 * (ordinary j + (theta / (2 : ℝ) ^ j) * marked j)
      t < 1 →
      marked (j + 1) ≤ (linear + t / (1 - t)) * marked j) :
    ∀ j, marked j ≤ growth ^ j * B := by
  intro j
  induction j with
  | zero => simpa using hzero
  | succ j ih =>
    let t := lam / 2 * (ordinary j + (theta / (2 : ℝ) ^ j) * marked j)
    have hBj : (theta / (2 : ℝ) ^ j) * marked j ≤ theta * B := by
      have hratio : (growth ^ j : ℝ) ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ hg hg₂ j
      calc
        _ ≤ (theta / 2 ^ j) * (growth ^ j * B) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (theta / 2 ^ j) * (2 ^ j * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hB) (by positivity)
        _ = _ := by field_simp
    have ht : t ≤ eta := (mul_le_mul_of_nonneg_left
        (add_le_add (hordinary j).2 hBj) (by positivity : 0 ≤ lam / 2)).trans hinit
    have ht₀ : 0 ≤ t := by
      have := (hordinary j).1
      have := hmarked j
      unfold t
      positivity
    have ht₁ : t < 1 := lt_of_le_of_lt (ht.trans heta₂) (by norm_num)
    have hRat : t / (1 - t) ≤ 2 * eta := by
      have hden : 0 < 1 - t := sub_pos.mpr ht₁
      refine ((div_le_iff₀ hden).mpr ?_ : t / (1 - t) ≤ 2 * t).trans
        (mul_le_mul_of_nonneg_left ht (by norm_num))
      nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr (ht.trans heta₂))]
    calc
      _ ≤ (linear + t / (1 - t)) * marked j := hstep j ht₁
      _ ≤ growth * marked j :=
        mul_le_mul_of_nonneg_right ((add_le_add (le_refl linear) hRat).trans hreserve) (hmarked j)
      _ ≤ growth * (growth ^ j * B) := mul_le_mul_of_nonneg_left ih hg
      _ = growth ^ (j + 1) * B := by rw [pow_succ]; ring

/-- The sector with one marked child is indexed by that child's
position. All source labels go to that child, and its factorial cancels
the global Taylor factorial. This is the linear contribution used
to propagate a two-source weight after its merger. -/
theorem sourceAllocation_fixedMark_cardOne_sum_eq {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} (pin : Fin m) (f : (Fin m → I) → ℝ) :
    (∑ o ∈ Finset.univ.filter (fun o : Fin m → I => (Finset.univ.image o).card = 1),
      ((∏ i, ((Fintype.card {l : Fin m // o l = i}).factorial : ℝ)) / (m.factorial : ℝ)) * f o) =
      ∑ i : I, f (fun _ => i) := by
  classical
  let S := Finset.univ.filter (fun o : Fin m → I => (Finset.univ.image o).card = 1)
  let E : I ≃ S :=
    { toFun := fun i => ⟨fun _ => i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Finset.image_const ⟨pin, Finset.mem_univ _⟩ i]
          simp⟩⟩
      invFun := fun o => o.val pin
      left_inv := fun _ => rfl
      right_inv := fun o => by
        apply Subtype.ext
        funext l
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp o.property).2
        have hs (k : Fin m) : o.val k = i := by
          have hk := Finset.mem_image_of_mem o.val (Finset.mem_univ k)
          rw [hi, Finset.mem_singleton] at hk
          exact hk
        exact (hs pin).trans (hs l).symm }
  let row (o : Fin m → I) :=
    ((∏ i, ((Fintype.card {l : Fin m // o l = i}).factorial : ℝ)) / (m.factorial : ℝ)) * f o
  change (∑ o ∈ S, row o) = _
  rw [← Finset.sum_coe_sort S row, ← E.sum_comp (fun o : S => row o.val)]
  apply Finset.sum_congr rfl
  intro i _
  have hcard (k : I) : Fintype.card {l : Fin m // i = k} = if i = k then m else 0 := by
    split_ifs with h
    · let F : {l : Fin m // i = k} ≃ Fin m :=
        { toFun := Subtype.val
          invFun := fun l => ⟨l, h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr F, Fintype.card_fin]
    · exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h x.property⟩
  have hprod : (∏ j : I, ((Fintype.card {l : Fin m // i = j}).factorial : ℝ)) =
      (m.factorial : ℝ) := by
    rw [Finset.prod_eq_single i]
    · change ((Fintype.card {l : Fin m // i = i}).factorial : ℝ) = (m.factorial : ℝ)
      exact congrArg (fun n : ℕ => (n.factorial : ℝ)) ((hcard i).trans (ite_eq_left rfl))
    · intro j _ hj
      simp only [hcard, ite_eq_right (Ne.symm hj), Nat.factorial_zero, Nat.cast_one]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  change ((∏ j : I, ((Fintype.card {l : Fin m // i = j}).factorial : ℝ)) /
      (m.factorial : ℝ)) * f (fun _ => i) = _
  rw [hprod, div_self (by positivity : (m.factorial : ℝ) ≠ 0), one_mul]

end TiltedIsing.Impl.RG

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitAllocations
public import TiltedIsing.Impl.RG.RouteBMergerScale

import all TiltedIsing.Impl.RG.RouteBMergerScale
import Mathlib.Tactic

/-! # Arity sum for an inherited scalar exit -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- After charging the pins and the unique selected child, the scalar
arity sum uses one label for each tested source and one for the marked
child. The unused ordinary slots absorb the arity-dependent line cost. -/
theorem packet9_pastVacuumAritySeries_le
    {m : ℕ} {s lam ratio θ δ : ℝ}
    (hs : 0 ≤ s) (hlam : 0 ≤ lam) (hr : 0 ≤ ratio)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hsmall : lam * δ ≤ 1)
    (F : ∀ r, (Fin (m + 1) → Fin (r + 1)) → Fin (r + 1) → ENNReal) (T : ENNReal) :
    let active r (owner : Fin (m + 1) → Fin (r + 1)) := Finset.univ.image owner
    let p r (owner : Fin (m + 1) → Fin (r + 1)) :=
      (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    let C r (owner : Fin (m + 1) → Fin (r + 1)) :=
      ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ *
        (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        (ratio ^ ((1 - θ) * (p r owner : ℝ)) * s ^ (-(2 * θ * (p r owner : ℝ)))))
    (∀ r owner k, ENNReal.ofReal (s ^ (-(2 * θ * (p r owner : ℝ)))) * F r owner k ≤
      T * ENNReal.ofReal (δ ^ ((Finset.univ.erase k) \ active r owner).card)) →
    (∑' r, ∑ owner, ∑ k, C r owner *
      (ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * F r owner k)) ≤
      (ENNReal.ofReal ((max 1 ratio) ^ (m + 1) * (max 1 lam) ^ (m + 1)) * T) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r) := by
  intro active p C hF
  let K := ENNReal.ofReal ((max 1 ratio) ^ (m + 1) * (max 1 lam) ^ (m + 1)) * T
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  have hactive (owner : Fin (m + 1) → Fin (r + 1)) : (active r owner).card ≤ m + 1 :=
    Finset.card_image_le.trans_eq (by simp)
  have hp (owner : Fin (m + 1) → Fin (r + 1)) : p r owner ≤ m + 1 := by
    have he : active r owner = Finset.univ.filter (fun i => i ∈ Set.range owner) := by
      ext i
      simp [active, Set.mem_range]
    have hh := sourced_card_eq_pins_add_one owner
    rw [← he] at hh
    change (active r owner).card = p r owner + 1 at hh
    have hbound := hactive owner
    omega
  have hfact (owner : Fin (m + 1) → Fin (r + 1)) :
      ((m + 1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) ≤ 1 := by
    have hprod := Nat.prod_factorial_dvd_factorial_sum
      (s := (Finset.univ : Finset (Fin (r + 1)))) (f := fun i => (item5AllocationSlots owner i).length)
    rw [allocationLength_sum] at hprod
    have hle := Nat.le_of_dvd (Nat.factorial_pos (m + 1)) hprod
    have hle' : (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) ≤ (m + 1).factorial := by
      exact_mod_cast hle
    exact (mul_le_mul_of_nonneg_left hle' (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  have hratio (owner : Fin (m + 1) → Fin (r + 1)) :
      ratio ^ ((1 - θ) * (p r owner : ℝ)) ≤ (max 1 ratio) ^ (m + 1) := by
    rw [← Real.rpow_natCast]
    have hx : 0 ≤ (1 - θ) * (p r owner : ℝ) := mul_nonneg (sub_nonneg.mpr hθ') (by positivity)
    refine (Real.rpow_le_rpow hr (le_max_right (1 : ℝ) ratio) hx).trans ?_
    have hp' : (p r owner : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hp owner
    exact Real.rpow_le_rpow_of_exponent_le (le_max_left ..)
      ((mul_le_of_le_one_left (by positivity) (by linarith)).trans hp')
  have hline (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1)) :
      lam ^ r * δ ^ ((Finset.univ.erase k) \ active r owner).card ≤ (max 1 lam) ^ (m + 1) := by
    have hcard := Finset.card_le_card_sdiff_add_card
      (s := Finset.univ.erase k) (t := active r owner)
    have he : (Finset.univ.erase k : Finset (Fin (r + 1))).card = r := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
    rw [he] at hcard
    have hn : r - (m + 1) ≤ ((Finset.univ.erase k) \ active r owner).card := by
      have ho := hactive owner
      omega
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ hδ' hn) (by positivity)).trans ?_
    by_cases h : m + 1 ≤ r
    · calc
        _ = lam ^ (m + 1) * (lam * δ) ^ (r - (m + 1)) := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
        _ ≤ (max 1 lam) ^ (m + 1) * 1 := mul_le_mul
          (pow_le_pow_left₀ hlam (le_max_right ..) _) (pow_le_one₀ (mul_nonneg hlam hδ) hsmall)
          (by positivity) (by positivity)
        _ = _ := mul_one _
    · rw [Nat.sub_eq_zero_of_le (by omega : r ≤ m + 1), pow_zero, mul_one]
      exact (pow_le_pow_left₀ hlam (le_max_right ..) _).trans
        (pow_le_pow_right₀ (le_max_left ..) (by omega))
  have hterm (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1)) :
      C r owner * (ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * F r owner k) ≤
        K * ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := by
    let f := ((m + 1).factorial : ℝ)⁻¹ * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)
    let v := ratio ^ ((1 - θ) * (p r owner : ℝ))
    let w := s ^ (-(2 * θ * (p r owner : ℝ)))
    let g := (1 / 2 : ℝ) ^ r
    let a := δ ^ ((Finset.univ.erase k) \ active r owner).card
    have hv : 0 ≤ v := Real.rpow_nonneg hr _
    have hf : 0 ≤ f := by unfold f; positivity
    have hw : 0 ≤ w := Real.rpow_nonneg hs _
    have hf₁ : ENNReal.ofReal f ≤ 1 :=
      (ENNReal.ofReal_le_ofReal (hfact owner)).trans_eq ENNReal.ofReal_one
    have hla : ENNReal.ofReal (lam ^ r) * ENNReal.ofReal a ≤
        ENNReal.ofReal ((max 1 lam) ^ (m + 1)) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hlam _)]
      exact ENNReal.ofReal_le_ofReal (hline owner k)
    change ENNReal.ofReal (f * (v * w)) * (ENNReal.ofReal (lam ^ r * g) * F r owner k) ≤ _
    rw [ENNReal.ofReal_mul hf, ENNReal.ofReal_mul hv, ENNReal.ofReal_mul (pow_nonneg hlam _)]
    calc
      _ = (ENNReal.ofReal f * ENNReal.ofReal v) *
          (ENNReal.ofReal (lam ^ r) * ENNReal.ofReal g * (ENNReal.ofReal w * F r owner k)) := by ac_rfl
      _ ≤ (1 * ENNReal.ofReal ((max 1 ratio) ^ (m + 1))) *
          (ENNReal.ofReal (lam ^ r) * ENNReal.ofReal g * (T * ENNReal.ofReal a)) := by
        exact mul_le_mul' (mul_le_mul' hf₁
          (ENNReal.ofReal_le_ofReal (hratio owner))) (mul_le_mul' le_rfl (hF r owner k))
      _ = (ENNReal.ofReal ((max 1 ratio) ^ (m + 1)) *
          (ENNReal.ofReal (lam ^ r) * ENNReal.ofReal a)) * T * ENNReal.ofReal g := by
        rw [one_mul]
        ac_rfl
      _ ≤ K * ENNReal.ofReal g := by
        have hK : K = (ENNReal.ofReal ((max 1 ratio) ^ (m + 1)) *
            ENNReal.ofReal ((max 1 lam) ^ (m + 1))) * T := by
          unfold K
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (max 1 ratio) ^ (m + 1))]
        rw [hK]
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hla) le_rfl) le_rfl
  calc
    _ ≤ ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1), K * ENNReal.ofReal ((1 / 2 : ℝ) ^ r) :=
      Finset.sum_le_sum fun owner _ => Finset.sum_le_sum fun k _ => hterm owner k
    _ = K * ENNReal.ofReal (((r : ℝ) + 1) ^ (m + 2) * (1 / 2 : ℝ) ^ r) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul]
      push_cast
      have hcast : ENNReal.ofReal ((r : ℝ) + 1) = (r : ENNReal) + 1 := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      have hcastpow : ENNReal.ofReal (((r : ℝ) + 1) ^ (m + 2)) =
          ((r : ENNReal) + 1) ^ (m + 2) := by
        rw [ENNReal.ofReal_pow (by positivity), hcast]
      rw [ENNReal.ofReal_mul (by positivity), hcastpow, pow_succ ((r : ENNReal) + 1) (m + 1)]
      ac_rfl
    _ ≤ K * ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r) := by
      refine mul_le_mul' le_rfl ?_
      apply ENNReal.ofReal_le_ofReal
      gcongr
      linarith

end TiltedIsing.Impl.RG.Weak51
end

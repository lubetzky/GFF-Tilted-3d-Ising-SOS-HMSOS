-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNonlinearPretrim
import Mathlib.Tactic

/-! # Engineering powers for one native derivative-labelled placement -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- After weighting the retained occurrences, the section's contracted
derivatives restore exactly the incoming derivative powers. The two
labels per occurrence budget absorbs the factor of two per contracted
derivative into the selected and residual line constants. The spatial
weight in the section can stay at the incoming radius. -/
theorem labelledConnected_slot_engineering_le
    {n q t : ℕ} {f : Fin (n+1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hdirs : ∀ i l, (dirs i l).length ≤ 2)
    (hn : n ≤ q) (R B Γ A : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hΓ : 0 ≤ Γ) (hA : 0 ≤ A) :
    let b (i : Fin q) := dirs (pick (.inl i)).1 (pick (.inl i)).2
    let w (i : Fin q) := dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2
    let kCon := ordinaryJetOrder b + ordinaryJetOrder w
    let kRet := ordinaryJetOrder (fun i => dirs (pick (.inr (.inr i))).1 (pick (.inr (.inr i))).2)
    (A * Real.sqrt R)^t * R^kRet * ((B/R)^n * (Γ*R)^(q-n) * (2*R)^kCon) ≤
      (A^t * (16*B)^n * (16*Γ)^(q-n)) *
        (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2) := by
  intro b w kCon kRet
  have hf : ∑ i, f i = t+2*q := by
    have h := Fintype.card_congr pick
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] at h
    omega
  have hk : ∑ i, ordinaryJetOrder (dirs i) = kRet+kCon := by
    have h := ordinaryJetOrder_eq_retained_add_contracted pick dirs
    change (∑ i, ordinaryJetOrder (dirs i)) = ordinaryJetOrder b + (ordinaryJetOrder w + kRet) at h
    unfold kCon
    omega
  have hcap (v : Fin q → List (Fin 2)) (h : ∀ i, (v i).length ≤ 2) :
      ordinaryJetOrder v ≤ 2*q := by
    calc
      _ ≤ ∑ _ : Fin q, 2 := Finset.sum_le_sum fun i _ => h i
      _ = _ := by simp [Nat.mul_comm]
  have hCon : kCon ≤ 4*q := by
    have hb : ordinaryJetOrder b ≤ 2*q := hcap b (fun i => hdirs _ _)
    have hw : ordinaryJetOrder w ≤ 2*q := hcap w (fun i => hdirs _ _)
    unfold kCon
    omega
  have hpow : (2 : ℝ)^kCon ≤ 16^q := by
    calc
      _ ≤ (2 : ℝ)^(4*q) := pow_le_pow_right₀ (by norm_num) hCon
      _ = _ := by rw [pow_mul]; norm_num
  have hscale := labelledConnected_engineering_eq f (fun i => ordinaryJetOrder (dirs i))
    hf hk hn R hR
  have h16 : (16 : ℝ)^q = 16^n * 16^(q-n) := by
    rw [← pow_add, Nat.add_sub_cancel' hn]
  let Z := (Real.sqrt R)^t * R^kRet * (R^(q-n)/R^n * R^kCon)
  calc
    _ = (A^t * B^n * Γ^(q-n)) * 2^kCon * Z := by
      rw [mul_pow, div_pow, mul_pow, mul_pow]
      dsimp only [Z]
      ring
    _ ≤ (A^t * B^n * Γ^(q-n)) * 16^q * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by
        dsimp only [Z]
        positivity)
    _ = _ := by
      rw [h16, mul_pow, mul_pow]
      dsimp only [Z]
      rw [hscale]
      ring

/-- Source degrees add across a connected contraction. Their engineering
weight at the outgoing radius contributes a factor of one half per source,
while the spatial weight of the section stays at the incoming radius. -/
theorem labelledConnected_sourceSlot_engineering_le
    {n q t : ℕ} {f : Fin (n+1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hdirs : ∀ i l, (dirs i l).length ≤ 2)
    (m : Fin (n+1) → ℕ) (hn : n ≤ q) (R B Γ A : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B) (hΓ : 0 ≤ Γ) (hA : 0 ≤ A) :
    let b (i : Fin q) := dirs (pick (.inl i)).1 (pick (.inl i)).2
    let w (i : Fin q) := dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2
    let kCon := ordinaryJetOrder b + ordinaryJetOrder w
    let kRet := ordinaryJetOrder (fun i => dirs (pick (.inr (.inr i))).1 (pick (.inr (.inr i))).2)
    let M := ∑ i, m i
    (R/2)^M * ((A * Real.sqrt R)^t * R^kRet * ((B/R)^n * (Γ*R)^(q-n) * (2*R)^kCon)) ≤
      (1/2 : ℝ)^M * ((A^t * (16*B)^n * (16*Γ)^(q-n)) *
        (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i) + m i) / R^2)) := by
  intro b w kCon kRet M
  have hm :
      (∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i) + m i) / R^2) =
        (∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2) * R^M := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_add]
    ring
  have he := mul_le_mul_of_nonneg_left
    (labelledConnected_slot_engineering_le pick dirs hdirs hn R B Γ A hR hB hΓ hA)
    (pow_nonneg (half_pos hR).le M)
  have hhalf : (R/2)^M = (1/2 : ℝ)^M * R^M := by rw [← mul_pow]; congr 1; ring
  rw [hhalf] at he
  rw [hhalf, hm]
  refine he.trans_eq ?_
  ring

end TiltedIsing.Impl.Reference.Packet7R1

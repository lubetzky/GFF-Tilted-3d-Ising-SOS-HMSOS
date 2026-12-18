-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDiscEndpointMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryDegreeMass
import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # Complete degree caps for the absolute fixed-word child masses -/

public section

namespace TiltedIsing.Impl.RG

private theorem anchoredChild_degreeCaps
    (U : SourceRGRawKernel) {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let K : SourceRGRawKernel := U
    let R (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 K
    let price (n : ℕ) := (ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)
    (∀ n, Summable (R n)) ∧ Summable (fun n => price n * ∑' z, R n z) ∧
      (∑' n, price n * ∑' z, R n z) ≤ ∑' i : HmsosSampledSourceCoefficient,
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖ := by
  intro K R price
  have hp (n : ℕ) : 0 < price n := by unfold price; positivity
  let X (n : ℕ) := Fin (n + 2) → JetLeg × (ℤ × ℤ)
  let S (i : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖
  have hS (i) : 0 ≤ S i := by
    unfold S hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  let E (v : Σ n, X n) : HmsosSampledSourceCoefficient :=
    ⟨v.1 + 2, fun j => (v.2 j).1, fun j => (v.2 j).2⟩
  have hE : Function.Injective E := by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    have hn : n + 2 = m + 2 := congrArg Sigma.fst h
    obtain rfl : n = m := Nat.add_right_cancel hn
    have hy := (Sigma.mk.inj h).2.eq
    exact congrArg (Sigma.mk n) (funext fun j =>
      Prod.ext (congrFun (congrArg Prod.fst hy) j) (congrFun (congrArg Prod.snd hy) j))
  have he (n) (z : X n) : S (E ⟨n,z⟩) = price n * R n z := by
    simp only [S, E, price, R, K, if_true, sourceRGChildMassTerm, hmsosSampledSourceDiscWeight,
      sourceAnchoredAreaWeight, zero_mul, add_zero, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs]
    ring
  have hAll : Summable (fun z => S (E z)) := hU.comp_injective hE
  have hF := (summable_sigma_of_nonneg (fun z : Σ n, X n => hS (E z))).mp hAll
  have hR (n) : Summable (R n) :=
    (summable_mul_left_iff (hp n).ne').mp ((hF.1 n).congr (he n))
  have hOut : Summable (fun n => price n * ∑' z, R n z) :=
    hF.2.congr (fun n => by simp only [he, tsum_mul_left]; rfl)
  refine ⟨hR, hOut, ?_⟩
  rw [show (∑' n, price n * ∑' z, R n z) = ∑' n, ∑' z, S (E ⟨n,z⟩) by
    simp only [he, tsum_mul_left]; rfl, ← hAll.tsum_sigma' hF.1]
  exact hAll.tsum_le_tsum_of_inj E hE (fun i _ => hS i) (fun _ => le_rfl) hU

private theorem translatedChild_degreeCaps
    (U : SourceRGRawKernel) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let K : SourceRGRawKernel := fun n => translationEnvelope (U n)
    let R (n : ℕ) := sourceRGChildMassTerm False (0 : Fin (n + 2)) κ s 0 K
    let price (n : ℕ) := (ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)
    (∀ n, Summable (R n)) ∧ Summable (fun n => price n * ∑' z, R n z) ∧
      (∑' n, price n * ∑' z, R n z) ≤ ∑' i : HmsosSampledSourceCoefficient,
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖ := by
  intro K R price
  have hp (n : ℕ) : 0 < price n := by unfold price; positivity
  let X (n : ℕ) := Fin (n + 2) → JetLeg × (ℤ × ℤ)
  let S (i : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖
  have hS (i) : 0 ≤ S i := by
    unfold S hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  let P (n : ℕ) : Set (X n) := {z | (z 0).2 = 0}
  let Y (n : ℕ) := P n
  let W (n : ℕ) (z : Y n) :=
    (price n * s ^ jetWordOrder (fun j => (z.val j).1) *
      ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2))) *
      ‖translationEnvelope (U (n + 2)) (fun j => (z.val j).1) (fun j => (z.val j).2)‖
  have h := hmsosSampledSourceDiscWeight_translationEnvelope_degreeMass U hκ hρ hs 0 hU (fun _ => 0)
  have he (n) (z : Y n) : W n z = price n * R n z.val := by
    have hz : (z.val 0).2 = 0 := z.property
    simp only [W, R, K, if_false, hz, if_true, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, sourceRGChildMassTerm]
    ring
  have hz (n) (z : X n) (hz : z ∉ ({z : X n | (z 0).2 = 0} : Set (X n))) : R n z = 0 := by
    have hz' : (z 0).2 ≠ 0 := hz
    simp only [R, sourceRGChildMassTerm, if_false, hz']
  have hR' (n) : Summable (fun z : Y n => price n * R n z.val) := (h.1 n).congr (he n)
  have hIndicator (n) (z : X n) : (P n).indicator (R n) z = R n z := by
    by_cases hz' : z ∈ P n
    · exact Set.indicator_of_mem hz' _
    · exact (Set.indicator_of_notMem hz' _).trans (hz n z hz').symm
  have hR (n) : Summable (R n) := by
    have hh : Summable (fun z : Y n => R n z.val) :=
      (summable_mul_left_iff (hp n).ne').mp (hR' n)
    exact ((summable_subtype_iff_indicator (s := P n) (f := R n)).mp hh).congr (hIndicator n)
  have hTotal (n) : (∑' z : Y n, W n z) = price n * ∑' z, R n z := by
    simp_rw [he]
    rw [tsum_mul_left, tsum_subtype (P n) (R n)]
    exact congrArg (price n * ·) (tsum_congr (hIndicator n))
  have hS : Summable (fun n => price n * ∑' z, R n z) := h.2.1.congr hTotal
  have hB : (∑' n, price n * ∑' z, R n z) ≤ ∑' i, S i :=
    (tsum_congr fun n => (hTotal n).symm).trans_le h.2.2
  exact ⟨hR, hS, hB⟩

/-- The absolute disc mass controls both the anchored owner and any
translated marked spectator, with the same degree price. -/
theorem sourceRGChildMassTerm_marked_degreeCaps_of_discMass
    (U : SourceRGRawKernel) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (anchor : Prop) [Decidable anchor] :
    let K : SourceRGRawKernel := if anchor then U else fun n => translationEnvelope (U n)
    let R (n : ℕ) := sourceRGChildMassTerm anchor (0 : Fin (n + 2)) κ s 0 K
    let price (n : ℕ) := (ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)
    (∀ n, Summable (R n)) ∧ Summable (fun n => price n * ∑' z, R n z) ∧
      (∑' n, price n * ∑' z, R n z) ≤ ∑' i : HmsosSampledSourceCoefficient,
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖ := by
  intro K R price
  by_cases hAnchor : anchor
  · simpa only [K, R, hAnchor, if_true, price] using anchoredChild_degreeCaps U hρ hs hU
  · simpa only [K, R, hAnchor, if_false, price] using translatedChild_degreeCaps U hκ hρ hs hU

/-- The same marked-room cap with complete degrees as the indices. -/
theorem sourceRGChildMassTerm_marked_completeDegreeCaps_of_discMass
    (U : SourceRGRawKernel) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (anchor : Prop) [Decidable anchor] :
    let K : SourceRGRawKernel := if anchor then U else fun n => translationEnvelope (U n)
    let R (n : ℕ) := sourceRGChildMassTerm anchor (0 : Fin (n + 2)) κ s 0 K
    let A (n : ℕ) := if 2 ≤ n then
      ((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)) * ∑' z, R (n - 2) z else 0
    (∀ n, Summable (R n)) ∧ Summable A ∧
      (∑' n, A n) ≤ ∑' i : HmsosSampledSourceCoefficient,
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖ := by
  intro K R A
  obtain ⟨hR, hS, hBound⟩ := sourceRGChildMassTerm_marked_degreeCaps_of_discMass U hκ hρ hs hU anchor
  have hshift (n : ℕ) : A (n + 2) =
      ((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) * ∑' z, R n z := by
    simp only [A, if_pos (show 2 ≤ n + 2 by omega)]
    rfl
  have hAs : Summable A := (summable_nat_add_iff 2).mp (hS.congr fun n => (hshift n).symm)
  have hlow : (∑ n ∈ Finset.range 2, A n) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    exact if_neg (Nat.not_le_of_lt (Finset.mem_range.mp hn))
  refine ⟨hR, hAs, ?_⟩
  rw [← hAs.sum_add_tsum_nat_add 2, hlow, zero_add]
  simpa only [hshift] using hBound

/-- The unmarked side of the same complete-degree accounting is exactly
the incoming ordinary norm. -/
theorem sourceRGChildMassTerm_ordinary_degreeCaps_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hV : V.FiniteAt κ ρ s) :
    let R (n : ℕ) := sourceRGChildMassTerm False (0 : Fin (n + 2)) κ s 0 V.value
    let A (n : ℕ) := if 2 ≤ n then
      ((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)) * ∑' z, R (n - 2) z else 0
    (∀ n, Summable (R n)) ∧ Summable A ∧ (∑' n, A n) = (V.normAt κ ρ s).toReal := by
  intro R A
  have hR (n : ℕ) := sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ hs 0 n 0
  have hA : A = V.oneStepInputDegreeMass κ ρ s := by
    funext n
    by_cases hn : 2 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
      have ha : A (k + 2) = ((ρ * Real.sqrt s) ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∑' z, R k z := by
        simp only [A, if_pos (show 2 ≤ k + 2 by omega)]
        rfl
      rw [ha, show (∑' z, R k z) = _ from (hR k).2]
      simp only [
        JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ρ ^ (k + 2) * s ^ ((k + 2 : ℝ) / 2 - 2))]
      have h := show s ^ ((k + 2 : ℕ) / (2 : ℝ) - 2) =
          (s ^ 2)⁻¹ * (Real.sqrt s) ^ (k + 2) from by
        rw [Real.rpow_sub hs, Real.rpow_two, Real.rpow_div_two_eq_sqrt _ hs.le, Real.rpow_natCast]
        ring
      push_cast at h
      rw [h, mul_pow]
      have hfac : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · simp only [A, JetKernel.oneStepInputDegreeMass, if_neg hn]
  exact ⟨fun n => (hR n).1, hA.symm ▸ hV.oneStepInputDegreeMass_summable,
    by rw [hA, hV.tsum_oneStepInputDegreeMass]⟩

end TiltedIsing.Impl.RG

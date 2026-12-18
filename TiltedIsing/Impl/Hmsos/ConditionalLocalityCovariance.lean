-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedFiberSwitching
import Mathlib.Tactic

/-! # Switching covariance for the marked HMSOS gas carrier

The source covariance cancellation is proved on the full-type `TypeGas` carrier in
`Tetris.SwitchingCovariance`. The HMSOS periodic carrier uses the equally general symmetric
hard-core `ContourGasCarrier`, so this file transports that argument to the actual marked-defect
law without dropping the full spin-change mark (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {G : ContourGasCarrier}
variable {z : G.Carrier → NNReal} {L : Set G.Carrier}

/-- A union component of two identical gases meets both observable type sets. -/
def hmsosGasCovarianceEvent (A B : Set G.Carrier)
    (p : GasAllowedPair (G := G) L L) : Prop :=
  ∃ b ∈ B, b ∈ gasSwitchSelection (G := G) (p.1.val.val ∪ p.2.val.val) A

/-- If no union component joins the two type sets, switching the components meeting `A` leaves
the `B`-observable types in each copy fixed. -/
theorem hmsosGasCovariance_switch_fixed (A B : Set G.Carrier)
    (p : GasAllowedPair (G := G) L L)
    (he : ¬ hmsosGasCovarianceEvent (G := G) (L := L) A B p) :
    ((gasColoredSwitch (G := G) A p).1.val.val : Set G.Carrier) ∩ B =
        (p.1.val.val : Set G.Carrier) ∩ B ∧
    ((gasColoredSwitch (G := G) A p).2.val.val : Set G.Carrier) ∩ B =
        (p.2.val.val : Set G.Carrier) ∩ B := by
  have hn {D : G.Carrier} (hB : D ∈ B) :
      D ∉ gasSwitchSelection (G := G) (p.1.val.val ∪ p.2.val.val) A :=
    fun h => he ⟨D, hB, h⟩
  have hself : ¬ gasSwitchExceptional (G := G) A p := by
    intro h
    apply h
    intro D hD
    have hL : D ∈ L := by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hD).1 with h | h
      · exact p.1.property h
      · exact p.2.property h
    exact ⟨hL, hL⟩
  constructor <;> ext D
  all_goals
    simp only [gasColoredSwitch, dif_neg hself, gasSwapPart, Set.mem_inter_iff,
      Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hB : D ∈ B
    · simp [hB, hn hB]
    · simp [hB]

/-- The covariance event depends only on the uncolored union, so it is invariant under switching.
-/
theorem hmsosGasCovarianceEvent_switch (A B : Set G.Carrier)
    (p : GasAllowedPair (G := G) L L) :
    hmsosGasCovarianceEvent (G := G) (L := L) A B
        (gasColoredSwitch (G := G) A p) ↔
      hmsosGasCovarianceEvent (G := G) (L := L) A B p := by
  simp only [hmsosGasCovarianceEvent, gasColoredSwitch_union]

/-- The signed two-copy integrand changes sign away from the connection event. -/
theorem hmsosGasCovariance_switch_sign (A B : Set G.Carrier)
    (F H : Finset G.Carrier → ℝ)
    (hF : ObservableOn A F) (hH : ObservableOn B H)
    (p : GasAllowedPair (G := G) L L)
    (he : ¬ hmsosGasCovarianceEvent (G := G) (L := L) A B p) :
    (F (gasColoredSwitch (G := G) A p).1.val.val -
        F (gasColoredSwitch (G := G) A p).2.val.val) *
      (H (gasColoredSwitch (G := G) A p).1.val.val -
        H (gasColoredSwitch (G := G) A p).2.val.val) =
      -((F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val)) := by
  obtain ⟨h₁, h₂⟩ := hmsosGasCovariance_switch_fixed A B p he
  rw [switch_difference A F hF p (by
        intro h
        apply h
        intro D hD
        have hL : D ∈ L := by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hD).1 with h | h
          · exact p.1.property h
          · exact p.2.property h
        exact ⟨hL, hL⟩), hH _ _ h₁, hH _ _ h₂]
  ring

/-- The complement of the connection event cancels in the two-copy sum. -/
theorem hmsosGasCovariance_complement (π : Law (G := G) z L)
    (A B : Set G.Carrier) (F H : Finset G.Carrier → ℝ)
    (hF : ObservableOn A F) (hH : ObservableOn B H) :
    (∑' p : GasAllowedPair (G := G) L L,
      if hmsosGasCovarianceEvent (G := G) (L := L) A B p then 0 else
        pairProbability π π p *
          ((F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val))) = 0 := by
  let f : GasAllowedPair (G := G) L L → ℝ := fun p =>
    if hmsosGasCovarianceEvent (G := G) (L := L) A B p then 0 else
      pairProbability π π p *
        ((F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val))
  let e : GasAllowedPair (G := G) L L ≃ GasAllowedPair (G := G) L L :=
    { toFun := gasColoredSwitch (G := G) A
      invFun := gasColoredSwitch (G := G) A
      left_inv := gasColoredSwitch_involutive (G := G) A
      right_inv := gasColoredSwitch_involutive (G := G) A }
  have hf (p : GasAllowedPair (G := G) L L) : f (e p) = -f p := by
    change f (gasColoredSwitch (G := G) A p) = -f p
    dsimp only [f]
    by_cases he : hmsosGasCovarianceEvent (G := G) (L := L) A B p
    · simp [he, (hmsosGasCovarianceEvent_switch (G := G) (L := L) A B p).mpr he]
    · have hself : ¬ gasSwitchExceptional (G := G) A p := by
        intro h
        apply h
        intro D hD
        have hL : D ∈ L := by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hD).1 with h | h
          · exact p.1.property h
          · exact p.2.property h
        exact ⟨hL, hL⟩
      rw [if_neg he, if_neg
          ((hmsosGasCovarianceEvent_switch (G := G) (L := L) A B p).not.mpr he),
        switch_probability, hmsosGasCovariance_switch_sign A B F H hF hH p he]
      ring
  have hs := e.tsum_eq f
  simp_rw [hf] at hs
  rw [tsum_neg] at hs
  change (∑' p, f p) = 0
  linarith

/-- Summability of the product probability on two independent gas samples. -/
theorem hmsosGasCovariance_pairProbability_summable (π : Law (G := G) z L) :
    Summable (pairProbability π π) := by
  exact (probability_summable π).mul_of_nonneg
    (probability_summable π) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg)

/-- A bounded function on a normalized hard-core law is integrable. -/
theorem hmsosGasCovariance_signed_summable_of_bounded
    (π : Law (G := G) z L) (F : Finset G.Carrier → ℝ) {K : ℝ}
    (hF : ∀ X : GasAllowedFamily (G := G) L, |F X.val.val| ≤ K) :
    Summable fun X : GasAllowedFamily (G := G) L => probability π X * F X.val.val := by
  apply Summable.of_norm
  simpa only [Integrable, probability, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg] using
    integrable_of_bounded π F hF

/-- Independence factors products of bounded one-copy observables. -/
theorem hmsosGasCovariance_pair_product (π : Law (G := G) z L)
    (F H : Finset G.Carrier → ℝ)
    (hF : Summable fun X : GasAllowedFamily (G := G) L => probability π X * F X.val.val)
    (hH : Summable fun X : GasAllowedFamily (G := G) L => probability π X * H X.val.val) :
    (∑' p : GasAllowedPair (G := G) L L,
      pairProbability π π p * F p.1.val.val * H p.2.val.val) =
      expectation π F * expectation π H := by
  have he : (fun p : GasAllowedPair (G := G) L L =>
      pairProbability π π p * F p.1.val.val * H p.2.val.val) =
      fun p => (probability π p.1 * F p.1.val.val) *
        (probability π p.2 * H p.2.val.val) := by
    funext p
    dsimp [pairProbability]
    ring
  rw [he, ← tsum_mul_tsum_of_summable_norm hF.norm hH.norm]
  rfl

/-- Bounded two-copy integrands are summable. -/
theorem hmsosGasCovariance_pair_summable_of_bounded
    (π : Law (G := G) z L)
    (f : GasAllowedPair (G := G) L L → ℝ) {K : ℝ}
    (hf : ∀ p, |f p| ≤ K) :
    Summable fun p => pairProbability π π p * f p := by
  apply Summable.of_norm_bounded
    ((hmsosGasCovariance_pairProbability_summable π).mul_right K)
  intro p
  have hp : 0 ≤ pairProbability π π p :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp] using
    mul_le_mul_of_nonneg_left (hf p) hp

/-- Covariance as the half two-copy signed difference product. -/
theorem hmsosGasCovariance_pair_identity (π : Law (G := G) z L)
    (F H : Finset G.Carrier → ℝ) {K J : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hF : ∀ X : GasAllowedFamily (G := G) L, |F X.val.val| ≤ K)
    (hH : ∀ X : GasAllowedFamily (G := G) L, |H X.val.val| ≤ J) :
    (∑' p : GasAllowedPair (G := G) L L,
      pairProbability π π p *
        ((F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val))) =
      2 * (expectation π (fun X => F X * H X) - expectation π F * expectation π H) := by
  have hFH (X : GasAllowedFamily (G := G) L) :
      |F X.val.val * H X.val.val| ≤ K * J := by
    rw [abs_mul]
    exact mul_le_mul (hF X) (hH X) (abs_nonneg _) hK
  have hf := hmsosGasCovariance_signed_summable_of_bounded π F hF
  have hh := hmsosGasCovariance_signed_summable_of_bounded π H hH
  have hfh := hmsosGasCovariance_signed_summable_of_bounded π (fun X => F X * H X) hFH
  have hconst := hmsosGasCovariance_signed_summable_of_bounded π (fun _ => (1 : ℝ))
    (K := 1) (fun _ => by simp)
  have econst : expectation π (fun _ => (1 : ℝ)) = 1 := by
    simpa [expectation] using (probability_sum π)
  let a : GasAllowedPair (G := G) L L → ℝ := fun p =>
    pairProbability π π p * (F p.1.val.val * H p.1.val.val)
  let b : GasAllowedPair (G := G) L L → ℝ := fun p =>
    pairProbability π π p * F p.1.val.val * H p.2.val.val
  let c : GasAllowedPair (G := G) L L → ℝ := fun p =>
    pairProbability π π p * H p.1.val.val * F p.2.val.val
  let d : GasAllowedPair (G := G) L L → ℝ := fun p =>
    pairProbability π π p * (F p.2.val.val * H p.2.val.val)
  have ha : Summable a := hmsosGasCovariance_pair_summable_of_bounded π _
    (fun p => hFH p.1)
  have hd : Summable d := hmsosGasCovariance_pair_summable_of_bounded π _
    (fun p => hFH p.2)
  have hb : Summable b := by
    convert hmsosGasCovariance_pair_summable_of_bounded π
      (fun p => F p.1.val.val * H p.2.val.val)
      (fun p => by
        rw [abs_mul]
        exact mul_le_mul (hF p.1) (hH p.2) (abs_nonneg _) hK) using 1
    funext p
    dsimp [b]
    ring
  have hc : Summable c := by
    convert hmsosGasCovariance_pair_summable_of_bounded π
      (fun p => H p.1.val.val * F p.2.val.val)
      (fun p => by
        rw [abs_mul]
        exact mul_le_mul (hH p.1) (hF p.2) (abs_nonneg _) hJ) using 1
    funext p
    dsimp [c]
    ring
  have ea : ∑' p, a p = expectation π (fun X => F X * H X) := by
    simpa only [mul_one, econst] using
      (hmsosGasCovariance_pair_product π (fun X => F X * H X) (fun _ => 1) hfh hconst)
  have ed : ∑' p, d p = expectation π (fun X => F X * H X) := by
    simpa only [mul_one, one_mul, econst] using
      (hmsosGasCovariance_pair_product π (fun _ => 1) (fun X => F X * H X) hconst hfh)
  have eb : ∑' p, b p = expectation π F * expectation π H :=
    hmsosGasCovariance_pair_product π F H hf hh
  have ec : ∑' p, c p = expectation π H * expectation π F :=
    hmsosGasCovariance_pair_product π H F hh hf
  have he : (fun p : GasAllowedPair (G := G) L L =>
      pairProbability π π p *
        ((F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val))) =
      fun p => a p - b p - c p + d p := by
    funext p
    dsimp [a, b, c, d]
    ring
  rw [he, ((ha.sub hb).sub hc).tsum_add hd, (ha.sub hb).tsum_sub hc,
    ha.tsum_sub hb, ea, eb, ec, ed]
  ring

/-- The HMSOS-contour-gas form of `eq:switching-covariance`: covariance of bounded observables
determined by separated type sets is controlled by the probability that a present union component
meets both sets. -/
theorem hmsosMarkedGasSwitchingCovariance (π : Law (G := G) z L)
    (A B : Set G.Carrier) (F H : Finset G.Carrier → ℝ)
    (hF : ObservableOn A F) (hH : ObservableOn B H)
    (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hFb : ∀ X : GasAllowedFamily (G := G) L, |F X.val.val| ≤ K)
    (hHb : ∀ X : GasAllowedFamily (G := G) L, |H X.val.val| ≤ J) :
    |expectation π (fun X => F X * H X) - expectation π F * expectation π H| ≤
      2 * K * J * ∑' p : GasAllowedPair (G := G) L L,
        if hmsosGasCovarianceEvent (G := G) (L := L) A B p then
          pairProbability π π p else 0 := by
  let v := fun p : GasAllowedPair (G := G) L L =>
    (F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val)
  have hv (p) : |v p| ≤ 4 * K * J := by
    have h₁ : |F p.1.val.val - F p.2.val.val| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [hFb p.1, hFb p.2])
    have h₂ : |H p.1.val.val - H p.2.val.val| ≤ 2 * J :=
      (abs_sub _ _).trans (by linarith [hHb p.1, hHb p.2])
    dsimp [v]
    rw [abs_mul]
    nlinarith [mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity : 0 ≤ 2 * K)]
  let a := fun p : GasAllowedPair (G := G) L L =>
    if hmsosGasCovarianceEvent (G := G) (L := L) A B p then
      pairProbability π π p * v p else 0
  let b := fun p : GasAllowedPair (G := G) L L =>
    if hmsosGasCovarianceEvent (G := G) (L := L) A B p then 0 else
      pairProbability π π p * v p
  have ha : Summable a := by
    convert hmsosGasCovariance_pair_summable_of_bounded π
      (fun p => if hmsosGasCovarianceEvent (G := G) (L := L) A B p then v p else 0)
      (K := 4 * K * J) (fun p => by
        split_ifs
        · exact hv p
        · simpa using mul_nonneg (by positivity : 0 ≤ 4 * K) hJ) using 1
    funext p
    dsimp [a]
    split_ifs <;> simp
  have hb : Summable b := by
    convert hmsosGasCovariance_pair_summable_of_bounded π
      (fun p => if hmsosGasCovarianceEvent (G := G) (L := L) A B p then 0 else v p)
      (K := 4 * K * J) (fun p => by
        split_ifs
        · simpa using mul_nonneg (by positivity : 0 ≤ 4 * K) hJ
        · exact hv p) using 1
    funext p
    dsimp [b]
    split_ifs <;> simp
  have hid : (∑' p, a p) =
      2 * (expectation π (fun X => F X * H X) - expectation π F * expectation π H) := by
    have he : (fun p => pairProbability π π p * v p) = fun p => a p + b p := by
      funext p
      dsimp [a, b]
      split_ifs <;> simp
    have hc := hmsosGasCovariance_pair_identity π F H hK hJ hFb hHb
    change (∑' p, pairProbability π π p * v p) = _ at hc
    rw [he, ha.tsum_add hb] at hc
    have hb0 : ∑' p, b p = 0 := hmsosGasCovariance_complement π A B F H hF hH
    simpa only [hb0, add_zero] using hc
  let e := fun p : GasAllowedPair (G := G) L L =>
    if hmsosGasCovarianceEvent (G := G) (L := L) A B p then pairProbability π π p else 0
  have he : Summable e := (hmsosGasCovariance_pairProbability_summable π).of_nonneg_of_le
    (fun p => by
      dsimp [e]
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · exact le_rfl)
    (fun p => by
      dsimp [e]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hab : |∑' p, a p| ≤ (∑' p, e p) * (4 * K * J) := by
    have hbound : ∀ p, ‖a p‖ ≤ e p * (4 * K * J) := by
      intro p
      have hp : 0 ≤ pairProbability π π p :=
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      dsimp [a, e]
      split_ifs
      · simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp] using
          mul_le_mul_of_nonneg_left (hv p) hp
      · simp
    simpa only [Real.norm_eq_abs, tsum_mul_right] using
      tsum_of_norm_bounded (he.mul_right (4 * K * J)).hasSum hbound
  rw [hid, abs_mul] at hab
  norm_num at hab
  change _ ≤ 2 * K * J * ∑' p, e p
  nlinarith

end
end TiltedIsing.Impl.Hmsos
end

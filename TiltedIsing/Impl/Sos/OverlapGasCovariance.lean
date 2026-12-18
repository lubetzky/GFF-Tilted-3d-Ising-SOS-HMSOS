-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasSwitch
import Mathlib.Tactic

/-! # Two-copy covariance switching

The proof of Proposition 6.9 [`prop:pi_decay`], retaining the full type descriptions and arbitrary
internal state spaces of `TypeGas`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open TiltedIsing.Impl.Tetris
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier}
variable {z : G.Carrier → NNReal} {L : Set G.Carrier}

/-- Some present union component meets both observable type sets,
Proposition 6.9 [`prop:pi_decay`]. Reachability is inside the present union. -/
def covarianceEvent (A B : Set G.Carrier)
    (p : GasAllowedPair (G := G) L L) : Prop :=
  ∃ b ∈ B, b ∈ gasSwitchSelection (G := G) (p.1.val.val ∪ p.2.val.val) A

/-- No type is forbidden when the allowed families agree. -/
theorem switchExceptional_self (A : Set G.Carrier)
    (p : GasAllowedPair (G := G) L L) : ¬ gasSwitchExceptional (G := G) A p := by
  intro h
  apply h
  intro D hD
  have hu := (Finset.mem_filter.mp hD).1
  have hL : D ∈ L := by
    rcases Finset.mem_union.mp hu with h | h
    · exact p.1.property h
    · exact p.2.property h
  exact ⟨hL,hL⟩

/-- The same-family component switch leaves a distant observable fixed
unless a union component meets both observable type sets. -/
theorem covariance_switch_fixed (A B : Set G.Carrier)
    (p : GasAllowedPair (G := G) L L) (he : ¬ covarianceEvent A B p) :
    ((gasColoredSwitch (G := G) A p).1.val.val : Set G.Carrier) ∩ B =
        (p.1.val.val : Set G.Carrier) ∩ B ∧
    ((gasColoredSwitch (G := G) A p).2.val.val : Set G.Carrier) ∩ B =
        (p.2.val.val : Set G.Carrier) ∩ B := by
  have hn {D : G.Carrier} (hB : D ∈ B) :
      D ∉ gasSwitchSelection (G := G) (p.1.val.val ∪ p.2.val.val) A :=
    fun h => he ⟨D,hB,h⟩
  constructor <;> ext D
  all_goals
    simp only [gasColoredSwitch,dif_neg (switchExceptional_self A p),gasSwapPart,
      Set.mem_inter_iff,Finset.mem_coe,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    by_cases hB : D ∈ B
    · simp [hB,hn hB]
    · simp [hB]

/-- The covariance exceptional event depends only on the uncolored union. -/
theorem covarianceEvent_switch (A B : Set G.Carrier)
    (p : GasAllowedPair (G := G) L L) :
    covarianceEvent A B (gasColoredSwitch (G := G) A p) ↔ covarianceEvent A B p := by
  simp only [covarianceEvent,gasColoredSwitch_union]

/-- The signed covariance integrand reverses off the connection event. -/
theorem covariance_switch_sign (A B : Set G.Carrier)
    (F H : Finset G.Carrier → ℝ) (hF : ObservableOn A F) (hH : ObservableOn B H)
    (p : GasAllowedPair (G := G) L L) (he : ¬ covarianceEvent A B p) :
    (F (gasColoredSwitch (G := G) A p).1.val.val - F (gasColoredSwitch (G := G) A p).2.val.val) *
        (H (gasColoredSwitch (G := G) A p).1.val.val - H (gasColoredSwitch (G := G) A p).2.val.val) =
      -((F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val)) := by
  obtain ⟨h₁,h₂⟩ := covariance_switch_fixed A B p he
  rw [switch_difference A F hF p (switchExceptional_self A p),hH _ _ h₁,hH _ _ h₂]
  ring

/-- The contribution outside the connection event cancels. -/
theorem covariance_complement (π : Law z L) (A B : Set G.Carrier)
    (F H : Finset G.Carrier → ℝ) (hF : ObservableOn A F) (hH : ObservableOn B H) :
    (∑' p : GasAllowedPair (G := G) L L, if covarianceEvent A B p then 0 else
      pairProbability π π p * ((F p.1.val.val - F p.2.val.val) *
        (H p.1.val.val - H p.2.val.val))) = 0 := by
  let f : GasAllowedPair (G := G) L L → ℝ := fun p => if covarianceEvent A B p then 0 else
    pairProbability π π p * ((F p.1.val.val - F p.2.val.val) *
      (H p.1.val.val - H p.2.val.val))
  let e : GasAllowedPair (G := G) L L ≃ GasAllowedPair (G := G) L L :=
    { toFun := gasColoredSwitch (G := G) A
      invFun := gasColoredSwitch (G := G) A
      left_inv := gasColoredSwitch_involutive (G := G) A
      right_inv := gasColoredSwitch_involutive (G := G) A }
  have hf (p) : f (e p) = -f p := by
    change f (gasColoredSwitch (G := G) A p) = -f p
    dsimp only [f]
    by_cases he : covarianceEvent A B p
    · simp [he,(covarianceEvent_switch A B p).mpr he]
    · rw [if_neg he,if_neg ((covarianceEvent_switch A B p).not.mpr he),
        switch_probability,covariance_switch_sign A B F H hF hH p he]
      ring
  have hs := e.tsum_eq f
  simp_rw [hf] at hs
  rw [tsum_neg] at hs
  change (∑' p, f p) = 0
  linarith

/-- Summability of a bounded observable with its signed probability. -/
theorem signed_summable_of_bounded (π : Law z L) (F : Finset G.Carrier → ℝ) {K : ℝ}
    (hF : ∀ X : GasAllowedFamily (G := G) L, |F X.val.val| ≤ K) :
    Summable fun X : GasAllowedFamily (G := G) L => probability π X * F X.val.val := by
  apply Summable.of_norm
  simpa only [Integrable,probability,Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg] using
    integrable_of_bounded π F hF

/-- Independence for signed integrable product observables. -/
theorem pair_product (π : Law z L) (F H : Finset G.Carrier → ℝ)
    (hF : Summable fun X : GasAllowedFamily (G := G) L => probability π X * F X.val.val)
    (hH : Summable fun X : GasAllowedFamily (G := G) L => probability π X * H X.val.val) :
    (∑' p : GasAllowedPair (G := G) L L, pairProbability π π p * F p.1.val.val * H p.2.val.val) =
      expectation π F * expectation π H := by
  have he : (fun p : GasAllowedPair (G := G) L L =>
      pairProbability π π p * F p.1.val.val * H p.2.val.val) =
      fun p => (probability π p.1 * F p.1.val.val) *
        (probability π p.2 * H p.2.val.val) := by
    funext p
    dsimp [pairProbability]
    ring
  rw [he,← tsum_mul_tsum_of_summable_norm hF.norm hH.norm]
  rfl

/-- Product-law probabilities are summable and have total mass one. -/
theorem pairProbability_summable (π : Law z L) :
    Summable (pairProbability π π) := by
  exact (probability_summable π).mul_of_nonneg (probability_summable π)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)

theorem pairProbability_sum (π : Law z L) : ∑' p, pairProbability π π p = 1 := by
  change (∑' p : GasAllowedPair (G := G) L L, probability π p.1 * probability π p.2) = 1
  rw [← tsum_mul_tsum_of_summable_norm
    (probability_summable π).norm (probability_summable π).norm, probability_sum]
  ring

/-- Bounded joint integrands are summable under the independent law. -/
theorem pair_summable_of_bounded (π : Law z L)
    (f : GasAllowedPair (G := G) L L → ℝ) {K : ℝ}
    (hf : ∀ p, |f p| ≤ K) :
    Summable fun p => pairProbability π π p * f p := by
  apply Summable.of_norm_bounded ((pairProbability_summable π).mul_right K)
  intro p
  have hp : 0 ≤ pairProbability π π p := by
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp] using
    mul_le_mul_of_nonneg_left (hf p) hp

/-- Covariance as half the two-copy signed difference product, the proof of Proposition 6.9 [`prop:pi_decay`]. -/
theorem covariance_pair_identity (π : Law z L) (F H : Finset G.Carrier → ℝ)
    {K J : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hF : ∀ X : GasAllowedFamily (G := G) L, |F X.val.val| ≤ K)
    (hH : ∀ X : GasAllowedFamily (G := G) L, |H X.val.val| ≤ J) :
    (∑' p : GasAllowedPair (G := G) L L, pairProbability π π p *
      ((F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val))) =
      2 * (expectation π (fun X => F X * H X) - expectation π F * expectation π H) := by
  have hFH (X : GasAllowedFamily (G := G) L) : |F X.val.val * H X.val.val| ≤ K*J := by
    rw [abs_mul]
    exact mul_le_mul (hF X) (hH X) (abs_nonneg _) hK
  have hf := signed_summable_of_bounded π F hF
  have hh := signed_summable_of_bounded π H hH
  have hfh := signed_summable_of_bounded π (fun X => F X * H X) hFH
  have hconst := signed_summable_of_bounded π (fun _ => (1:ℝ)) (K := 1) (fun _ => by simp)
  have econst : expectation π (fun _ => (1:ℝ)) = 1 := by
    simpa [expectation] using probability_sum π
  let a : GasAllowedPair (G := G) L L → ℝ := fun p =>
    pairProbability π π p * (F p.1.val.val * H p.1.val.val)
  let b : GasAllowedPair (G := G) L L → ℝ := fun p =>
    pairProbability π π p * F p.1.val.val * H p.2.val.val
  let c : GasAllowedPair (G := G) L L → ℝ := fun p =>
    pairProbability π π p * H p.1.val.val * F p.2.val.val
  let d : GasAllowedPair (G := G) L L → ℝ := fun p =>
    pairProbability π π p * (F p.2.val.val * H p.2.val.val)
  have ha : Summable a := pair_summable_of_bounded π _ (fun p => hFH p.1)
  have hd : Summable d := pair_summable_of_bounded π _ (fun p => hFH p.2)
  have hb : Summable b := by
    convert pair_summable_of_bounded π
      (fun p => F p.1.val.val * H p.2.val.val)
      (fun p => by rw [abs_mul]; exact mul_le_mul (hF p.1) (hH p.2) (abs_nonneg _) hK) using 1
    funext p
    dsimp [b]
    ring
  have hc : Summable c := by
    convert pair_summable_of_bounded π
      (fun p => H p.1.val.val * F p.2.val.val)
      (fun p => by rw [abs_mul]; exact mul_le_mul (hH p.1) (hF p.2) (abs_nonneg _) hJ) using 1
    funext p
    dsimp [c]
    ring
  have ea : ∑' p, a p = expectation π (fun X => F X * H X) := by
    simpa only [mul_one,econst] using pair_product π (fun X => F X * H X) (fun _ => 1) hfh hconst
  have ed : ∑' p, d p = expectation π (fun X => F X * H X) := by
    simpa only [mul_one,one_mul,econst] using pair_product π (fun _ => 1) (fun X => F X * H X) hconst hfh
  have eb : ∑' p, b p = expectation π F * expectation π H := pair_product π F H hf hh
  have ec : ∑' p, c p = expectation π H * expectation π F := pair_product π H F hh hf
  have he : (fun p : GasAllowedPair (G := G) L L => pairProbability π π p *
      ((F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val))) =
      fun p => a p - b p - c p + d p := by
    funext p
    dsimp [a,b,c,d]
    ring
  rw [he,((ha.sub hb).sub hc).tsum_add hd,(ha.sub hb).tsum_sub hc,ha.tsum_sub hb,ea,eb,ec,ed]
  ring

/-- `prop:pi_decay#covariance-bound`: two independent copies of one gas
and bounded observables determined by A and B (the proof of Proposition 6.9 [`prop:pi_decay`]).
The bound holds on arbitrary full-type spaces with their normalized laws. -/
theorem switchingCovariance (π : Law z L) (A B : Set G.Carrier)
    (F H : Finset G.Carrier → ℝ) (hF : ObservableOn A F) (hH : ObservableOn B H)
    (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hFb : ∀ X : GasAllowedFamily (G := G) L, |F X.val.val| ≤ K)
    (hHb : ∀ X : GasAllowedFamily (G := G) L, |H X.val.val| ≤ J) :
    |expectation π (fun X => F X * H X) - expectation π F * expectation π H| ≤
      2*K*J * ∑' p : GasAllowedPair (G := G) L L,
        if covarianceEvent A B p then pairProbability π π p else 0 := by
  let v := fun p : GasAllowedPair (G := G) L L =>
    (F p.1.val.val - F p.2.val.val) * (H p.1.val.val - H p.2.val.val)
  have hv (p) : |v p| ≤ 4*K*J := by
    have h₁ : |F p.1.val.val - F p.2.val.val| ≤ 2*K :=
      (abs_sub _ _).trans (by linarith [hFb p.1,hFb p.2])
    have h₂ : |H p.1.val.val - H p.2.val.val| ≤ 2*J :=
      (abs_sub _ _).trans (by linarith [hHb p.1,hHb p.2])
    dsimp [v]
    rw [abs_mul]
    nlinarith [mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity : 0 ≤ 2*K)]
  let a := fun p : GasAllowedPair (G := G) L L =>
    if covarianceEvent A B p then pairProbability π π p * v p else 0
  let b := fun p : GasAllowedPair (G := G) L L =>
    if covarianceEvent A B p then 0 else pairProbability π π p * v p
  have ha : Summable a := by
    convert pair_summable_of_bounded π
      (fun p => if covarianceEvent A B p then v p else 0)
      (K := 4*K*J) (fun p => by split_ifs; exact hv p; simpa using mul_nonneg (by positivity : 0 ≤ 4*K) hJ) using 1
    funext p
    dsimp [a]
    split_ifs <;> simp
  have hb : Summable b := by
    convert pair_summable_of_bounded π
      (fun p => if covarianceEvent A B p then 0 else v p)
      (K := 4*K*J) (fun p => by split_ifs; simpa using mul_nonneg (by positivity : 0 ≤ 4*K) hJ; exact hv p) using 1
    funext p
    dsimp [b]
    split_ifs <;> simp
  have hid : (∑' p, a p) =
      2*(expectation π (fun X => F X * H X) - expectation π F * expectation π H) := by
    have he : (fun p => pairProbability π π p * v p) = fun p => a p + b p := by
      funext p
      dsimp [a,b]
      split_ifs <;> simp
    have hc := covariance_pair_identity π F H hK hJ hFb hHb
    change (∑' p, pairProbability π π p * v p) = _ at hc
    rw [he,ha.tsum_add hb] at hc
    have hb0 : ∑' p, b p = 0 := covariance_complement π A B F H hF hH
    simpa only [hb0,add_zero] using hc
  let e := fun p : GasAllowedPair (G := G) L L =>
    if covarianceEvent A B p then pairProbability π π p else 0
  have he : Summable e := (pairProbability_summable π).of_nonneg_of_le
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
  have hab : |∑' p, a p| ≤ (∑' p, e p)*(4*K*J) := by
    have hbound : ∀ p, ‖a p‖ ≤ e p * (4*K*J) := by
      intro p
      have hp : 0 ≤ pairProbability π π p := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      dsimp [a,e]
      split_ifs
      · simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp] using
          mul_le_mul_of_nonneg_left (hv p) hp
      · simp
    simpa only [Real.norm_eq_abs,tsum_mul_right] using
      tsum_of_norm_bounded (he.mul_right (4*K*J)).hasSum hbound
  rw [hid,abs_mul] at hab
  norm_num at hab
  change _ ≤ 2*K*J * ∑' p, e p
  nlinarith

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas


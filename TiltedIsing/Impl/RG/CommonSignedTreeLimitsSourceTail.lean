-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import Mathlib.Tactic

/-! # Uniform tails at fixed positive source order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped ENNReal Topology

/-- The discarded part of a sourced kernel. The spatial cutoff uses the
joined tree length of the field sites and the ordered source anchors,
at the same scale as its weighted mass. It acts on the full coefficient. -/
@[expose] noncomputable def sourceTruncationTail (U : SourceWord → Raw)
    (s : ℝ) (N : ℕ) : SourceWord → Raw :=
  fun e n a x =>
    if n ≤ N ∧ conditionalRGPositionTreeLength s
        (Fin.append x (anchor ∘ fun i : Fin e.length => e.get i)) ≤ N then 0
    else U e n a x

private theorem joinedLength_get_eq {n k : ℕ} (s : ℝ) (x : Fin n → Pt)
    (e : SourceWord) (v : Fin k → CoefficientRgEdge) (hk : e.length = k)
    (hv : ∀ i : Fin e.length, e.get i = v (Fin.cast hk i)) :
    conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e.get)) =
      conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ v)) := by
  subst k
  have he : e.get = v := funext hv
  rw [he]

/-- A fixed source order uses the original joint anchored norm. Both
cutoff losses are paid by the two reserves, uniformly in the pinned
source position and in the number of retained field legs. -/
theorem sourceTruncationTail_jointMass_le_of_reserve (U : SourceWord → Raw)
    (N m : ℕ) {κ κWide b bWide s : ℝ}
    (hκ : κ ≤ κWide) (hb : 0 ≤ b) (hbWide : 0 < bWide) (hbb : b ≤ bWide) (hs : 0 < s) :
    (∑' n, jointSectorMass (sourceTruncationTail U s N) κ b s n m) ≤
      ENNReal.ofReal ((b / bWide) ^ N + Real.exp ((κ - κWide) * N)) *
        (∑' n, jointSectorMass U κWide bWide s n m) := by
  classical
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  unfold jointSectorMass
  simp only [ENNReal.mul_iSup, ← ENNReal.tsum_mul_left]
  refine iSup_mono fun y => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x => ?_
  let t := conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e.val))
  let v := ‖U (List.ofFn e.val) n a x‖
  have htail : sourceTruncationTail U s N (List.ofFn e.val) n a x =
      if n ≤ N ∧ t ≤ N then 0 else U (List.ofFn e.val) n a x := by
    unfold sourceTruncationTail
    rw [joinedLength_get_eq s x (List.ofFn e.val) e.val List.length_ofFn (List.get_ofFn e.val)]
  rw [htail]
  by_cases hkeep : n ≤ N ∧ t ≤ N
  · simp [hkeep]
  rw [ite_eq_right hkeep]
  have ht : 0 ≤ t := conditionalRGPositionTreeLength_nonneg _ _
  have hq₀ : 0 ≤ b / bWide := div_nonneg hb hbWide.le
  have hq₁ : b / bWide ≤ 1 := (div_le_one hbWide).mpr hbb
  have hsp : Real.exp ((κ - κWide) * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκ) ht)
  have hrate : (b / bWide) ^ n * Real.exp ((κ - κWide) * t) ≤
      (b / bWide) ^ N + Real.exp ((κ - κWide) * N) := by
    by_cases hn : n ≤ N
    · have htN : (N : ℝ) ≤ t := le_of_not_ge (fun htN => hkeep ⟨hn, htN⟩)
      calc
        _ ≤ Real.exp ((κ - κWide) * t) :=
          mul_le_of_le_one_left (Real.exp_nonneg _) (pow_le_one₀ hq₀ hq₁)
        _ ≤ Real.exp ((κ - κWide) * N) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htN (sub_nonpos.mpr hκ))
        _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hq₀ _)
    · calc
        _ ≤ (b / bWide) ^ n := mul_le_of_le_one_right (pow_nonneg hq₀ _) hsp
        _ ≤ (b / bWide) ^ N := pow_le_pow_of_le_one hq₀ hq₁ (le_of_not_ge hn)
        _ ≤ _ := le_add_of_nonneg_right (Real.exp_nonneg _)
  let w (κ b : ℝ) := v * (b ^ n / n.factorial) *
    s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a * Real.exp (κ * t)
  change ENNReal.ofReal (w κ b) ≤
    ENNReal.ofReal ((b / bWide) ^ N + Real.exp ((κ - κWide) * N)) * ENNReal.ofReal (w κWide bWide)
  have hw : w κ b = ((b / bWide) ^ n * Real.exp ((κ - κWide) * t)) * w κWide bWide := by
    have hdegree : (b / bWide) ^ n * bWide ^ n = b ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ hbWide.ne']
    have hspace : Real.exp ((κ - κWide) * t) * Real.exp (κWide * t) = Real.exp (κ * t) := by
      rw [← Real.exp_add, sub_mul, sub_add_cancel]
    dsimp only [w]
    calc
      _ = v * (((b / bWide) ^ n * bWide ^ n) * (n.factorial : ℝ)⁻¹) *
          s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
          (Real.exp ((κ - κWide) * t) * Real.exp (κWide * t)) := by rw [hdegree, hspace, div_eq_mul_inv]
      _ = _ := by simp only [div_eq_mul_inv]; ring
  rw [hw, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (b / bWide) ^ N + Real.exp ((κ - κWide) * N))]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hrate (by dsimp only [w, v]; positivity))

/-- The source order and pinned position cost no cutoff-dependent
constant. With strict reserves a single cutoff works for the whole
bounded family at that order. -/
theorem eventually_sourceTruncationTail_jointMass_lt_of_reserve
    (m : ℕ) {κ κWide b bWide s B ε : ℝ}
    (hκ : κ < κWide) (hb : 0 ≤ b) (hbWide : b < bWide) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ U : SourceWord → Raw,
      (∑' n, jointSectorMass U κWide bWide s n m) ≤ ENNReal.ofReal B →
      (∑' n, jointSectorMass (sourceTruncationTail U s N) κ b s n m) < ENNReal.ofReal ε := by
  have hb' := hb.trans_lt hbWide
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hb'.le)
    ((div_lt_one hb').mpr hbWide)
  have ht : Tendsto (fun N : ℕ => Real.exp ((κ - κWide) * (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hκ))
  have hrate : Tendsto
      (fun N : ℕ => ((b / bWide) ^ N + Real.exp ((κ - κWide) * N)) * max B 0) atTop (𝓝 0) := by
    simpa only [zero_add, zero_mul] using (hd.add ht).mul_const (max B 0)
  filter_upwards [(tendsto_order.1 hrate).2 ε hε] with N hN
  intro U hU
  refine (sourceTruncationTail_jointMass_le_of_reserve U N m hκ.le hb hb' hbWide.le hs).trans_lt ?_
  calc
    _ ≤ ENNReal.ofReal ((b / bWide) ^ N + Real.exp ((κ - κWide) * N)) *
        ENNReal.ofReal (max B 0) :=
      mul_le_mul_right (hU.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff hε]
      exact hN

end TiltedIsing.Impl.RG.Packet3

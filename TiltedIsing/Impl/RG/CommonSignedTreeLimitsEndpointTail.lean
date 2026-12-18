-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteInputSpace
public import TiltedIsing.Impl.RG.JetKernelTruncation

import Mathlib.Tactic

/-! # Uniform endpoint tails across a degree and spatial reserve

The second namespace block is the file of the same name (uniform removal of the endpoint
degree and range cutoffs), merged verbatim: the two files had the same module name and
disjoint declarations. -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped ENNReal Topology

/-- The ratio of the two coefficient weights factors into the degree ratio
and the spatial exponential at the same engineering scale. -/
theorem JetKernel.coefficientNormMass_eq_mul_of_reserve {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {κ κWide ρ ρWide s : ℝ}
    (hρ : 0 ≤ ρ) (hWide : 0 < ρWide) (i) :
    K.coefficientNormMass κ ρ s i =
      ENNReal.ofReal ((ρ / ρWide) ^ (i.1 + 2) *
        Real.exp ((κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val))) *
      K.coefficientNormMass κWide ρWide s i := by
  have hdegree : (ρ / ρWide) ^ (i.1 + 2) * ρWide ^ (i.1 + 2) = ρ ^ (i.1 + 2) := by
    rw [← mul_pow, div_mul_cancel₀ _ hWide.ne']
  have hspace :
      Real.exp ((κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val)) *
        jetPositionWeight κWide s i.2.2.val = jetPositionWeight κ s i.2.2.val := by
    unfold jetPositionWeight
    rw [← Real.exp_add, sub_mul, sub_add_cancel]
  rw [JetKernel.coefficientNormMass, JetKernel.coefficientNormMass]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (ρ / ρWide) ^ (i.1 + 2))]
  rw [show ρ ^ (i.1 + 2) = _ from hdegree.symm]
  rw [show jetPositionWeight κ s i.2.2.val = _ from hspace.symm]
  rw [mul_assoc ((ρ / ρWide) ^ (i.1 + 2)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (ρ / ρWide) ^ (i.1 + 2))]
  rw [show ‖K.value (i.1 + 2) i.2.1 i.2.2.val‖ *
      (s ^ jetWordOrder i.2.1 *
        (Real.exp ((κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val)) *
          jetPositionWeight κWide s i.2.2.val)) =
      Real.exp ((κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val)) *
        (‖K.value (i.1 + 2) i.2.1 i.2.2.val‖ *
          (s ^ jetWordOrder i.2.1 * jetPositionWeight κWide s i.2.2.val)) from by ring]
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ac_rfl

/-- A simultaneous degree and range cutoff has a relative error bounded
by the sum of the two reserve factors, uniformly over the wide input ball.
The two weights use the same shell scale. -/
theorem JetKernel.truncationTail_normAt_le_of_reserve {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (N : ℕ) {κ κWide ρ ρWide s : ℝ}
    (hκ : κ ≤ κWide) (hρ : 0 ≤ ρ) (hρle : ρ ≤ ρWide) (hWide : 0 < ρWide)
    (hs : 0 ≤ s) :
    (K.truncationTail N).normAt κ ρ s ≤
      ENNReal.ofReal ((ρ / ρWide) ^ N +
        Real.exp ((κ - κWide) * Real.sqrt (s * N))) * K.normAt κWide ρWide s := by
  classical
  rw [(K.truncationTail N).normAt_eq_coefficientMass, K.normAt_eq_coefficientMass,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : i.1 + 2 ≤ N ∧ (jetPositionDiameter i.2.2.val : ℝ) ≤ N
  · simp [JetKernel.coefficientNormMass, JetKernel.truncationTail, hi]
  have he : (K.truncationTail N).coefficientNormMass κ ρ s i =
      K.coefficientNormMass κ ρ s i := by
    simp only [JetKernel.coefficientNormMass, JetKernel.truncationTail, ite_eq_right hi]
  rw [he, K.coefficientNormMass_eq_mul_of_reserve (κWide := κWide) hρ hWide]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have hq₀ : 0 ≤ ρ / ρWide := div_nonneg hρ hWide.le
  have hq₁ : ρ / ρWide ≤ 1 := (div_le_one hWide).mpr hρle
  have hexp : Real.exp ((κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκ)
      (Real.sqrt_nonneg _))
  by_cases hn : i.1 + 2 ≤ N
  · have hd : (N : ℝ) ≤ jetPositionDiameter i.2.2.val :=
      le_of_not_ge (fun hd => hi ⟨hn, hd⟩)
    have hsp := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)
    calc
      _ ≤ Real.exp ((κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val)) :=
        mul_le_of_le_one_left (Real.exp_nonneg _) (pow_le_one₀ hq₀ hq₁)
      _ ≤ Real.exp ((κ - κWide) * Real.sqrt (s * N)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsp (sub_nonpos.mpr hκ))
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hq₀ _)
  · calc
      _ ≤ (ρ / ρWide) ^ (i.1 + 2) := mul_le_of_le_one_right (pow_nonneg hq₀ _) hexp
      _ ≤ (ρ / ρWide) ^ N := pow_le_pow_of_le_one hq₀ hq₁ (le_of_not_ge hn)
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_nonneg _)

/-- The new input budget controls the discarded coefficients uniformly:
one cutoff works on the entire bounded set at the wider weights. -/
theorem JetKernel.eventually_truncationTail_normAt_lt_of_reserve
    {p : Fin 2 → ℝ × ℝ} {κ κWide ρ ρWide s B ε : ℝ}
    (hκ : κ < κWide) (hρ : 0 ≤ ρ) (hρle : ρ < ρWide) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : JetKernel p, K.normAt κWide ρWide s ≤ ENNReal.ofReal B →
      (K.truncationTail N).normAt κ ρ s < ENNReal.ofReal ε := by
  have hWide := hρ.trans_lt hρle
  have hdegree := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ hWide.le)
    ((div_lt_one hWide).mpr hρle)
  have hscale : Tendsto (fun N : ℕ => s * (N : ℝ)) atTop atTop :=
    ((tendsto_const_mul_atTop_of_pos hs).mpr tendsto_id).comp tendsto_natCast_atTop_atTop
  have hspace : Tendsto (fun N : ℕ => Real.exp ((κ - κWide) * Real.sqrt (s * N))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Real.tendsto_sqrt_atTop.comp hscale).const_mul_atTop_of_neg (sub_neg.mpr hκ))
  have hrate : Tendsto
      (fun N : ℕ => ((ρ / ρWide) ^ N + Real.exp ((κ - κWide) * Real.sqrt (s * N))) *
        max B 0) atTop (𝓝 0) := by
    simpa only [zero_add, zero_mul] using (hdegree.add hspace).mul_const (max B 0)
  filter_upwards [(tendsto_order.1 hrate).2 ε hε] with N hN
  intro K hK
  have hf : 0 ≤ (ρ / ρWide) ^ N + Real.exp ((κ - κWide) * Real.sqrt (s * N)) :=
    by positivity
  refine (K.truncationTail_normAt_le_of_reserve N hκ.le hρ hρle.le hWide hs.le).trans_lt ?_
  calc
    _ ≤ ENNReal.ofReal ((ρ / ρWide) ^ N + Real.exp ((κ - κWide) * Real.sqrt (s * N))) *
        ENNReal.ofReal (max B 0) :=
      mul_le_mul_right (hK.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul hf, ENNReal.ofReal_lt_ofReal_iff hε]
      exact hN

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped ENNReal Topology

private theorem coefficientMass_change_weights {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {κ κWide b bWide s : ℝ} (hb : 0 < b) (hbWide : 0 < bWide)
    (hs : 0 < s)
    (i : Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)) :
    K.coefficientNormMass κ b s i =
      ENNReal.ofReal ((b / bWide) ^ (i.1 + 2) *
        Real.exp ((κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val))) *
      K.coefficientNormMass κWide bWide s i := by
  have hdegree : b ^ (i.1 + 2) = (b / bWide) ^ (i.1 + 2) * bWide ^ (i.1 + 2) := by
    rw [← mul_pow, div_mul_cancel₀ _ hbWide.ne']
  simp only [JetKernel.coefficientNormMass, jetPositionWeight, hdegree]
  rw [show κ * Real.sqrt (s * jetPositionDiameter i.2.2.val) =
    (κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val) +
      κWide * Real.sqrt (s * jetPositionDiameter i.2.2.val) by ring, Real.exp_add]
  have hqpower : 0 ≤ (b / bWide) ^ (i.1 + 2) := by positivity
  have hbpower : 0 ≤ bWide ^ (i.1 + 2) := by positivity
  simp only [ENNReal.ofReal_mul, norm_nonneg, Real.exp_nonneg, hqpower, hbpower,
    mul_nonneg hqpower hbpower, show 0 ≤ s ^ jetWordOrder i.2.1 from by positivity]
  ac_rfl

/-- Both weight reserves pay for the actual hard coefficient cutoff.
A degree failure pays a geometric factor and a range failure pays a
stretched exponential factor. The resulting bound is uniform over
every bounded ball in the wider norm. -/
theorem JetKernel.truncationTail_normAt_le_of_weight_reserve {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (N : ℕ) {κ κWide b bWide s : ℝ} (hκ : κ < κWide)
    (hb : 0 < b) (hbWide : b < bWide) (hs : 0 < s) :
    (K.truncationTail N).normAt κ b s ≤
      ENNReal.ofReal ((b / bWide) ^ N + Real.exp ((κ - κWide) * Real.sqrt (s * N))) *
        K.normAt κWide bWide s := by
  let q := b / bWide
  have hbw : 0 < bWide := hb.trans hbWide
  have hq : 0 ≤ q := (div_pos hb hbw).le
  have hq1 : q ≤ 1 := ((div_lt_one hbw).mpr hbWide).le
  rw [(K.truncationTail N).normAt_eq_coefficientMass, K.normAt_eq_coefficientMass,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : i.1 + 2 ≤ N ∧ (jetPositionDiameter i.2.2.val : ℝ) ≤ N
  · simp [JetKernel.coefficientNormMass, JetKernel.truncationTail, hi]
  have heq : (K.truncationTail N).coefficientNormMass κ b s i =
      K.coefficientNormMass κ b s i := by
    simp only [JetKernel.coefficientNormMass, JetKernel.truncationTail, ite_eq_right hi]
  rw [heq, coefficientMass_change_weights K hb hbw hs]
  gcongr
  change q ^ (i.1 + 2) * Real.exp ((κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val)) ≤ _
  have hdiff : κ - κWide ≤ 0 := sub_nonpos.mpr hκ.le
  have hpow : q ^ (i.1 + 2) ≤ 1 := pow_le_one₀ hq hq1
  have hexp : Real.exp ((κ - κWide) * Real.sqrt (s * jetPositionDiameter i.2.2.val)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hdiff (Real.sqrt_nonneg _))
  by_cases hd : i.1 + 2 ≤ N
  · have hrange : (N : ℝ) ≤ jetPositionDiameter i.2.2.val :=
      (lt_of_not_ge (fun h => hi ⟨hd, h⟩)).le
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrange hs.le)) hdiff)
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) hpow).trans
      (he.trans (le_add_of_nonneg_left (pow_nonneg hq _)))
  · have hd' : N ≤ i.1 + 2 := (lt_of_not_ge hd).le
    have he := pow_le_pow_of_le_one hq hq1 hd'
    exact (mul_le_of_le_one_right (pow_nonneg hq _) hexp).trans
      (he.trans (le_add_of_nonneg_right (Real.exp_nonneg _)))

/-- The bound for the discarded coefficient mass tends to zero with the
cutoff, at fixed positive scale and strict reserves in the two weights. -/
theorem tendsto_endpointTail_factor {κ κWide b bWide s : ℝ} (hκ : κ < κWide)
    (hb : 0 < b) (hbWide : b < bWide) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (b / bWide) ^ N +
      Real.exp ((κ - κWide) * Real.sqrt (s * N))) atTop (𝓝 0) := by
  have hq : ‖b / bWide‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hb (hb.trans hbWide))]
    exact (div_lt_one (hb.trans hbWide)).mpr hbWide
  have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (s * N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop hs tendsto_natCast_atTop_atTop)
  have hneg : Tendsto (fun N : ℕ => (κ - κWide) * Real.sqrt (s * N)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hκ) hsqrt
  simpa only [zero_add, Function.comp_apply] using hpow.add (Real.tendsto_exp_atBot.comp hneg)

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactSeriesLimit
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Signed uniform comparison of the contact series -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Common summable tuple envelopes permit subtraction of the two signed
contact series before taking absolute values. Both families can vary with
the period. -/
theorem nativePositionContactSeries_sub_tendsto_of_tupleEnvelope
    {ι : Type*} {l : Filter ι} {I : ℕ → Type*}
    {K : ∀ r, I r → Type*} [∀ r p, Fintype (K r p)]
    (a b : ι → ∀ r p, K r p → ℂ)
    (M : ∀ r, I r → ℝ≥0∞) (hM : (∑' r : ℕ, ∑' p, M r p) < ⊤)
    (hBound : ∀ᶠ i in l, ∀ r p,
      (∑' k, ‖a i r p k‖ₑ) ≤ M r p ∧ (∑' k, ‖b i r p k‖ₑ) ≤ M r p)
    (hRow : ∀ r p k, Tendsto (fun i => a i r p k - b i r p k) l (𝓝 0)) :
    Tendsto (fun i =>
      (∑' r : ℕ, ∑' p, ∑' k, a i r p k) - ∑' r : ℕ, ∑' p, ∑' k, b i r p k)
      l (𝓝 0) := by
  have hDouble : (∑' r : ℕ, ∑' p, 2 * M r p) < ⊤ := by
    simp_rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) hM
  have hLim := nativePositionContactSeries_tendsto_of_tupleEnvelope
    (fun i r p k => a i r p k - b i r p k) (fun _ _ _ => 0) (fun r p => 2 * M r p) hDouble
    (hBound.mono fun i hi r p => by
      refine (ENNReal.tsum_le_tsum fun k => show ‖a i r p k - b i r p k‖ₑ ≤ ‖a i r p k‖ₑ + ‖b i r p k‖ₑ from enorm_sub_le).trans ?_
      rw [ENNReal.tsum_add, two_mul]
      exact add_le_add (hi r p).1 (hi r p).2) hRow
  simp only [tsum_zero] at hLim
  refine hLim.congr' ?_
  filter_upwards [hBound] with i hi
  have hSingle (r : ℕ) : (∑' p, M r p) < ⊤ :=
    (ENNReal.le_tsum (f := fun n => ∑' p, M n p) r).trans_lt hM
  have h₂ (f : ∀ r p, K r p → ℂ) (hf : ∀ r p, (∑' k, ‖f r p k‖ₑ) ≤ M r p)
      (r : ℕ) : Summable fun p => ∑' k, f r p k :=
    (tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum fun p => enorm_tsum_le_tsum_enorm.trans (hf r p)).trans_lt
        (hSingle r)).ne).of_norm
  have h₁ (f : ∀ r p, K r p → ℂ) (hf : ∀ r p, (∑' k, ‖f r p k‖ₑ) ≤ M r p) :
      Summable fun r => ∑' p, ∑' k, f r p k :=
    (tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum fun r => enorm_tsum_le_tsum_enorm.trans
        (ENNReal.tsum_le_tsum fun p => enorm_tsum_le_tsum_enorm.trans (hf r p))).trans_lt
        hM).ne).of_norm
  have ha := fun r p => (hi r p).1
  have hb := fun r p => (hi r p).2
  rw [← (h₁ (a i) ha).tsum_sub (h₁ (b i) hb)]
  congr 1
  funext r
  rw [← (h₂ (a i) ha r).tsum_sub (h₂ (b i) hb r)]
  congr 1
  funext p
  simp only [tsum_fintype, Finset.sum_sub_distrib]

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStepHistory

import TiltedIsing.Impl.RG.JetKernelNormSummability

/-! # Fitting certificates on the finite-norm jet carrier -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Every finite-norm jet kernel sums to its symbol in the order required
by the fitting certificate. The finite jet sum is inside the spatial series. -/
theorem hasSum_anchored_symbol_of_finiteAt {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    {κ b s : ℝ} (hK : K.FiniteAt κ b s) (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (k : ℕ) (a : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) :
    HasSum (fun x : RGAnchoredPositionTuple k =>
      ∑ m : Fin (k + 1) → JetMultiIndex, K.value (k + 1) (fun i => (a i, m i)) x.val *
        jetSymbolPhase a q x.val * jetWordMultiplier a m q) (K.symbol k a q) := by
  classical
  cases k with
  | zero =>
    have hz (m : Fin 1 → JetMultiIndex) (x : RGAnchoredPositionTuple 0) :
        K.value 1 (fun i => (a i, m i)) x.val = 0 :=
      K.support 1 _ (fun h => (by decide : ¬ 2 ≤ (1 : ℕ)) h.1) x.val
    simp only [JetKernel.symbol, hz, zero_mul, Finset.sum_const_zero, tsum_zero]
    exact hasSum_zero
  | succ k =>
    let f (m : Fin (k + 1 + 1) → JetMultiIndex) (x : RGAnchoredPositionTuple (k + 1)) :=
      K.value (k + 1 + 1) (fun i => (a i, m i)) x.val * jetSymbolPhase a q x.val
    have hf (m : Fin (k + 1 + 1) → JetMultiIndex) : Summable (f m) := by
      apply Summable.of_norm
      refine (hK.pinned_summable hκ hb hs k (fun i => (a i, m i))).congr ?_
      intro x
      simp only [f, norm_mul, jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hasSum_sum (s := Finset.univ) (fun m _ => (hf m).hasSum.mul_right _)

/-- For a finite-norm kernel the fitting condition is the literal
symbol identity on the full prescribed domain and chart membership. -/
theorem fits_iff_symbol_of_finiteAt {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    {κ b s : ℝ} (hK : K.FiniteAt κ b s) (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (C : Set SourceRGRawKernel) (Ω : (k : ℕ) → Set (Fin (k + 1) → ℝ × ℝ))
    (R : SymbolFamily) :
    Fits C Ω R K.value ↔
      K.value ∈ C ∧ ∀ k (a : Fin (k + 1) → Fin 4) q, q ∈ Ω k →
        K.symbol k a q = R (k + 1) a q := by
  constructor
  · rintro ⟨hc, hr⟩
    exact ⟨hc, fun k a q hq =>
      (hasSum_anchored_symbol_of_finiteAt hK hκ hb hs k a q).unique (hr k a q hq)⟩
  · rintro ⟨hc, hr⟩
    refine ⟨hc, fun k a q hq => ?_⟩
    rw [← hr k a q hq]
    exact hasSum_anchored_symbol_of_finiteAt hK hκ hb hs k a q

end TiltedIsing.Impl.RG.Packet3

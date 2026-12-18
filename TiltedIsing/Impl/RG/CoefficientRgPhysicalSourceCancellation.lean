-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalization

/-! # First-difference estimate for a localized source slot -/

public section

namespace TiltedIsing.Impl.RG

/-- Testing a localized remainder is exactly testing the original bilinear
against the test function minus its value at the source site. This identity
uses absolute summability of the original coefficient and its pairing
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceBilinearRemainder_pairing_eq_of_summable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {k : (Fin 2 → ℤ × ℤ) → ℂ} (hk : Summable k)
    (f : (Fin 2 → ℤ × ℤ) → E)
    (hf : Summable fun x => k x • f x) :
    (∑' x, (k x - sourceBilinearLocal k x) • f x) =
      ∑' x, k x • (f x - f 0) := by
  classical
  have hl (x) : sourceBilinearLocal k x • f x = if x = 0 then (∑' y, k y) • f 0 else 0 := by
    by_cases hx : x = 0
    · subst x
      simp [sourceBilinearLocal]
    · simp [sourceBilinearLocal, hx]
  have hls : Summable fun x => sourceBilinearLocal k x • f x := by
    simp_rw [hl]
    apply summable_of_ne_finset_zero (s := {0})
    intro x hx
    exact if_neg (fun he => hx (Finset.mem_singleton.mpr he))
  simp_rw [sub_smul, smul_sub]
  rw [hf.tsum_sub hls, hf.tsum_sub (hk.smul_const (f 0)), hk.tsum_smul_const]
  simp_rw [hl]
  rw [tsum_ite_eq]

/-- A first-difference estimate on a contraction test function controls the
localized pairing by the weighted first moment. The test function can take
values in the weighted output space, allowing the bound to retain the full
norm of the external-position sum (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceBilinearRemainder_pairing_le_of_firstDifference
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {κ s A : ℝ}
    {k : (Fin 2 → ℤ × ℤ) → ℂ} (hk : Summable k)
    (hm : Summable fun x => sourceBilinearMomentWeight κ s x * ‖k x‖)
    (f : (Fin 2 → ℤ × ℤ) → E)
    (hf : ∀ x, ‖f x - f 0‖ ≤ A * sourceBilinearMomentWeight κ s x) :
    ‖∑' x, (k x - sourceBilinearLocal k x) • f x‖ ≤
      A * ∑' x, sourceBilinearMomentWeight κ s x * ‖k x‖ := by
  have hb (x) : ‖k x • (f x - f 0)‖ ≤ A * (sourceBilinearMomentWeight κ s x * ‖k x‖) := by
    rw [norm_smul]
    calc
      ‖k x‖ * ‖f x - f 0‖ ≤ ‖k x‖ * (A * sourceBilinearMomentWeight κ s x) :=
        mul_le_mul_of_nonneg_left (hf x) (norm_nonneg (k x))
      _ = _ := by ac_rfl
  have hg := (hm.mul_left A).of_nonneg_of_le (fun x => norm_nonneg (k x • (f x - f 0))) hb
  have hpair : Summable fun x => k x • f x := by
    have hdiff : Summable (fun x => k x • (f x - f 0)) := hg.of_norm
    exact (hdiff.add (hk.smul_const (f 0))).congr fun x => by
      rw [smul_sub, sub_add_cancel]
  rw [sourceBilinearRemainder_pairing_eq_of_summable hk f hpair, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hg).trans (hg.tsum_le_tsum hb (hm.mul_left A))

/-! ## Statement

The source site is the origin in the relative coordinates of
`sourceBilinearLocal`. Its coefficient is the full zero-momentum jet.
Subtracting it replaces the contraction test at each bilinear position by
its difference from the test at the source. The last bound uses the scale
and position weight in `sourceBilinearMomentWeight`. Verifying the first
difference on the physical contraction test is a separate estimate.
-/

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Projecting the absolutely summable planar source tails -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

/-- The signed sum on each quotient fibre is absolutely convergent. Its
weighted total mass fits the original all-position tail bound. The degree
test excludes planar supports that lose a generator on projection. The
unit phases can vary with the individual lifts and input labels
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarTail_projectedMass_le
    {I O : Type*} (project : Finset FieldOccurrence → O) (degree : O → ℕ)
    (row phase : I → Finset FieldOccurrence → ℂ) (hphase : ∀ i S, ‖phase i S‖ ≤ 1)
    {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    let key (x : I × Finset FieldOccurrence) := project x.2
    let entry (x : I × Finset FieldOccurrence) :=
      if x.2.card = degree (key x) then phase x.1 x.2 * row x.1 x.2 else 0
    (∑' i, ∑' S, ENNReal.ofReal (q ^ S.card * ‖row i S‖)) ≤ B →
    (∀ U : O, Summable (fun x : key ⁻¹' {U} => ‖entry x.val‖)) ∧
    (∑' U : O, ENNReal.ofReal (q ^ degree U * ‖∑' x : key ⁻¹' {U}, entry x.val‖)) ≤ B := by
  intro key entry hmass
  let f (x : I × Finset FieldOccurrence) := ENNReal.ofReal (q ^ x.2.card * ‖row x.1 x.2‖)
  have hf : (∑' x, f x) ≤ B := by
    rw [ENNReal.tsum_prod']
    exact hmass
  have hmajor (U : O) (x : key ⁻¹' {U}) :
      ENNReal.ofReal (q ^ degree U * ‖entry x.val‖) ≤ f x.val := by
    have hkey : key x.val = U := x.property
    unfold entry
    split_ifs with hcard
    · rw [hkey] at hcard
      rw [← hcard, norm_mul]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
      exact (mul_le_mul_of_nonneg_right (hphase _ _) (norm_nonneg _)).trans_eq (one_mul _)
    · rw [norm_zero, mul_zero, ENNReal.ofReal_zero]
      exact bot_le
  have hrow U :
      Summable (fun x : key ⁻¹' {U} => q ^ degree U * ‖entry x.val‖) ∧
      ENNReal.ofReal (∑' x : key ⁻¹' {U}, q ^ degree U * ‖entry x.val‖) ≤
        ∑' x : key ⁻¹' {U}, f x.val := by
    have hle : (∑' x : key ⁻¹' {U}, f x.val) ≤ B :=
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective f).trans hf
    have hfin : (∑' x : key ⁻¹' {U}, f x.val) ≠ ⊤ := ne_top_of_le_ne_top hB hle
    obtain ⟨hs, hb⟩ := torusFirstStep_summable_of_ofReal_le
      (fun _ => mul_nonneg (pow_nonneg hq.le _) (norm_nonneg _)) hfin
      (ENNReal.tsum_le_tsum (hmajor U))
    exact ⟨hs, (ENNReal.ofReal_le_ofReal hb).trans_eq (ENNReal.ofReal_toReal hfin)⟩
  have hs (U : O) : Summable fun x : key ⁻¹' {U} => ‖entry x.val‖ := by
    have hqU : q ^ degree U ≠ 0 := pow_ne_zero _ hq.ne'
    simpa only [← mul_assoc, inv_mul_cancel₀ hqU, one_mul] using
      ((hrow U).1.mul_left (q ^ degree U)⁻¹)
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' U : O, ∑' x : key ⁻¹' {U}, f x.val := by
      apply ENNReal.tsum_le_tsum
      intro U
      refine le_trans ?_ (hrow U).2
      rw [tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hs U)) (pow_nonneg hq.le _))
    _ = ∑' x, f x := ENNReal.tsum_fiberwise f key
    _ ≤ B := hf

end TiltedIsing.Impl.Transfer

end

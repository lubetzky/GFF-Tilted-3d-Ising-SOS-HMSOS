-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneTwoSourceImages
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumImages
import all TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedImagePointCap
import Mathlib.Tactic

/-! # The nonprincipal tail of an affine two-source vacuum sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

/-- If the prescribed separation lies within half the guaranteed period
length, every nonprincipal image spends a uniform winding factor. The
remaining half of the spatial exponent sums over the affine coset. -/
theorem vacuumPlanar_twoSourceNonprincipalTail_of_weightedMass
    {κ b lo : ℝ} (hκ : 0 < κ) (hb : 0 < b) (hlo : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : Fin 2 → ℝ × ℝ}
      (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
      (Γ : AddSubgroup Pt) (P : InfraredTorusPeriodBasis Γ) (N s : ℝ),
      0 < N → 0 < s → lo ≤ N*s →
      (∀ u, b*N*momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (e f : CoefficientRgEdge) (B : ℝ), 0 ≤ B →
      momentumNorm (rgIntegerDisplacement (anchor f - anchor e)) ≤ b*N/2 →
      let lift (γ : Γ) := (repeatedSourceImageEquiv Γ f γ).val
      let δ (γ : Γ) := coefficientRgEdgeTupleDiameter (Fin.cons e (fun _ : Fin 1 => lift γ))
      let row (γ : Γ) (i : BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U [e,lift γ] i
      (∀ γ, Summable (fun i => Real.exp (κ * Real.sqrt (s * δ γ)) * ‖row γ i‖) ∧
        (∑' i, Real.exp (κ * Real.sqrt (s * δ γ)) * ‖row γ i‖) ≤ B) →
      let read (γ : Γ) := connectedScalar g U [e,lift γ]
      Summable (fun γ : {γ : Γ // γ ≠ 0} => ‖read γ.val‖) ∧
      (∑' γ : {γ : Γ // γ ≠ 0}, ‖read γ.val‖) ≤
        B * C * Real.exp (-(κ/2) * Real.sqrt (s * (b*N/2))) := by
  obtain ⟨C, hC, hEnvelope⟩ := hmsosSampledShell_imageEnvelope_le_one_add_winding
    (κ/2) b lo (half_pos hκ) hb hlo
  refine ⟨1+C, by positivity, ?_⟩
  intro p g U Γ P N s hN hs hStop hPeriod e f B hB hClose lift δ row hRows read
  let x := anchor f - anchor e
  let L (γ : Γ) := momentumNorm (rgIntegerDisplacement (x + γ.val))
  let slow (γ : Γ) := Real.exp (-(κ/2) * Real.sqrt (s * L γ))
  let rate := Real.exp (-(κ/2) * Real.sqrt (s * (b*N/2)))
  have hSlow := hEnvelope Γ P N s hN hs hStop hPeriod x
  have hRateOne : Real.exp (-((κ/2)/2) * Real.sqrt (s * (b*N/2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos (half_pos hκ)).le) (Real.sqrt_nonneg _))
  have hMass : (∑' γ, slow γ) ≤ 1+C := hSlow.2.trans
    (add_le_add (le_refl 1) (mul_le_of_le_one_right hC.le hRateOne))
  have hRow (γ : Γ) : Summable (fun i => ‖row γ i‖) ∧
      (∑' i, ‖row γ i‖) ≤ B * Real.exp (-κ * Real.sqrt (s * L γ)) := by
    have hd : L γ ≤ δ γ := vacuumPlanar_twoSourceImage_displacement_le_diameter Γ e f γ
    have hle := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs.le)) hκ.le
    simpa only [neg_mul] using strip_image_weight (row γ) hB hle (hRows γ)
  have hBound (γ : {γ : Γ // γ ≠ 0}) : ‖read γ.val‖ ≤ (B * rate) * slow γ.val := by
    have hRead := bulkVacuumBBFRows_hasSum_of_summable g U (e := [e,lift γ.val])
      (by simp) (hRow γ.val).1
    have hLong : b*N/2 ≤ L γ.val := by
      have h := sampledMixed_coset_separation Γ P hb.le hN.le hPeriod x γ.val 0 γ.property
      simp only [ZeroMemClass.coe_zero, add_zero] at h
      change b*N ≤ L γ.val + momentumNorm (rgIntegerDisplacement x) at h
      change momentumNorm (rgIntegerDisplacement x) ≤ b*N/2 at hClose
      linarith
    have he : HasSum (row γ.val) (read γ.val) := hRead
    rw [← he.tsum_eq]
    refine (norm_tsum_le_tsum_norm (hRow γ.val).1).trans ((hRow γ.val).2.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sampledMixed_image_two_exponents κ s hκ.le hs.le hLong) hB
  have hs' : Summable (fun γ : {γ : Γ // γ ≠ 0} => slow γ.val) := hSlow.1.subtype _
  have hEnv := hs'.mul_left (B * rate)
  have hAbs := hEnv.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
  refine ⟨hAbs, (hAbs.tsum_le_tsum hBound hEnv).trans ?_⟩
  rw [tsum_mul_left]
  have hle : (∑' γ : {γ : Γ // γ ≠ 0}, slow γ.val) ≤ 1+C :=
    (tsum_comp_le_tsum_of_inj hSlow.1 (fun _ => Real.exp_nonneg _) Subtype.val_injective).trans hMass
  exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hB (Real.exp_nonneg _))).trans_eq (by ring)

end TiltedIsing.Impl.RG.Packet3

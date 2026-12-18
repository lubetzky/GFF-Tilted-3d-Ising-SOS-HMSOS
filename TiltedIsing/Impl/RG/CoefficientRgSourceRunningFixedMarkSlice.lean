-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkRetained
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickRetained
import Mathlib.Tactic

/-! # Fixed-word slices of the fixed-tuple Wick mass -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Fixing the outgoing field word gives a slice of the fixed-mark
positive mass. This lets the degree-summed bound control the coefficient
series at each word on a support-indexed disc. The factor `2 / s`
converts inverse length to inverse area in the two mass conventions. -/
theorem sourceRGOutgoingWickBasisMass_le_of_fixedMarkMasses
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {κ ρ R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {E : Finset CoefficientRgEdge} (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let s := infraredScale D.shell j
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := sourceRGSourceFreeInput D g H V j
    let input (t : CoefficientRgFiniteSource E) := sourceRGRawAdd U.value (δ t)
    let Hist := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    let row (e : Fin m → E) (h : Hist) (π : Equiv.Perm (Fin d.external))
        (u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) × (Fin d.external → JetLeg × (ℤ × ℤ))) :=
      let a := fun k => (u.2 k).1
      let y := fun k => (u.2 k).2
      s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s y (Subtype.val ∘ e) *
        ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
            (fun _ => input t) a y (π, u.1, h)) e‖
    (∀ e h π, Summable (row e h π)) →
    (∀ (e : Fin m → E) h π, Summable fun z =>
      ‖coefficientRgSourceTaylorReadout (fun t => sourceRGOutgoingWickTerm
        (sourceRGPairing D g j) d (fun _ => input t) α x (π, z, h)) e‖) ∧
    sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) d input α x ρ s
      (H.normalization j) R m ≤
      (2 / s) * (∑ e : Fin m → E, sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e) * R ^ m := by
  classical
  intro s δ U input Hist row hRow
  let I := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let lift (z : I) := (z, fun k => (α k, x k))
  have hLift : Function.Injective lift := fun z z' hz => congrArg Prod.fst hz
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let t := s ^ jetWordOrder α
  have ht : 0 < t := pow_pos hs _
  let f (e : Fin m → E) (h : Hist) (π : Equiv.Perm (Fin d.external)) (z : I) :=
    ‖coefficientRgSourceTaylorReadout (fun A => sourceRGOutgoingWickTerm
      (sourceRGPairing D g j) d (fun _ => input A) α x (π, z, h)) e‖
  have hf (e : Fin m → E) (h : Hist) (π : Equiv.Perm (Fin d.external)) :
      Summable (f e h π) ∧ t * ∑' z, f e h π z ≤ ∑' v, row e h π v := by
    have hweight : 1 ≤ sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) := by
      unfold sourceRGFixedMarkOutgoingWeight
      exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    have hle (z : I) : t * f e h π z ≤ row e h π (lift z) := by
      change t * f e h π z ≤
        t * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) * f e h π z
      rw [mul_right_comm]
      exact le_mul_of_one_le_right (mul_nonneg ht.le (norm_nonneg _)) hweight
    have hn (v) : 0 ≤ row e h π v := by
      unfold row sourceRGFixedMarkOutgoingWeight
      positivity
    have hS := ((hRow e h π).comp_injective hLift).of_nonneg_of_le
      (fun z => mul_nonneg ht.le (norm_nonneg _)) hle
    refine ⟨?_, ?_⟩
    · simpa only [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] using hS.mul_left t⁻¹
    · rw [← tsum_mul_left]
      exact (hS.tsum_le_tsum hle ((hRow e h π).comp_injective hLift)).trans
        (tsum_comp_le_tsum_of_inj (hRow e h π) hn hLift)
  refine ⟨fun e h π => (hf e h π).1, ?_⟩
  let A := ρ ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2) *
      ‖(H.normalization j)⁻¹ ^ (d.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
  let F : ℝ := d.external.factorial
  have hF : 0 < F := by unfold F; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  change (A * (t / F)) * ((∑ e, ∑ h : Hist, ∑ π, ∑' z, f e h π z) * R ^ m) ≤ _
  calc
    _ = (A / F) * (∑ e, ∑ h : Hist, ∑ π, t * ∑' z, f e h π z) * R ^ m := by
      simp only [← Finset.mul_sum]
      ring
    _ ≤ (A / F) * (∑ e : Fin m → E, ∑ h : Hist, ∑ π, ∑' v, row e h π v) * R ^ m := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun h _ =>
          Finset.sum_le_sum fun π _ => (hf e h π).2) (div_nonneg hA hF.le)) (pow_nonneg hR _)
    _ = _ := by
      have he : (s / 2) ^ ((d.external : ℝ) / 2 - 2) =
          (2 / s) * (s / 2) ^ ((d.external : ℝ) / 2 - 1) := by
        have h := Real.rpow_add_one (show s / 2 ≠ 0 by positivity)
          ((d.external : ℝ) / 2 - 2)
        rw [show (d.external : ℝ) / 2 - 2 + 1 = (d.external : ℝ) / 2 - 1 by ring] at h
        rw [h]
        field_simp
      simp only [sourceRGOutgoingFixedMarkTaylorDatumMass, A, F, he, row, s, input, δ, U,
        Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro π _
      ring

end TiltedIsing.Impl.RG

end

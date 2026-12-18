-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningRetained
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickRetained
import Mathlib.Tactic

/-! # Fixed outgoing words in the native sourced Wick mass -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Fixing the outgoing word in the native Wick mass controls the
signed internal sum at that word and gives its contribution to the
power-series majorant. The factor `2 / s` converts the two outgoing
engineering weights (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWickDatumMass_slice
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    {κ ρ R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    {r m : ℕ} (D : JetKernelOneStepColorDatum (r + 1))
    {E : Finset CoefficientRgEdge}
    (α : Fin D.external → JetLeg) (x : Fin D.external → ℤ × ℤ) :
    let s := infraredScale T.native.shell j
    let G := sourceRGPairing T.native T.shells j
    let ζ := T.prescription.normalization j
    let input := T.runningSourceInput j E
    let Hist := JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex
    let row (e : Fin m → E) (h : Hist) (π : Equiv.Perm (Fin D.external))
        (u : (Fin (D.pairs + D.pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin D.external → JetLeg × (ℤ × ℤ))) :=
      let a := fun k => (u.2 k).1
      let y := fun k => (u.2 k).2
      s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s y (Subtype.val ∘ e) *
        ‖coefficientRgSourceTaylorReadout
          (fun t => sourceRGOutgoingWickTerm G D (fun _ => input t) a y (π, u.1, h)) e‖
    (∀ e h π, Summable (row e h π)) →
    (∀ (e : Fin m → E) h π, Summable fun z =>
      ‖coefficientRgSourceTaylorReadout (fun t => sourceRGOutgoingWickTerm
        G D (fun _ => input t) α x (π, z, h)) e‖) ∧
    sourceRGOutgoingWickBasisMass G D input α x ρ s ζ R m ≤
      (2 / s) * (∑ e : Fin m → E, T.runningSourceWickDatumMass j κ ρ D e) * R ^ m := by
  classical
  intro s G ζ input Hist row hRow
  let I := Fin (D.pairs + D.pairs) → JetLeg × (ℤ × ℤ)
  let lift (z : I) := (z, fun k => (α k, x k))
  have hLift : Function.Injective lift := fun z z' hz => congrArg Prod.fst hz
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  let t := s ^ jetWordOrder α
  have ht : 0 < t := pow_pos hs _
  let f (e : Fin m → E) (h : Hist) (π : Equiv.Perm (Fin D.external)) (z : I) :=
    ‖coefficientRgSourceTaylorReadout (fun A => sourceRGOutgoingWickTerm
      (G) D (fun _ => input A) α x (π, z, h)) e‖
  have hf (e : Fin m → E) (h : Hist) (π : Equiv.Perm (Fin D.external)) :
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
  let A := ρ ^ D.external * (s / 2) ^ ((D.external : ℝ) / 2 - 2) *
      ‖(ζ)⁻¹ ^ (D.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
  let F : ℝ := D.external.factorial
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
      have he : (s / 2) ^ ((D.external : ℝ) / 2 - 2) =
          (2 / s) * (s / 2) ^ ((D.external : ℝ) / 2 - 1) := by
        have h := Real.rpow_add_one (show s / 2 ≠ 0 by positivity)
          ((D.external : ℝ) / 2 - 2)
        rw [show (D.external : ℝ) / 2 - 2 + 1 = (D.external : ℝ) / 2 - 1 by ring] at h
        rw [h]
        field_simp
      simp only [runningSourceWickDatumMass, A, F, he, row, s, G, ζ, input,
        Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro π _
      ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt


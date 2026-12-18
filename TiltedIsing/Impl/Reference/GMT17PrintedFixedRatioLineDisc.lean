-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedInputMass
public import TiltedIsing.Impl.RG.JetKernelPretrimNorm
public import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # A finite line replacement under the joined pretrim sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators
open Metric

private theorem sum_norm_sub_le_of_disc {I : Type} (f : I → ℂ → ℂ) {R M : ℝ}
    (hR : 2 ≤ R) (hf : ∀ i, Differentiable ℂ (f i))
    (hM : ∀ θ, ‖θ‖ ≤ R → (∑' i, ENNReal.ofReal ‖f i θ‖) ≤ ENNReal.ofReal M) :
    (∑' i, ENNReal.ofReal ‖f i 1 - f i 0‖) ≤ ENNReal.ofReal (2 / R * M) := by
  classical
  have hRp : 0 < R := by linarith
  by_cases hMp : 0 ≤ M
  swap
  · have hz (i : I) (θ : ℂ) (hθ : ‖θ‖ ≤ R) : f i θ = 0 := by
      have hi := (ENNReal.le_tsum i).trans (hM θ hθ)
      rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hMp)] at hi
      exact norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_bot_iff.mp hi)) (norm_nonneg _))
    simp only [hz _ 1 (by simpa using show 1 ≤ R by linarith),
      hz _ 0 (by simpa using hRp.le), sub_zero, norm_zero, ENNReal.ofReal_zero, tsum_zero]
    exact bot_le
  apply ENNReal.summable.tsum_le_of_sum_le
  intro t
  let d (i : I) := f i 1 - f i 0
  let c (i : I) : ℂ := (d i)⁻¹ * (‖d i‖ : ℂ)
  have hc (i : I) : ‖c i‖ ≤ 1 := by
    by_cases hi : d i = 0
    · simp [c, hi]
    · simp only [c, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
  have hcd (i : I) : c i * d i = (‖d i‖ : ℂ) := by
    by_cases hi : d i = 0
    · simp [c, hi]
    · change (d i)⁻¹ * (‖d i‖ : ℂ) * d i = _
      rw [mul_right_comm, inv_mul_cancel₀ hi, one_mul]
  let F (θ : ℂ) : ℂ := ∑ i ∈ t, c i * f i θ
  have hF : Differentiable ℂ F :=
    Differentiable.fun_sum (fun i _ => (hf i).const_mul (c i))
  have hB (θ : ℂ) (hθ : ‖θ‖ ≤ R) : ‖F θ‖ ≤ M := by
    have hh : ENNReal.ofReal (∑ i ∈ t, ‖f i θ‖) ≤ ENNReal.ofReal M := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact (ENNReal.sum_le_tsum t).trans (hM θ hθ)
    calc
      _ ≤ ∑ i ∈ t, ‖c i * f i θ‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ t, ‖f i θ‖ := Finset.sum_le_sum (fun i _ => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc i))
      _ ≤ M := (ENNReal.ofReal_le_ofReal_iff hMp).mp hh
  have hD (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) 1) : ‖deriv F u‖ ≤ 2 / R * M := by
    have hu' : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (half_pos hRp) (hF.diffContOnCl : DiffContOnCl ℂ F (ball u (R / 2))) (C := M)
    apply (hC (fun z hz => hB z ?_)).trans_eq (by ring)
    have hz' := mem_sphere.mp hz
    rw [dist_eq_norm] at hz'
    calc
      _ ≤ ‖z - u‖ + ‖u‖ := (norm_le_insert' z u).trans_eq (add_comm _ _)
      _ ≤ R := by linarith
  have hdiff := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hF x) hD (x := 0) (y := 1) (by simp) (by simp)
  have he : F 1 - F 0 = ((∑ i ∈ t, ‖d i‖ : ℝ) : ℂ) := by
    simp only [F, ← Finset.sum_sub_distrib, ← mul_sub, hcd, Complex.ofReal_sum, d]
  rw [he, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _)),
    sub_zero, norm_one, mul_one] at hdiff
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hdiff

private theorem joinedPretrim_eq_coefficients {p} (K : JetKernel p) (κ b s : ℝ)
    (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (wickJoinedReweight K κ s).pretrimNorm κ b s =
      ∑' n : ℕ, ∑' a : Fin (n + 2) → JetLeg, ∑' x : RGAnchoredPositionTuple (n + 1),
        ENNReal.ofReal ‖((b ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) *
          (Nat.factorial (n + 2) : ℝ)⁻¹ *
          ((s / 2) ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) : ℝ) : ℂ) *
          K.value (n + 2) a x.val‖ := by
  unfold JetKernel.pretrimNorm JetKernel.pretrimDegreeNorm
  apply tsum_congr
  intro n
  simp only [← ENNReal.tsum_mul_left, mul_assoc]
  apply tsum_congr
  intro a
  simp only [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  unfold RenormalizedCovariantKernel.anchorMass
  simp only [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  have hd : 0 ≤ b ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) := by positivity
  have hf : 0 < (Nat.factorial (n + 2) : ℝ) := by positivity
  have hw : 0 ≤ (s / 2) ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val)) := by
    positivity
  simp only [JetKernel.sector, add_zero]
  rw [show (Nat.factorial (n + 2) : ENNReal)⁻¹ =
    ENNReal.ofReal (Nat.factorial (n + 2) : ℝ)⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos hf, ENNReal.ofReal_natCast]]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (mul_nonneg hd (inv_nonneg.mpr hf.le))]
  have he : ‖(wickJoinedReweight K κ s).value (n + 2) a x.val‖ *
      ((s / 2) ^ jetWordOrder a * jetPositionWeight κ s x.val) =
      ‖K.value (n + 2) a x.val‖ * ((s / 2) ^ jetWordOrder a *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) := by
    rw [mul_left_comm, wickJoinedReweight_norm_mul]
    ring
  rw [he]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  congr 1
  ring

/-- A finite change of a shell parameter can be estimated in the sum of
joined pretrim norms by applying Cauchy to finite weighted coefficient
tests. The finite tests are chosen after the two endpoints, so this
bound needs only the ordinary mass on the disc. -/
theorem joinedPretrim_sub_le_of_disc {p} {I : Type} (F : I → ℂ → JetKernel p)
    {κ b s R M : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hR : 2 ≤ R)
    (hF : ∀ i n a x, Differentiable ℂ (fun z => (F i z).value (n + 2) a x))
    (hM : ∀ z, ‖z‖ ≤ R →
      (∑' i, (wickJoinedReweight (F i z) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal M) :
    (∑' i, (wickJoinedReweight (F i 1 - F i 0) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (2 / R * M) := by
  let A := (n : ℕ) × (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)
  let W (a : A) : ℂ :=
    ((b ^ (a.1 + 2) * (s / 2) ^ ((a.1 + 2 : ℝ) / 2 - 2) *
      (Nat.factorial (a.1 + 2) : ℝ)⁻¹ *
      ((s / 2) ^ jetWordOrder a.2.1 * Real.exp
        (κ * wickSpatialLength (wickSpatialSites s a.2.2.val))) : ℝ) : ℂ)
  let ev (K : JetKernel p) (a : A) : ℂ := W a * K.value (a.1 + 2) a.2.1 a.2.2.val
  have hE (K : JetKernel p) :
      (wickJoinedReweight K κ s).pretrimNorm κ b s = ∑' a, ENNReal.ofReal ‖ev K a‖ := by
    rw [joinedPretrim_eq_coefficients K κ b s hb hs, ENNReal.tsum_sigma']
    apply tsum_congr
    intro n
    rw [ENNReal.tsum_prod']
  have hsub (K L : JetKernel p) (a : A) : ev (K - L) a = ev K a - ev L a := by
    change W a * (K.value _ _ _ + (-1 : ℂ) * L.value _ _ _) = _
    simp only [ev, neg_one_mul, ← sub_eq_add_neg, mul_sub]
  rw [show (∑' i, (wickJoinedReweight (F i 1 - F i 0) κ s).pretrimNorm κ b s) =
      ∑' a : I × A, ENNReal.ofReal ‖ev (F a.1 1) a.2 - ev (F a.1 0) a.2‖ by
    simp only [ENNReal.tsum_prod', hE, hsub]]
  apply sum_norm_sub_le_of_disc (fun (a : I × A) z => ev (F a.1 z) a.2) hR
    (fun a => (hF a.1 a.2.1 a.2.2.1 a.2.2.2.val).const_mul (W a.2))
  intro z hz
  simpa only [ENNReal.tsum_prod', hE] using hM z hz

end TiltedIsing.Impl.RG.Packet3

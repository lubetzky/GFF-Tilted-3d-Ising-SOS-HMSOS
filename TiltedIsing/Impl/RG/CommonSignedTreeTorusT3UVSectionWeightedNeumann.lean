-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionKernelResolvent
import Mathlib.Tactic

/-! # A weighted `ℓ¹` bound for the Neumann resolvent by the majorant trick

For a weight `w ≥ 1` on an abelian group with `w 0 = 1` and `w (x + y) ≤ w x * w y`, and a kernel `a`
with `∑ w ‖a‖ ≤ r < 1`, the Neumann resolvent `ρ = ∑ₙ a^{⋆n}` satisfies `∑ w ‖ρ‖ ≤ (1 - r)⁻¹`.
No weighted convolution algebra is built: the majorant `A = w ‖a‖` (a real nonnegative kernel, viewed
in `ℂ`) satisfies `w z ‖a^{⋆n} z‖ ≤ A^{⋆n} z` pointwise by induction on `n`, and the unweighted
bound `uvKernelRes_l1` is applied to `A`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators Classical

variable {G : Type*} [AddCommGroup G]

/-- A complex kernel is real and nonnegative. -/
def UVKernelNonneg (f : G → ℂ) : Prop := ∀ z, ((‖f z‖ : ℝ) : ℂ) = f z

/-- A pointwise nonnegative real kernel, viewed in `ℂ`, satisfies `UVKernelNonneg`. -/
theorem uvKernelNonneg_of_real_nonneg {f : G → ℝ} (hf : ∀ z, 0 ≤ f z) :
    UVKernelNonneg (fun z => (f z : ℂ)) := by
  intro z
  simp [UVKernelNonneg, hf z, Real.norm_of_nonneg]

theorem uvKernelNonneg_delta : UVKernelNonneg (uvKernelDelta : G → ℂ) := by
  intro z
  unfold uvKernelDelta
  split_ifs <;> simp

theorem UVKernelNonneg.conv_eq {f g : G → ℂ} (hf : UVKernelNonneg f) (hg : UVKernelNonneg g) (z : G) :
    ((∑' u, ‖f (z - u)‖ * ‖g u‖ : ℝ) : ℂ) = uvKernelConv f g z := by
  unfold uvKernelConv
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun u => ?_
  rw [Complex.ofReal_mul, hf (z - u), hg u]

theorem UVKernelNonneg.conv_norm {f g : G → ℂ} (hf : UVKernelNonneg f) (hg : UVKernelNonneg g)
    (z : G) : ‖uvKernelConv f g z‖ = ∑' u, ‖f (z - u)‖ * ‖g u‖ := by
  rw [← hf.conv_eq hg z, Complex.norm_real, Real.norm_of_nonneg]
  exact tsum_nonneg fun _ => by positivity

theorem UVKernelNonneg.conv {f g : G → ℂ} (hf : UVKernelNonneg f) (hg : UVKernelNonneg g) :
    UVKernelNonneg (uvKernelConv f g) := fun z => by
  rw [hf.conv_norm hg z]
  exact hf.conv_eq hg z

theorem UVKernelNonneg.pow {a : G → ℂ} (ha : UVKernelNonneg a) (n : ℕ) :
    UVKernelNonneg (uvKernelPow a n) := by
  induction n with
  | zero => exact uvKernelNonneg_delta
  | succ n ih => exact ha.conv ih

/-- The resolvent of a nonnegative kernel has norm the sum of the norms of the powers. -/
theorem UVKernelNonneg.res_norm {a : G → ℂ} (ha : UVKernelNonneg a) (z : G) :
    ‖uvKernelRes a z‖ = ∑' n, ‖uvKernelPow a n z‖ := by
  have h : uvKernelRes a z = ((∑' n, ‖uvKernelPow a n z‖ : ℝ) : ℂ) := by
    unfold uvKernelRes
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n => (ha.pow n z).symm
  rw [h, Complex.norm_real, Real.norm_of_nonneg]
  exact tsum_nonneg fun _ => norm_nonneg _

/-- The majorant bound for the powers. -/
theorem uvKernelPow_weighted_le {w : G → ℝ} (hw1 : ∀ z, 1 ≤ w z) (hw0 : w 0 = 1)
    (hwm : ∀ x y, w (x + y) ≤ w x * w y) {a : G → ℂ} (ha : Summable fun z => ‖a z‖) {r : ℝ}
    (hr : ∑' z, ‖a z‖ ≤ r)
    (hA : Summable fun z => ‖((w z * ‖a z‖ : ℝ) : ℂ)‖)
    (hAr : ∑' z, ‖((w z * ‖a z‖ : ℝ) : ℂ)‖ ≤ r) (n : ℕ) (z : G) :
    w z * ‖uvKernelPow a n z‖ ≤ ‖uvKernelPow (fun z => ((w z * ‖a z‖ : ℝ) : ℂ)) n z‖ := by
  set A : G → ℂ := fun z => ((w z * ‖a z‖ : ℝ) : ℂ) with hAdef
  have hwpos : ∀ z, 0 ≤ w z := fun z => zero_le_one.trans (hw1 z)
  have hAnorm : ∀ z, ‖A z‖ = w z * ‖a z‖ := fun z => by
    simp only [hAdef, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hwpos z) (norm_nonneg _))]
  have hAnn : UVKernelNonneg A := fun z => by rw [hAnorm z]
  induction n generalizing z with
  | zero =>
    unfold uvKernelPow uvKernelDelta
    by_cases hz : z = 0
    · subst hz; simp [hw0]
    · simp [hz]
  | succ n ih =>
    have hP := (uvKernelPow_l1 ha hr n).1
    have hPA := (uvKernelPow_l1 hA hAr n).1
    have hs1 := uvKernelConv_slice_summable ha hP z
    have hs2 := uvKernelConv_slice_summable hA hPA z
    have hle : ‖uvKernelPow a (n + 1) z‖ ≤ ∑' u, ‖a (z - u)‖ * ‖uvKernelPow a n u‖ := by
      change ‖uvKernelConv a (uvKernelPow a n) z‖ ≤ _
      unfold uvKernelConv
      refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
      · simpa only [norm_mul] using hs1
      · simp only [norm_mul]
    have hrhs : ‖uvKernelPow A (n + 1) z‖ = ∑' u, ‖A (z - u)‖ * ‖uvKernelPow A n u‖ :=
      (hAnn.conv_norm (hAnn.pow n) z)
    rw [hrhs]
    calc w z * ‖uvKernelPow a (n + 1) z‖
        ≤ w z * ∑' u, ‖a (z - u)‖ * ‖uvKernelPow a n u‖ :=
          mul_le_mul_of_nonneg_left hle (hwpos z)
      _ = ∑' u, w z * (‖a (z - u)‖ * ‖uvKernelPow a n u‖) := (tsum_mul_left).symm
      _ ≤ ∑' u, ‖A (z - u)‖ * ‖uvKernelPow A n u‖ := by
          refine Summable.tsum_le_tsum (fun u => ?_) (hs1.mul_left _) hs2
          rw [hAnorm]
          have h1 : w z ≤ w (z - u) * w u := by
            simpa only [sub_add_cancel] using hwm (z - u) u
          have h2 := ih u
          have h3 : w z * (‖a (z - u)‖ * ‖uvKernelPow a n u‖) ≤
              w (z - u) * w u * (‖a (z - u)‖ * ‖uvKernelPow a n u‖) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          refine h3.trans ?_
          calc w (z - u) * w u * (‖a (z - u)‖ * ‖uvKernelPow a n u‖)
              = (w (z - u) * ‖a (z - u)‖) * (w u * ‖uvKernelPow a n u‖) := by ring
            _ ≤ (w (z - u) * ‖a (z - u)‖) * ‖uvKernelPow A n u‖ :=
                mul_le_mul_of_nonneg_left h2 (mul_nonneg (hwpos _) (norm_nonneg _))

/-- The weighted `ℓ¹` bound for the Neumann resolvent. -/
theorem uvKernelRes_weighted_l1 {w : G → ℝ} (hw1 : ∀ z, 1 ≤ w z) (hw0 : w 0 = 1)
    (hwm : ∀ x y, w (x + y) ≤ w x * w y) {a : G → ℂ}
    (ha : Summable fun z => w z * ‖a z‖) {r : ℝ} (hr : ∑' z, w z * ‖a z‖ ≤ r) (hr1 : r < 1) :
    Summable (fun z => w z * ‖uvKernelRes a z‖) ∧
      ∑' z, w z * ‖uvKernelRes a z‖ ≤ (1 - r)⁻¹ := by
  set A : G → ℂ := fun z => ((w z * ‖a z‖ : ℝ) : ℂ) with hAdef
  have hwpos : ∀ z, 0 ≤ w z := fun z => zero_le_one.trans (hw1 z)
  have hAnorm : ∀ z, ‖A z‖ = w z * ‖a z‖ := fun z => by
    simp only [hAdef, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hwpos z) (norm_nonneg _))]
  have hAnn : UVKernelNonneg A := fun z => by rw [hAnorm z]
  have hA1 : Summable fun z => ‖A z‖ := by simpa only [hAnorm] using ha
  have hAr : ∑' z, ‖A z‖ ≤ r := by simp only [hAnorm]; exact hr
  have hle1 (z : G) : ‖a z‖ ≤ w z * ‖a z‖ := le_mul_of_one_le_left (norm_nonneg _) (hw1 z)
  have ha1 : Summable fun z => ‖a z‖ :=
    ha.of_nonneg_of_le (fun _ => norm_nonneg _) hle1
  have har : ∑' z, ‖a z‖ ≤ r := (ha1.tsum_le_tsum hle1 ha).trans hr
  have hpt (z : G) : w z * ‖uvKernelRes a z‖ ≤ ‖uvKernelRes A z‖ := by
    rw [hAnn.res_norm z]
    have hsa := uvKernelPow_slice_summable ha1 har hr1 z
    have hsA := uvKernelPow_slice_summable hA1 hAr hr1 z
    calc w z * ‖uvKernelRes a z‖ ≤ w z * ∑' n, ‖uvKernelPow a n z‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsa) (hwpos z)
      _ = ∑' n, w z * ‖uvKernelPow a n z‖ := tsum_mul_left.symm
      _ ≤ ∑' n, ‖uvKernelPow A n z‖ :=
          Summable.tsum_le_tsum
            (fun n => uvKernelPow_weighted_le hw1 hw0 hwm ha1 har hA1 hAr n z)
            (hsa.mul_left _) hsA
  obtain ⟨hs, hb⟩ := uvKernelRes_l1 hA1 hAr hr1
  have hsum : Summable fun z => w z * ‖uvKernelRes a z‖ :=
    hs.of_nonneg_of_le (fun z => mul_nonneg (hwpos z) (norm_nonneg _)) hpt
  exact ⟨hsum, (hsum.tsum_le_tsum hpt hs).trans hb⟩

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNormSummability
public import TiltedIsing.Impl.RG.JetKernelWeights
public import TiltedIsing.Impl.RG.JetKernelFourierDerivative
import Mathlib.Tactic

/-!
# Spatial moments supplied by the jet norm

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
These lemmas derive the moment convergence used in differentiation
from the kernel norm. No smoothness or moment envelope is added to
the hypotheses of the source interaction.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A position relative to the zero anchor is bounded by the full
diameter, including configurations with coincident positions. -/
theorem jetAnchoredPosition_norm_le_diameter {n : ℕ}
    (x : RGAnchoredPositionTuple n) (i : Fin (n + 1)) :
    ‖rgIntegerDisplacement (x.val i)‖ ≤ jetPositionDiameter x.val := by
  have hh := Finset.le_sup (s := Finset.univ)
    (f := fun ij : Fin (n + 1) × Fin (n + 1) =>
      ‖rgIntegerDisplacement (x.val ij.1 - x.val ij.2)‖₊)
    (Finset.mem_univ (i, 0))
  have hr : ‖rgIntegerDisplacement (x.val i - x.val 0)‖ ≤
      (jetPositionDiameter x.val : ℝ) := hh
  simpa [x.property, rgIntegerDisplacement] using hr

/-- The signed momentum on a relative-position Fourier line is bounded
by one diameter times a finite sum of momentum coordinates. -/
theorem jetFourierDirection_abs_le {n : ℕ} (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℝ × ℝ) (x : RGAnchoredPositionTuple n) :
    |jetFourierDirection α q x.val| ≤
      (∑ i, (|(q i).1| + |(q i).2|)) * jetPositionDiameter x.val := by
  unfold jetFourierDirection
  calc
    _ ≤ ∑ i, |jetLabelSign (α i) * momentumPairing (q i)
        (rgIntegerDisplacement (x.val i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (|(q i).1| + |(q i).2|) * jetPositionDiameter x.val := by
      apply Finset.sum_le_sum
      intro i _
      have hx := jetAnchoredPosition_norm_le_diameter x i
      have h1' : |(rgIntegerDisplacement (x.val i)).1| ≤
          ‖rgIntegerDisplacement (x.val i)‖ := by
        simpa only [Real.norm_eq_abs] using norm_fst_le (rgIntegerDisplacement (x.val i))
      have h2' : |(rgIntegerDisplacement (x.val i)).2| ≤
          ‖rgIntegerDisplacement (x.val i)‖ := by
        simpa only [Real.norm_eq_abs] using norm_snd_le (rgIntegerDisplacement (x.val i))
      have h1 := h1'.trans hx
      have h2 := h2'.trans hx
      have hs : |jetLabelSign (α i)| = 1 := by
        unfold jetLabelSign
        split <;> norm_num
      rw [abs_mul, hs, one_mul]
      unfold momentumPairing
      calc
        _ ≤ |(q i).1 * (rgIntegerDisplacement (x.val i)).1| +
            |(q i).2 * (rgIntegerDisplacement (x.val i)).2| := abs_add_le _ _
        _ ≤ |(q i).1| * (jetPositionDiameter x.val : ℝ) +
            |(q i).2| * (jetPositionDiameter x.val : ℝ) := by
          simp only [abs_mul]
          gcongr
        _ = _ := by ring
    _ = _ := (Finset.sum_mul ..).symm

/-- The stretched spatial weight supplies both moments needed for
quadratic and quartic localization. -/
theorem JetKernel.FiniteAt.diameter_moment_summable {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (r : ℕ) (hr : r ≤ 2) :
    Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
      ‖K.value (n + 2) a x.val‖ * (jetPositionDiameter x.val : ℝ) ^ r) := by
  obtain ⟨C, hC, hb⟩ := jetPositionWeight_scale_moment κ hκ
  have hw := hK.weighted_summable hρ hs n a
  have hw' : Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
      ‖K.value (n + 2) a x.val‖ * jetPositionWeight κ s x.val) := by
    convert hw.mul_right (s ^ jetWordOrder a)⁻¹ using 1
    funext x
    field_simp
  have hm (x : RGAnchoredPositionTuple (n + 1)) :
      (s / 2) ^ r * (jetPositionDiameter x.val : ℝ) ^ r ≤
        C * jetPositionWeight κ s x.val := by
    have ht := hb s (s / 2) hs (by positivity) (by linarith)
      (n + 2) x.val r hr
    have he : 1 ≤ jetPositionWeight κ (s / 2) x.val := by
      apply Real.one_le_exp
      exact mul_nonneg hκ.le (Real.sqrt_nonneg _)
    calc
      _ ≤ ((s / 2) * (jetPositionDiameter x.val : ℝ)) ^ r *
          jetPositionWeight κ (s / 2) x.val := by
        rw [mul_pow]
        exact le_mul_of_one_le_right (by positivity) he
      _ ≤ _ := ht
  have hh : Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
      ‖K.value (n + 2) a x.val‖ *
        ((s / 2) ^ r * (jetPositionDiameter x.val : ℝ) ^ r)) := by
    apply (hw'.mul_right C).of_nonneg_of_le (fun x => by positivity)
    intro x
    simpa only [mul_assoc, mul_comm C] using
      mul_le_mul_of_nonneg_left (hm x) (norm_nonneg (K.value (n + 2) a x.val))
  convert hh.mul_right ((s / 2) ^ r)⁻¹ using 1
  funext x
  field_simp

/-- First-moment convergence of every symbol line follows from C4.
It is a conclusion about the actual kernel, not an additional envelope. -/
theorem JetKernel.FiniteAt.fourier_moment_summable {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (q : Fin (n + 2) → ℝ × ℝ) :
    Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
      ‖K.value (n + 2) a x.val‖ *
        |jetFourierDirection (fun i => (a i).1) q x.val|) := by
  have hh := (hK.diameter_moment_summable hκ hρ hs n a 1 (by decide)).mul_right
    (∑ i, (|(q i).1| + |(q i).2|))
  apply hh.of_nonneg_of_le (fun x => by positivity)
  intro x
  simpa only [pow_one, mul_assoc, mul_comm (jetPositionDiameter x.val : ℝ)] using
    mul_le_mul_of_nonneg_left (jetFourierDirection_abs_le (fun i => (a i).1) q x)
      (norm_nonneg (K.value (n + 2) a x.val))

end TiltedIsing.Impl.RG

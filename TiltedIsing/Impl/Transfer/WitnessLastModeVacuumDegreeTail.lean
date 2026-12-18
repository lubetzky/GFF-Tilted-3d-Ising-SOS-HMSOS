-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # The omitted planar vacuum degrees under a field radius reserve -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- A larger field radius pays a geometric factor in the complete
degree. This uses the same engineering factor at both radii. -/
theorem witnessLastMode_vacuumDegreeMass_change_radius
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ ρ' s : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : 0 < ρ') (hs : 0 < s) (f : ℕ) :
    K.oneStepInputDegreeMass κ ρ s f =
      (ρ / ρ') ^ f * K.oneStepInputDegreeMass κ ρ' s f := by
  unfold JetKernel.oneStepInputDegreeMass
  split_ifs
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [div_pow]
    field_simp
  · rw [mul_zero]

/-- A complete-degree tail of the dimensionless bulk input is
absolutely summable and costs a geometric factor in the omitted
degree threshold (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_vacuumDegreeMass_tail
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ ρ' s : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : 0 < ρ') (hr : ρ ≤ ρ') (hs : 0 < s)
    (hK : K.FiniteAt κ ρ' s) (cut : ℕ) :
    Summable (fun j : ℕ => K.oneStepInputDegreeMass κ ρ s (j + cut)) ∧
      (∑' j : ℕ, K.oneStepInputDegreeMass κ ρ s (j + cut)) ≤
        (ρ / ρ') ^ cut * (K.normAt κ ρ' s).toReal := by
  let W := K.oneStepInputDegreeMass κ ρ' s
  let t := ρ / ρ'
  have ht : 0 ≤ t := div_nonneg hρ hρ'.le
  have ht₁ : t ≤ 1 := (div_le_one hρ').mpr hr
  have hW : Summable W := hK.oneStepInputDegreeMass_summable
  have htail : Summable (fun j : ℕ => W (j + cut)) :=
    (summable_nat_add_iff cut).mpr hW
  have hmaj (j : ℕ) : K.oneStepInputDegreeMass κ ρ s (j + cut) ≤ t ^ cut * W (j + cut) := by
    rw [witnessLastMode_vacuumDegreeMass_change_radius K κ ρ ρ' s hρ hρ' hs]
    change t ^ (j + cut) * W (j + cut) ≤ _
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg ht _) (pow_le_one₀ ht ht₁))
      (K.oneStepInputDegreeMass_nonneg κ ρ' s _)
  have hmajor := htail.mul_left (t ^ cut)
  have hsum := hmajor.of_nonneg_of_le (fun _ => K.oneStepInputDegreeMass_nonneg κ ρ s _) hmaj
  refine ⟨hsum, (hsum.tsum_le_tsum hmaj hmajor).trans ?_⟩
  rw [tsum_mul_left, ← hK.tsum_oneStepInputDegreeMass]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  rw [← hW.sum_add_tsum_nat_add cut]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
    K.oneStepInputDegreeMass_nonneg κ ρ' s j)

end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarOrder
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # The infinite planar vacuum density -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The bulk density in the proof of Proposition 5.37 [`prop:last-mode-source-formula`] is the absolutely summable
series of fully contracted planar shells of the prescribed zero-source
history supplied as incoming kernels. The planar shell estimate holds even beyond the torus stopping
index, where there is no finite-volume comparison. -/
theorem witnessLastMode_bulkVacuumSeries_of_inputBounds
    (D : AdaptedInfraredCutoffData) (first : ℕ) (g : SourceRGNormalizedShells)
    (input : ℕ → JetKernel D.shell.p)
    (κ κ' ρ c₁ cΓ cGram Λ M : ℝ)
    (hκ' : 0 ≤ κ') (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hsmall : Λ * M ≤ 1) (hcost : cΓ ≤ cGram)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    (hg : ∀ j, SourceRGShellBounds D (first + j) κ c₁ cΓ (g j)) :
    let s j := infraredScale D.shell (first + j)
    let G j := jetKernelOneStepUnitPairing (s j) cGram (sourceRGShellPairing D (g j)).value
    (∀ j, (input j).FiniteAt κ' ρ (s j)) →
    (∀ j, ((input j).normAt κ' ρ (s j)).toReal ≤ M) →
    (∀ j l m, Summable (fun z => ‖G j (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ' (s j) z)) →
    (∀ j l m, (∑' z, ‖G j (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ' (s j) z) ≤ Λ / (s j) ^ 2) →
    let term j r := witnessLastModePlanarVacuumOrder D (g j) ρ (s j) cGram r (input j)
    let density j := ∑' r, term j r
    (∀ j, Summable (fun r => ‖term j r‖)) ∧
    (∀ j, ‖density j‖ ≤ 2 * ((s j) ^ 2 * M)) ∧ Summable (fun j => ‖density j‖) := by
  intro s G hfinite hmass hsum hline term density
  obtain ⟨hmajor, htotal⟩ := witnessLastMode_vacuumBranching_tsum_le Λ M hΛ hM hsmall
  have hpoint (j r : ℕ) :
      ‖term j r‖ ≤ (s j) ^ 2 * (witnessLastModeVacuumBranching Λ r * M ^ (r + 1)) := by
    have h := (witnessLastMode_planarVacuumOrder_bound_and_tail D (first + j) κ κ' ρ ρ
      c₁ cΓ cGram Λ (g j) (hg j) hcost hκ' hρ le_rfl hΛ hreserve r 0 (input j)
      (hfinite j) (hfinite j) (hsum j) (hline j)).2.1
    have hbranch : 0 ≤ witnessLastModeVacuumBranching Λ r := by
      unfold witnessLastModeVacuumBranching
      split_ifs <;> positivity
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hmass j) _)
      (mul_nonneg (sq_nonneg _) hbranch)
  have habs (j : ℕ) : Summable (fun r => ‖term j r‖) :=
    (hmajor.mul_left ((s j)^2)).of_nonneg_of_le (fun _ => norm_nonneg _) (hpoint j)
  have hbound (j : ℕ) : ‖density j‖ ≤ 2 * ((s j) ^ 2 * M) := by
    refine (norm_tsum_le_tsum_norm (habs j)).trans (((habs j).tsum_le_tsum
      (hpoint j) (hmajor.mul_left ((s j)^2))).trans ?_)
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left htotal (sq_nonneg _)).trans_eq (by ring)
  refine ⟨habs, hbound, ?_⟩
  have hsummable : Summable (fun j => 2 * ((s j)^2 * M)) := by
    have he (j : ℕ) : 2 * ((s j)^2 * M) = (2 * (s 0)^2 * M) * (1 / 4 : ℝ)^j := by
      rw [show s j = s 0 / (2 : ℝ) ^ j by simp only [s, infraredScale, pow_add, pow_zero, mul_one, div_div]]
      rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul, div_eq_mul_inv, ← inv_pow]
      norm_num
      ring
    simp_rw [he]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact hsummable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound

/-- The bulk density in the proof of Proposition 5.37 [`prop:last-mode-source-formula`] is the absolutely summable
series of fully contracted planar shells of the prescribed zero-source
history. The planar shell estimate holds even beyond the torus stopping
index, where there is no finite-volume comparison. -/
theorem witnessLastMode_bulkVacuumSeries_of_shellControl
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ κ' ρ c₁ cΓ cGram Λ M : ℝ)
    (hκ' : 0 ≤ κ') (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hsmall : Λ * M ≤ 1) (hcost : cΓ ≤ cGram)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    (hg : ∀ j, SourceRGShellBounds D j κ c₁ cΓ (g j)) :
    let s := infraredScale D.shell
    let input := sourceRGSourceFreeInput D g H V₀
    let G j := jetKernelOneStepUnitPairing (s j) cGram (sourceRGShellPairing D (g j)).value
    (∀ j, (input j).FiniteAt κ' ρ (s j)) →
    (∀ j, ((input j).normAt κ' ρ (s j)).toReal ≤ M) →
    (∀ j l m, Summable (fun z => ‖G j (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ' (s j) z)) →
    (∀ j l m, (∑' z, ‖G j (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ' (s j) z) ≤ Λ / (s j) ^ 2) →
    let term j r := witnessLastModePlanarVacuumOrder D (g j) ρ (s j) cGram r (input j)
    let density j := ∑' r, term j r
    (∀ j, Summable (fun r => ‖term j r‖)) ∧
    (∀ j, ‖density j‖ ≤ 2 * ((s j) ^ 2 * M)) ∧ Summable (fun j => ‖density j‖) :=
  by
  simpa only [Nat.zero_add] using
    witnessLastMode_bulkVacuumSeries_of_inputBounds D 0 g (sourceRGSourceFreeInput D g H V₀)
      κ κ' ρ c₁ cΓ cGram Λ M hκ' hρ hΛ hM hsmall hcost hreserve
      (fun j => by simpa only [Nat.zero_add] using hg j)

end TiltedIsing.Impl.Transfer

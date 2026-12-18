-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitArity

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthAllocationSeries
import Mathlib.Tactic

/-! # Uniform observation-scale loss at the past scalar exit -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The arity constant and the restart price give a single finite
coefficient for the scalar exit, uniform in the observation shell, the
depth, and the cutoff-dependent products. -/
theorem packet9_pastVacuumAritySeries_le_observationDecay
    (D : InfraredShellData) (m : ℕ) {lam ratio θ δ K Cmark : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ ratio) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hsmall : lam * δ ≤ 1)
    (hK : 0 ≤ K) (hθm : 2 * θ * (m : ℝ) ≤ 3 / 128) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J l : ℕ)
      (F : ∀ r, (Fin (m + 1) → Fin (r + 1)) → Fin (r + 1) → ENNReal),
    let s := infraredScale D (J + l)
    let active r (owner : Fin (m + 1) → Fin (r + 1)) := Finset.univ.image owner
    let p r (owner : Fin (m + 1) → Fin (r + 1)) :=
      (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    let Cowner r (owner : Fin (m + 1) → Fin (r + 1)) :=
      ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ *
        (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        (ratio ^ ((1 - θ) * (p r owner : ℝ)) * s ^ (-(2 * θ * (p r owner : ℝ)))))
    let w := packet9RouteBSubwordWeight D θ J m none * decay (1 / 4) ^ l
    (∀ r owner k, ENNReal.ofReal (s ^ (-(2 * θ * (p r owner : ℝ)))) * F r owner k ≤
      ENNReal.ofReal (w * K ^ (m + 1) * max 1 Cmark) *
        ENNReal.ofReal (δ ^ ((Finset.univ.erase k) \ active r owner).card)) →
    (∑' r, ∑ owner, ∑ k, Cowner r owner *
      (ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * F r owner k)) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l) := by
  let S := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r)
  have hS : S < ⊤ := item5_covarianceBirth_allocationConstant_lt_top (m + 1)
  let G := (max 1 ratio) ^ (m + 1) * (max 1 lam) ^ (m + 1)
  let B := K ^ (m + 1) * max 1 Cmark
  let H := (D.dStar.val : ℝ) ^ (-(2 * θ * (m : ℝ)))
  let C := G * B * S.toReal * H
  have hG : 0 ≤ G := by unfold G; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hH : 0 ≤ H := Real.rpow_nonneg D.dStar.property.le _
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro J l F s active p Cowner w hF
  have hs : 0 ≤ s := (div_pos D.dStar.property (by positivity)).le
  have hw : 0 ≤ w := by
    have hJ : 0 ≤ infraredScale D J := (div_pos D.dStar.property (by positivity)).le
    unfold w packet9RouteBSubwordWeight
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hJ _) ?_) (pow_nonneg (decay_pos _).le _)
    split <;> positivity
  have hseries := packet9_pastVacuumAritySeries_le hs hlam hr hθ hθ' hδ hδ' hsmall F
    (ENNReal.ofReal (w * K ^ (m + 1) * max 1 Cmark)) hF
  refine hseries.trans ?_
  change (ENNReal.ofReal G * ENNReal.ofReal (w * K ^ (m + 1) * max 1 Cmark)) * S ≤ _
  rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_toReal hS.ne,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hrestart := packet9_merger_restartLoss_le D m J hθm
  have hwd : w ≤ H * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l := by
    unfold w packet9RouteBSubwordWeight
    exact mul_le_mul_of_nonneg_right hrestart (pow_nonneg (decay_pos _).le _)
  calc
    _ = (G * B * S.toReal) * w := by unfold B; ring
    _ ≤ (G * B * S.toReal) * (H * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l) :=
      mul_le_mul_of_nonneg_left hwd (by positivity)
    _ = _ := by unfold C; ring

end TiltedIsing.Impl.RG.Weak51
end

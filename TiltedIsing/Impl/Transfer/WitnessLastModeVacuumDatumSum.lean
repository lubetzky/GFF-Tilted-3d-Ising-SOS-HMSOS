-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDegreeReserve
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDatumDefect
import Mathlib.Tactic

/-! # Summing signed vacuum channels at fixed complete degrees and colours -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- At a fixed balanced occurrence family at any logarithmic order,
the signed pinned quotient-minus-planar channel sum is bounded by
the ordinary input masses and the logarithmic-order branching factor
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The signed channel identity comes from
`witnessLastMode_vacuumPinnedSum_sub_eq_liftSum_of_periodized`. -/
theorem witnessLastMode_vacuumDatumSum_sub_le_of_liftedDefect
    {X : Type*} {r q : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (ρ cGram Λ s W : ℝ) (hρ : 0 < ρ) (hGram : 0 ≤ cGram)
    (hΛ : 0 ≤ Λ) (hW : 0 ≤ W)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    (M : Fin (r + 1) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (torus planar : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → ℂ)
    (D : X → JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → ℂ)
    (hsum : Summable (fun z => ∑ h, ‖D z h‖))
    (hmass : (∑' z, ∑ h, ‖D z h‖) ≤ s ^ 2 * (5 / 4 : ℝ) ^ (2 * q) * (W *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        ((∏ i, M i) * Λ ^ r)))) :
    let normFactor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    (∀ h, torus h - planar h =
      ∑' z, normFactor * (a.wickSign * (contractionHistorySign h.2.val : ℂ)) * D z h) →
    ‖(∑ h, torus h) - ∑ h, planar h‖ ≤
      s ^ 2 * W * (∏ i, M i) * witnessLastModeVacuumBranching Λ r := by
  intro normFactor heq
  have hd (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      Summable (fun z => ‖D z h‖) :=
    hsum.of_nonneg_of_le (fun z => norm_nonneg _) (fun z =>
      Finset.single_le_sum (fun j _ => norm_nonneg (D z j)) (Finset.mem_univ h))
  have hN (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      ‖torus h - planar h‖ ≤ ‖normFactor‖ * ∑' z, ‖D z h‖ := by
    rw [heq, tsum_mul_left]
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    have hsign : ‖a.wickSign * (contractionHistorySign h.2.val : ℂ)‖ = 1 := by
      simp only [norm_mul, hε, firstTree_unitSign_norm, mul_one]
    rw [norm_mul (normFactor * _) _, norm_mul normFactor _, hsign, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hd h)) (norm_nonneg _)
  let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v}))
  calc
    _ = ‖∑ h, (torus h - planar h)‖ := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ h, ‖torus h - planar h‖ := norm_sum_le _ _
    _ ≤ ∑ h, ‖normFactor‖ * ∑' z, ‖D z h‖ := Finset.sum_le_sum fun h _ => hN h
    _ = ‖normFactor‖ * (∑' z, ∑ h, ‖D z h‖) := by
      rw [← Finset.mul_sum, Summable.tsum_finsetSum (fun h _ => hd h)]
    _ ≤ ‖normFactor‖ * (s ^ 2 * (5 / 4 : ℝ) ^ (2 * q) *
        (W * (count * ((∏ i, M i) * Λ ^ r)))) :=
      mul_le_mul_of_nonneg_left hmass (norm_nonneg _)
    _ = s ^ 2 * W * (∏ i, M i) *
        (‖normFactor‖ * ((5 / 4 : ℝ) ^ (2 * q) * (count * Λ ^ r))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (witnessLastMode_vacuumDefect_degreeReserve_allOrders a ρ cGram Λ hρ hGram hΛ hreserve)
      (mul_nonneg (mul_nonneg (sq_nonneg _) hW) (Finset.prod_nonneg fun i _ => hM i))

end TiltedIsing.Impl.Transfer

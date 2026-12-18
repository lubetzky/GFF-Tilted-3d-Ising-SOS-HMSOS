-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacementCoefficient
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksRootedReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksOrderedSupport
import TiltedIsing.Impl.RG.JetKernelWordMass
import Mathlib.Tactic

/-! # The positive-source child activity on its monomial carrier -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped BigOperators ENNReal NNReal

local instance monomialActivityFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem treeLength_nonneg {S : Finset FieldOccurrence} {root : FieldOccurrence}
    (hr : root ∈ S) : 0 ≤ anchoredTreeLength S := by
  classical
  obtain ⟨G, _, hG, _⟩ := anchoredTreeLength_attains_minimum S ⟨root, hr⟩
  rw [hG]
  apply Finset.sum_nonneg
  intro e _
  induction e using Sym2.ind with
  | h v w => exact Real.sqrt_nonneg _

/-- At positive source multiplicity the unscaled placed coefficients
inherit the bound, with the exact ordered-field factorial. -/
theorem rootedMonomialActivity_le_of_markedNorm
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) {u : ℝ} (hu : 0 ≤ u)
    (ha : a.val ≤ T.spatialWeight.val) (hc : 2 * c.val * Real.exp u ≤ T.fieldWeight.val)
    {ρ ρWide R : ℝ≥0} (hR : 0 < R) (hρR : ρWide ≤ R)
    (hρ : (ρ : ℝ) * Real.exp (2*u) ≤ ρWide) (root : FieldOccurrence) :
    (∑' (n : ℕ) (μ : FirstBulkSourceMultiIndex) (z : Fin n → JetLeg × Pt),
      let S := firstBulkSourceMarkedSupport (Finset.univ.image fun j =>
        (correctionSite (z j)).1) μ
      if μ ≠ 0 ∧ root ∈ S then
        ENNReal.ofReal (‖correctionChildCoefficient T μ n z‖ * (c.val^n / n.factorial) *
          (ρ : ℝ)^firstBulkSourceDegree μ * Real.exp (a.val * anchoredTreeLength S)) *
          rootedTreeExpWeight (ENNReal.ofReal u) S
      else 0) ≤ ENNReal.ofReal ((ρWide : ℝ) / R) *
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R := by
  classical
  let C : Pos := ⟨2 * c.val, by positivity [c.property]⟩
  have hc₀ : 0 < c.val := c.property
  let B (μ : FirstBulkSourceMultiIndex) (S : Finset FieldOccurrence) : ℝ≥0∞ :=
    let U := firstBulkSourceMarkedSupport S μ
    if μ ≠ 0 ∧ root ∈ U then
      ENNReal.ofReal (‖T.bulk S μ‖ * (ρ : ℝ)^firstBulkSourceDegree μ *
        Real.exp (T.spatialWeight.val * anchoredTreeLength U)) *
        rootedTreeExpWeight (ENNReal.ofReal u) U
    else 0
  let term (n : ℕ) (μ : FirstBulkSourceMultiIndex) (l : Fin n → JetLeg) (x : Fin n → Pt) : ℝ≥0∞ :=
    let S := firstBulkSourceMarkedSupport (Finset.univ.image fun j =>
      (correctionSite (l j, x j)).1) μ
    if μ ≠ 0 ∧ root ∈ S then
      ENNReal.ofReal (‖correctionChildCoefficient T μ n (fun j => (l j, x j))‖ *
        (c.val^n / n.factorial) * (ρ : ℝ)^firstBulkSourceDegree μ *
          Real.exp (a.val * anchoredTreeLength S)) * rootedTreeExpWeight (ENNReal.ofReal u) S
    else 0
  have hj (n : ℕ) (μ : FirstBulkSourceMultiIndex) (l : Fin n → JetLeg) :
      (∑' x, term n μ l x) = if (∀ j, (l j).2 = JetMultiIndex.zero) then
        ∑' x, term n μ (fun j => ((l j).1, JetMultiIndex.zero)) x else 0 := by
    split_ifs with h
    · have he : (fun j => ((l j).1, JetMultiIndex.zero)) = l :=
        funext fun j => Prod.ext rfl (h j).symm
      rw [he]
    · by_cases hμ : μ = 0 <;> simp [term, correctionChildCoefficient, hμ, h]
  calc
    _ = ∑' n, ∑' μ, ∑' l, ∑' x, term n μ l x := by
      apply tsum_congr
      intro n
      apply tsum_congr
      intro μ
      exact ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => JetLeg) (fun _ => Pt)).tsum_eq
        (fun z => term n μ z.1 z.2)).trans
          (ENNReal.tsum_prod' (f := fun z => term n μ z.1 z.2))
    _ ≤ ∑' n, ∑' μ, ∑' S : Finset FieldOccurrence,
        if S.card = n then ENNReal.ofReal (C.val^n) * B μ S else 0 := by
      refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun μ => ?_
      rw [tsum_fintype]
      rw [Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hj n μ l)]
      rw [jetWord_sum_prescribed_derivatives n (fun _ => JetMultiIndex.zero)
        (fun l => ∑' x, term n μ (fun j => (l j, JetMultiIndex.zero)) x), ← tsum_fintype (L := SummationFilter.unconditional (Fin n → Fin 4))]
      refine le_trans ?_ (orderedSupport_tsum_le n C (B μ))
      refine ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
      let v := initialEndpoint_originalTuple l (fun j => -x j)
      let S := Finset.univ.image v
      let U := firstBulkSourceMarkedSupport S μ
      have hC : C.val / 2 = c.val := by dsimp [C]; ring
      rw [hC]
      change term n μ (fun j => (l j, JetMultiIndex.zero)) x ≤
        if Function.Injective v then ENNReal.ofReal (c.val^n / n.factorial) * B μ S else 0
      change (if μ ≠ 0 ∧ root ∈ U then _ else 0) ≤ _
      by_cases hr : μ ≠ 0 ∧ root ∈ U
      · rw [if_pos hr]
        have hval : ‖correctionChildCoefficient T μ n (fun j => ((l j, JetMultiIndex.zero), x j))‖ ≤
            if Function.Injective v then ‖T.bulk S μ‖ else 0 := by
          simp only [correctionChildCoefficient, if_neg hr.1, implies_true, and_true]
          change ‖(if 2 ≤ n then
            initialEndpoint_orderingSign v * infraredFermiPhase T.outer.shell.p l x else 0) *
              T.bulk S μ‖ ≤ _
          by_cases hv : Function.Injective v
          · obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign v hv
            have hsign : ‖initialEndpoint_orderingSign v‖ = 1 := by
              rw [hσ]
              rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
            split_ifs <;> simp [hsign, infraredFermiPhase_norm]
          · have hz : initialEndpoint_orderingSign v = 0 := by
              simpa only [initialEndpoint_orderedSupport, mul_one] using
                initialEndpoint_orderedSupport_repeated (fun _ => 1) v hv
            simp [hv, hz]
        by_cases hv : Function.Injective v
        · rw [if_pos hv, show B μ S = _ from if_pos hr, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ c.val^n / n.factorial)]
          apply mul_le_mul_of_nonneg_right _ bot_le
          apply ENNReal.ofReal_le_ofReal
          have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (treeLength_nonneg hr.2))
          rw [if_pos hv] at hval
          rw [← mul_assoc, ← mul_assoc, mul_comm (c.val^n / n.factorial)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hval
            (by positivity)) (by positivity)) he (Real.exp_nonneg _) (by positivity)
        · simp only [if_neg hv] at hval ⊢
          have hz := le_antisymm hval (norm_nonneg _)
          simp [hz]
      · simp [hr]
    _ = ∑' S : Finset FieldOccurrence, ∑' μ, ENNReal.ofReal (C.val^S.card) * B μ S := by
      simp_rw [ENNReal.tsum_comm (α := FirstBulkSourceMultiIndex) (β := Finset FieldOccurrence)]
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro S
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro μ
      rw [tsum_eq_single S.card (fun n hn => by simp [Ne.symm hn])]
      simp
    _ ≤ _ := by
      refine le_trans ?_ (rootedPositiveSeedMass_le_of_markedNorm T.bulk T.spatialWeight
        C T.fieldWeight hu hR hρR hc hρ root)
      refine ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun μ => ?_
      dsimp only [B]
      split_ifs
      · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C.val^S.card)]
        apply mul_le_mul_of_nonneg_right _ bot_le
        apply le_of_eq
        congr 1
        ring
      · simp

end TiltedIsing.Impl.RG.P188

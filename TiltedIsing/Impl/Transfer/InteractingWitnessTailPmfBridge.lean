-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InteractingWitnessTailCanonical
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalLaw
public import TiltedIsing.Impl.RG.CoefficientRgStatementCarriers

/-! # The canonical witness-event probability as a PMF mass, bounded by the canonical expected count

Theorem 5.48 [`thm:interacting-witness-tail`]; Theorem 5.1 [`thm:coefficient-rg`]: clause (iii) of `thm:coefficient-rg` asserts a
bound on the canonical probability of the event `ℬ_x(s)` (the PMF mass of the event under
`coefficientRgCanonicalLaw`), while `thm:interacting-witness-tail` bounds the canonical expectation of
the witness count `T_{x,s} ≥ 1_{ℬ_x(s)}`. This module proves the unconditional comparison between the
two, the bridge needed to deduce the canonical clause of (iii) from the tail theorem.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical BigOperators ENNReal
open Filter
noncomputable section

/-- The `ENNReal` canonical weight of `coefficientRgCanonicalLaw` is the real canonical weight of
the ratio form `interactingWitnessCanonicalWeight`. -/
theorem coefficientRgCanonicalWeight_eq_ofReal
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (M : RGTorusPerfectEdgeMatching T) :
    coefficientRgCanonicalWeight F hβ hξ T hT w M =
      ENNReal.ofReal (interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M) := by
  have hpos : ∀ e : RGTorusEdgeOrbit T, 0 ≤ coefficientRgLiquidEdgeWeight w e.2 := by
    intro e
    unfold coefficientRgLiquidEdgeWeight
    split_ifs
    · exact w.c_pos.le
    · exact w.b_pos.le
    · exact w.a_pos.le
  unfold coefficientRgCanonicalWeight
  rw [interactingWitnessCanonicalWeight_eq, ENNReal.ofReal_mul
    (F.torusWeight_positive β hβ ξ hξ T hT M).le]
  congr 1
  unfold liquidEdgeWeightProduct
  have hpos' : ∀ e ∈ M.1, 0 ≤ (if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a) :=
    fun e _ => hpos e
  rw [ENNReal.ofReal_prod_of_nonneg hpos']
  rfl

/-- The canonical probability of the witness event `ℬ_x(s)` (PMF mass under
`coefficientRgCanonicalLaw`) is at most the canonical expected witness count
`μ^can(T_{x,s})` (`1_{ℬ_x(s)} ≤ T_{x,s}`, §5.6 [`sec:interacting-witnesses`]). UNCONDITIONAL. -/
theorem coefficientRgCanonicalEventMass_le_expectation
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (S : Finset (RGTorusPattern T)) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (hle : ∀ M : RGTorusPerfectEdgeMatching T,
      interactingWitnessIndicator (interactingWitnessEvent S x s M.1) ≤
        interactingWitnessCount S x s M.1) :
    coefficientRgPMFEventMass (coefficientRgCanonicalLaw F hβ hξ T hT w hne)
        (fun M => interactingWitnessEvent S x s M.1) ≤
      interactingWitnessCanonicalExpectation (F.torusCoefficient β ξ T hT) w S x s := by
  set wt : RGTorusPerfectEdgeMatching T → ℝ :=
    fun M => interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M with hwt
  have hw : ∀ M, 0 < wt M := fun M => by
    simp only [hwt, interactingWitnessCanonicalWeight_eq]
    refine mul_pos (F.torusWeight_positive β hβ ξ hξ T hT M) ?_
    unfold liquidEdgeWeightProduct
    refine Finset.prod_pos fun e _ => ?_
    split_ifs
    · exact w.c_pos
    · exact w.b_pos
    · exact w.a_pos
  have hZpos : 0 < ∑ M, wt M := by
    obtain ⟨M₀⟩ := hne
    exact lt_of_lt_of_le (hw M₀) (Finset.single_le_sum (fun M _ => (hw M).le)
      (Finset.mem_univ M₀))
  have hlaw : ∀ M, coefficientRgCanonicalLaw F hβ hξ T hT w hne M =
      ENNReal.ofReal (wt M) * (ENNReal.ofReal (∑ M', wt M'))⁻¹ := by
    intro M
    rw [coefficientRgCanonicalLaw_apply]
    simp_rw [coefficientRgCanonicalWeight_eq_ofReal F hβ hξ T hT w]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun M _ => (hw M).le)]
    convert rfl
  have hpoint : ∀ M, (if interactingWitnessEvent S x s M.1 then
        coefficientRgCanonicalLaw F hβ hξ T hT w hne M else 0) =
      ENNReal.ofReal (wt M * interactingWitnessIndicator (interactingWitnessEvent S x s M.1)) *
        (ENNReal.ofReal (∑ M', wt M'))⁻¹ := by
    intro M
    rw [hlaw]
    by_cases h : interactingWitnessEvent S x s M.1 <;>
      simp [h, interactingWitnessIndicator]
  have hu : ∀ M, 0 ≤ wt M * interactingWitnessIndicator (interactingWitnessEvent S x s M.1) :=
    fun M => by
      by_cases h : interactingWitnessEvent S x s M.1 <;>
        simp [interactingWitnessIndicator, h, (hw M).le]
  unfold coefficientRgPMFEventMass
  simp_rw [hpoint]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun M _ => hu M), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (Finset.sum_nonneg fun M _ => hu M),
    ENNReal.toReal_ofReal hZpos.le]
  unfold interactingWitnessCanonicalExpectation
  simp only [tsum_fintype, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hZpos.le)
  refine Finset.sum_le_sum fun M _ => ?_
  exact mul_le_mul_of_nonneg_left (hle M) (hw M).le

end
end TiltedIsing.Impl.Transfer
end

/-!
## `coefficientRgCanonicalEventMass_le_expectation` (UNCONDITIONAL)

Source: §5.6 [`sec:interacting-witnesses`] (`1_{ℬ_x(s)} ≤ T_{x,s}`), Theorem 5.1 [`thm:coefficient-rg`] (clause (iii) bounds the canonical
event probability), Theorem 5.48 [`thm:interacting-witness-tail`] (the tail theorem bounds `μ^can(T_{x,s})`). Lean: the PMF mass of
the witness event under `coefficientRgCanonicalLaw` is at most
`interactingWitnessCanonicalExpectation`, for any admissible `F`, weights `w`, torus, family `S` with
the pointwise comparison `hle` (proved for a condition-(W) family by
`interactingWitness_event_le_count_of_envelopeBounds`). No analytic premise.
-/

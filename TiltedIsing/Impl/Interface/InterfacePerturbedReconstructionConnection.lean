-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.LabelledConnectingUnionBudget
public import TiltedIsing.Impl.Sos.ConditionalLocalityMetric
import TiltedIsing.Impl.Interface.SosConditionalPatternCount
import TiltedIsing.Impl.Sos.ConditionalLocalityRate
public import TiltedIsing.Impl.Sos.HistoryScales

/-! # The rate of the marked connecting-union estimate -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.QuotientBudget TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section

/-- Apply the labelled union budget to the two marked alternatives. The index
retains the full histories and marks. The geometric premise supplies the
reference witness for low enhanced cost. The rooted count works directly
on the quotient and includes winding components (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedConnection_le_of_two_alternatives
    (k : ℝ) (hk : 0 < k) (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (n Θ₁ Θ₂ : ℕ+) {Ξ : Type*} [Countable Ξ]
        (union : Ξ → QPattern (diagonalLattice n Θ₁ Θ₂))
        {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Finset (QSite (diagonalLattice n Θ₁ Θ₂))) (r : ℕ)
        (bad : QSite (diagonalLattice n Θ₁ Θ₂) → Prop)
        (exceptional : Set Ω) (occurs : Ξ → Set Ω) (w Q : Ξ → ℝ),
      (∀ ξ, 0 ≤ w ξ) →
      (∀ ξ, μ (occurs ξ) ≤ ENNReal.ofReal (w ξ)) →
      (∀ U : QPattern (diagonalLattice n Θ₁ Θ₂), IsQPattern U →
        (∑' ξ : {ξ : Ξ // union ξ = U},
          ENNReal.ofReal (Real.exp ((k * β ^ (2 / 5 : ℝ) / 4) * Q ξ.1)) *
            ENNReal.ofReal (w ξ.1)) ≤ ENNReal.ofReal (Real.exp (b β * U.card))) →
      (∀ x ∈ A, ∀ ξ, x ∈ union ξ → IsQPattern (union ξ) →
        r ≤ sosConnectionDiameter n Θ₁ Θ₂ (union ξ) →
        Q ξ < historyThinThreshold β / 2 * (union ξ).card → bad x) →
      (∀ ω ∈ exceptional, ∃ x ∈ A, ∃ ξ, ω ∈ occurs ξ ∧ x ∈ union ξ ∧
        IsQPattern (union ξ) ∧ r ≤ sosConnectionDiameter n Θ₁ Θ₂ (union ξ)) →
      μ exceptional ≤ ENNReal.ofReal
        (C * A.card * Real.exp (-c * β ^ (3 / 10 : ℝ) * r) +
          ∑ x ∈ A, referenceIndicator (bad x)) := by
  obtain ⟨C, c, hC, hc, hconnect⟩ := LabelledBudget.labelledConnectingUnionBudget
  refine ⟨C, c * (k / 2) / 8, hC, by positivity, ?_⟩
  have hδlim : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [sosLocality_connectingRate (show 0 < k / 2 by positivity) hb 729,
    eventually_ge_atTop (1 : ℝ),
    hδlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 2))]
    with β hrate hβ hδlt
  intro n Θ₁ Θ₂ Ξ _ union Ω _ μ _ A r bad exceptional occurs w Q hw hocc hbudget hlow hcover
  let a := k * β ^ (2 / 5 : ℝ) / 4
  let δ := historyThinThreshold β / 2
  let t := 3 * |b β|
  have hapos : 0 < a := by dsimp [a]; positivity
  have hδpos : 0 < δ := by dsimp [δ, historyThinThreshold]; positivity
  have hδone : δ < 1 := by dsimp [δ]; linarith
  have he : k / 2 * β ^ (2 / 5 : ℝ) / 2 = a := by dsimp [a]; ring
  rw [he] at hrate
  have h := hconnect union (sosConnectionDiameter n Θ₁ Θ₂)
    (fun _ hU => sosConnectionDiameter_le_card _ hU.2) μ A r bad
    exceptional occurs w Q a t δ 729 hapos (by dsimp [t]; positivity) hδpos hδone hw hocc
  have hbudget' (U) (hU : IsQPattern U) :
      (∑' ξ : {ξ : Ξ // union ξ = U},
        ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1)) ≤
        ENNReal.ofReal (Real.exp (t * U.card)) := by
    apply (hbudget U hU).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    dsimp [t]
    linarith [le_abs_self (b β), abs_nonneg (b β)]
  refine (h hbudget' ?_ (sosConditionalLocality_connectedTriangleCount.2 _) hrate.1 ?_).trans ?_
  · intro x hx U hxU hU hdiam ξ hξ hcost
    subst U
    exact hlow x hx ξ hxU hU hdiam hcost
  · intro ω hω
    obtain ⟨x, hx, ξ, hocc, hxU, hU, hdiam⟩ := hcover ω hω
    exact ⟨x, hx, union ξ, hxU, hU, hdiam, ξ, rfl, hocc⟩
  · apply ENNReal.ofReal_le_ofReal
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Nat.cast_nonneg _))
    apply Real.exp_le_exp.mpr
    have hscaled := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrate.2 hc.le) (Nat.cast_nonneg r)
    dsimp only [δ, t]
    nlinarith only [hscaled]

end
end TiltedIsing.Impl.Interface

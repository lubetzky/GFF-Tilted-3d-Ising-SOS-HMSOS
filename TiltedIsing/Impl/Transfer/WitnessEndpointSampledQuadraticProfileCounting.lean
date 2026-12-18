-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticProfileComparison
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedScalar
import Mathlib.Tactic

/-! # Counting actual quadratic profiles at the sampled field normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- The number of contracted occurrences in a balanced colour profile is
exactly the total complement of the retained selections. Thus the
Gram weight depends only on the selection sizes when summing colours. -/
theorem witnessEndpoint_sampledProfile_contractedCount {r : ℕ}
    (d : JetKernelOneStepColorDatum r) :
    (∑ i, (d.degree i + 2 - d.retained i)) = d.pairs + d.pairs := by
  have hrow (i : Fin r) : d.retained i ≤ d.degree i + 2 := by
    rw [← (d.selection i).property]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hsum (i : Fin r) : d.degree i + 2 - d.retained i + d.retained i = d.degree i + 2 :=
    Nat.sub_add_cancel (hrow i)
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hsum i)
  rw [Finset.sum_add_distrib, ← d.external_eq, d.total_degree] at h
  exact Nat.add_right_cancel h

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The sampled field multiplier and the Gram reserve
fit the marked-degree counting estimate at each shell. The smallness
constants come from the ordinary shell budget. -/
theorem witnessEndpoint_sampledQuadraticBranchingReserve
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (H lo : ℝ) (C : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ)) H lo C)
    (j : ℕ) :
    let Z := O.referenceNormalization
    let t : ℂ := Real.sqrt (Z j / Z (j + 1))
    ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 9 / 10 := by
  intro Z t
  have h := sampledWitness_scalarReserve Z O.referenceNormalization_pos C
    (fun k => (hbudget.2.1 k).1) j
  change ‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt C.cΓ / C.ρ ≤ 3 / 4 at h
  have hGram : 0 ≤ Real.sqrt C.cΓ / C.ρ :=
    div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans C.rho_ge_one)
  linarith [C.gram_reserve]

/-- In the factorial-normalized quadratic sum the literal multiplier
`‖t‖²` is bounded by the two outgoing field weights in the counted
branching estimate. The bound has no dependence on a profile or a row. -/
theorem witnessEndpoint_sampledQuadraticBranchingFactor_le
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (t : ℂ) (Λ τ A : ℝ) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ) (hA : 0 ≤ A) :
    let g i := d.degree i + 2
    let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => g i - d.retained i)) : ℝ)
    A * (‖t‖ ^ 2 * Λ ^ r * τ ^ (d.pairs + d.pairs) * trees / ((r + 1).factorial : ℝ)) ≤
      A * ((4 * Λ ^ r / ((r + 1).factorial : ℝ)) * trees *
        (‖t / (Real.sqrt 2 : ℝ)‖ ^ 2 * τ ^ (∑ i, (g i - d.retained i)))) := by
  intro g trees
  rw [witnessEndpoint_sampledProfile_contractedCount d, norm_div, div_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let K := A * (‖t‖ ^ 2 * Λ ^ r * τ ^ (d.pairs + d.pairs) * trees / ((r + 1).factorial : ℝ))
  have hK : 0 ≤ K := by dsimp [K, trees]; positivity
  calc
    _ = K := rfl
    _ ≤ 2 * K := by linarith
    _ = _ := by dsimp only [K]; ring

end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalPartitionBounds
public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalNormalization
import TiltedIsing.Impl.Transfer.PhysicalInterfaceRootedFiniteness
import Mathlib.Tactic

/-! # The unperturbed-to-contour-weighted partition ratio, the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]

The proof of `prop:ising-joint-cutoff` bounds the unperturbed rooted partition function `Z₀`
by `e^{δ_β N₀}` times the contour-weighted one `Z` (the two displayed partition estimates
eq. (6.11) [`eq:physical-partition-ratio`] and `eq:interface-positive-budget` at `U = 0`, together with
`eq:ising-U-size`). The same two bounds are used inside
`isingJointCutoffNormalization_of_energyMoment_and_matchingFiber`; here they are combined into
the ratio itself, which the joint-window error needs (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing TiltedIsing.Impl.Interface TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.RGExternalDraft
open Filter Topology
open scoped ENNReal

/-- **Partition ratio.** For `β` large and every period triple with `n ≥ 3`, the unperturbed
rooted partition function is summable and at most `exp(δ(β) N₀)` times the contour-weighted
one, with `δ(β) → 0` as `β → ∞` (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). Conditional on the
matching-fiber budget identity and the rooted-polymer convergence input, exactly as
`isingJointCutoffNormalization_of_energyMoment_and_matchingFiber`. -/
theorem isingRootPartition_le_exp_mul_infinite_of_matchingFiber
    (hFiber : IsingUnperturbedMatchingFiberBudgetIdentity)
    (hP : RootedPolymerConvergenceInput) :
    ∃ (δ : ℝ → ℝ) (β₀ : ℝ), 0 < β₀ ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ β, 0 ≤ δ β) ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+), 3 ≤ (n : ℕ) →
        Summable (fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ => isingRootedUnperturbedWeight β J) ∧
        (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedUnperturbedWeight β J) ≤
          Real.exp (δ β * (torusArea n Θ₁ Θ₂ : ℝ)) *
            ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedInfiniteHeightWeight β J := by
  obtain ⟨Ci, bi, hCi, hi⟩ := isingUnperturbedRootPartition_budgetBound_of_matchingFiber hFiber
  obtain ⟨Cu, cu, bu, hCu, hcu, _, hu⟩ := isingRootClusterPotential_abs_le hP
  obtain ⟨bs, _, hsum⟩ := physicalInterfaceRoot_unperturbed_summable
  obtain ⟨bn, _, hn⟩ := physicalRootClusterPotential_nonpos hP
  let εI (β : ℝ) := interfacePositiveBudgetRate Ci β
  let εU (β : ℝ) := Cu * Real.exp (-cu * β)
  let δ (β : ℝ) := εI β + εU β
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have hI : Tendsto εI atTop (𝓝 0) := by
      have h := ((Real.tendsto_exp_neg_atTop_nhds_zero).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 64))).const_mul Ci
      simpa [εI, interfacePositiveBudgetRate, neg_div] using h
    have hU : Tendsto εU atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hcu).mpr tendsto_id)).const_mul Cu
      simpa [εU, neg_mul] using h
    simpa [δ] using hI.add hU
  have hδnonneg (β : ℝ) : 0 ≤ δ β := by
    unfold δ εI εU interfacePositiveBudgetRate
    positivity
  refine ⟨δ, max 1 (max bi (max bu (max (bs + 1) bn))), zero_lt_one.trans_le (le_max_left _ _),
    hδlim, hδnonneg, ?_⟩
  intro β hβ n Θ₁ Θ₂ hThree
  simp only [max_le_iff] at hβ
  obtain ⟨_, hβi, hβu, hβs, hβn⟩ := hβ
  have hbase : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      isingRootedUnperturbedWeight β I) := hsum β (by linarith)
  have hinf : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      isingRootedInfiniteHeightWeight β I) := by
    apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ hbase
    intro I
    unfold isingRootedUnperturbedWeight
    exact Real.exp_le_exp.mpr (add_le_of_nonpos_right (hn β hβn I))
  refine ⟨hbase, ?_⟩
  let φ := physicalRootGammaMatching n Θ₁ Θ₂
  have hφ := physicalRootGammaMatching_mem n Θ₁ Θ₂
  have hUpper := hi hThree φ hφ β hβi
  rw [isingUnperturbedPartitionENN_eq hThree φ hφ β hbase] at hUpper
  have hlo := isingInfiniteRootPartition_ge_ground β (εU β) hinf (hu β hβu)
  have hU' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hUpper
  let A : ℝ := torusArea n Θ₁ Θ₂
  let G : ℝ := Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂)
  calc
    (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedUnperturbedWeight β J)
        ≤ G * Real.exp (εI β * A) := hU'
    _ = Real.exp (δ β * A) * (G * Real.exp (-εU β * A)) := by
      rw [← mul_assoc, mul_comm (Real.exp (δ β * A)) G, mul_assoc, ← Real.exp_add]
      congr 2
      unfold δ
      ring
    _ ≤ Real.exp (δ β * A) *
        ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedInfiniteHeightWeight β J :=
      mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le

end TiltedIsing.Impl.Ising

end

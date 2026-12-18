-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSharpScalar
import Mathlib.Tactic

/-!
# Choosing the smaller polydisc for the sharp scalar recurrence

Once the self reserve
leaves a strict gap to the desired geometric rate, a positive polydisc
radius supplies both nonlinear absorption and branching summability.
-/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- Smallness of the local history and the initial remainder supplies
the two scalar conditions in the flow solution. The radius is chosen
before `ε` and `δ`; it is independent of scale, degree and range.

All constants preceding `ε₀` are fixed; `hgap` is the
strict carry/self reserve. The universally quantified `δ≤ε≤ε₀` supplies
the source's initial-smallness regime. Both conclusions are exactly the
absorption and branching conditions used in the kernel induction. -/
theorem jetSharpScalar_smallness (q₀ a b lam C K q : ℝ)
    (hb : 0 ≤ b) (hlam : 0 ≤ lam) (hK : 0 ≤ K)
    (hgap : q₀ + a < q) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε δ : ℝ, 0 ≤ ε → ε ≤ ε₀ → δ ≤ ε →
      q₀ + a + b * (K * δ + b * (C * ε) ^ 2 / (1 - q)) ≤ q ∧
      lam * (C * ε + K * δ + b * (C * ε) ^ 2 / (1 - q)) ≤ 1 := by
  let f : ℝ → ℝ := fun ε => q₀ + a + b * (K * ε + b * (C * ε) ^ 2 / (1 - q))
  let g : ℝ → ℝ := fun ε => lam * (C * ε + K * ε + b * (C * ε) ^ 2 / (1 - q))
  have hf : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hg : ContinuousAt g 0 := by dsimp [g]; fun_prop
  have hf0 : f 0 < q := by simpa [f] using hgap
  have hg0 : g 0 < 1 := by simp [g]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < q ∧ g ε < 1 :=
    (hf.tendsto.eventually_lt_const hf0).and (hg.tendsto.eventually_lt_const hg0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r / 2, by positivity, ?_⟩
  intro ε δ hε hεr hδε
  have hdist : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hε]
    linarith
  obtain ⟨hfe, hge⟩ := hball hdist
  have hδ := mul_le_mul_of_nonneg_left hδε hK
  constructor
  · apply le_trans _ hfe.le
    dsimp [f]
    have hh := mul_le_mul_of_nonneg_left hδ hb
    linarith
  · apply le_trans _ hge.le
    dsimp [g]
    apply mul_le_mul_of_nonneg_left _ hlam
    linarith

end TiltedIsing.Impl.RG

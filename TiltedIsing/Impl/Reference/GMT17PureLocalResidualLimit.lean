-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalFiniteResidual
public import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-!
# Transport from spatial jets to sampled local limits

At a fixed terminal scale, the finite-volume residual bounds turn
convergence of the true zero-momentum jets into convergence of the actual
sampled local values. The norm comparison is quantified at every
(L \ge M 2^J), so the argument also records the role of the large
finite-size parameter (M), GMT20 Appendix B.
-/

@[expose] public section

open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock

private theorem tendsto_of_sampler_error {E : Type*} [SeminormedAddCommGroup E]
    {f g : ℝ → E} {a : E} {D B M₀ : ℝ}
    (hg : Tendsto g atTop (𝓝 a))
    (h : ∀ M : ℝ, M₀ ≤ M → ∀ L : ℝ, M * D ≤ L → ‖f L - g L‖ ≤ B / M) :
    Tendsto f atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun L => ‖f L - g L‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M := max (max 1 M₀) ((|B| + 1) / ε)
    have hM : M₀ ≤ M := (le_max_right 1 M₀).trans (le_max_left _ _)
    have hpos : 0 < M := zero_lt_one.trans_le ((le_max_left 1 M₀).trans (le_max_left _ _))
    have hb : B / M < ε := (div_lt_iff₀ hpos).mpr (by
      have hm := (div_le_iff₀ hε).mp (le_max_right (max 1 M₀) ((|B| + 1) / ε))
      have hb := le_abs_self B
      nlinarith)
    refine ⟨M * D, fun L hL => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (h M hM L hL).trans_lt hb
  have hsum := hzero.add (tendsto_iff_norm_sub_tendsto_zero.mp hg)
  rw [zero_add] at hsum
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hsum
  exact Eventually.of_forall fun L => norm_sub_le_norm_sub_add_norm_sub (f L) (g L) a

/-- The sampled jets converge to the limits of the anchored jets when the
dimensionful residual is bounded by (B/M) above the dyadic size
threshold. This puts no size restriction on the limiting jet. -/
theorem localValuesConverge_of_dyadic_sampler_error (c0 : ℝ) (J : ℕ)
    (V : (L : ℝ) → Alg (irDim c0 L)) (F : ℝ → LocalValues) (r : LocalValues) (B M₀ : ℝ)
    (hν : ∀ w, Tendsto (fun L => (F L).nu w) atTop (𝓝 (r.nu w)))
    (hgrad : ∀ w, Tendsto (fun L => (F L).grad w) atTop (𝓝 (r.grad w)))
    (h4 : Tendsto (fun L => (F L).quartic) atTop (𝓝 r.quartic))
    (herror : ∀ M : ℝ, M₀ ≤ M → ∀ L : ℝ, M * 2 ^ J ≤ L →
      (∀ w, ‖(finiteLocalValues c0 L (V L)).nu w - (F L).nu w‖ ≤ B / M) ∧
      (∀ w, ‖(finiteLocalValues c0 L (V L)).grad w - (F L).grad w‖ ≤ B / M) ∧
      ‖(finiteLocalValues c0 L (V L)).quartic - (F L).quartic‖ ≤ B / M) :
    LocalValuesConverge c0 V ∧ limitLocalValues c0 V = r := by
  have eν (w : ℤˣ) := tendsto_of_sampler_error (hν w)
    (fun M hM L hL => (herror M hM L hL).1 w)
  have eg (w : ℤˣ) := tendsto_of_sampler_error (hgrad w)
    (fun M hM L hL => (herror M hM L hL).2.1 w)
  have e4 := tendsto_of_sampler_error h4 (fun M hM L hL => (herror M hM L hL).2.2)
  have e1 (w : ℤˣ) := (continuous_fst.tendsto (r.grad w)).comp (eg w)
  have e2 (w : ℤˣ) := (continuous_snd.tendsto (r.grad w)).comp (eg w)
  refine ⟨⟨fun w => ⟨_, eν w⟩, fun w => ⟨_, e1 w⟩, fun w => ⟨_, e2 w⟩, ⟨_, e4⟩⟩, ?_⟩
  have hv : (limitLocalValues c0 V).nu = r.nu := funext fun w => (eν w).limUnder_eq
  have hg : (limitLocalValues c0 V).grad = r.grad := funext fun w =>
    Prod.ext (e1 w).limUnder_eq (e2 w).limUnder_eq
  have hq : (limitLocalValues c0 V).quartic = r.quartic := e4.limUnder_eq
  cases r
  cases h : limitLocalValues c0 V
  simp_all

end TiltedIsing.Impl.Reference.GMT20Parameters

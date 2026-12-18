-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RGMarkedEnvelopeBounds
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Eventual marked fatness thresholds

The marked fatness parameters meet any fixed positive chart thresholds at
large temperature, uniformly in the torus, location and insertion size. -/

public section
namespace TiltedIsing.Impl.Transfer

open Filter TiltedIsing.Impl.RG
open scoped Topology

/-- The limits in condition (W) simultaneously meet arbitrary fixed chart
thresholds. -/
theorem witnessMarkedFatness_eventually {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (ε₀ R₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∀ᶠ β : ℝ in atTop, marked.epsilonMarked β ≤ ε₀ ∧ R₀ ≤ marked.markedRadius β := by
  filter_upwards [(tendsto_order.1 marked.epsilonMarked_tendsto_zero).2 ε₀ hε₀,
    marked.markedRadius_tendsto_top.eventually_ge_atTop R₀] with β hε hR
  exact ⟨hε.le, hR⟩

end TiltedIsing.Impl.Transfer

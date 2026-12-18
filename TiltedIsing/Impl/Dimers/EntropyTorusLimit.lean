-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusGibbs
import Mathlib.Tactic

/-!
# Two-parameter entropy squeeze for torus approximants

This version allows the finite upper block bound to carry an error tending to zero with the
block size; the finite grid estimate has an additional torus-boundary term that vanishes for
each fixed block (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open Filter

/-- Squeeze a normalized finite-volume entropy between a fixed-block approximation with a
vanishing upper error and the same block approximation with its collar loss. -/
theorem tendsto_of_additive_block_collar_bounds
    (x block err : ℕ → ℝ) (h : ℝ)
    (hblock : Tendsto block atTop (nhds h))
    (herr : Tendsto err atTop (nhds 0))
    (hupper : ∀ L, 0 < L → ∀ᶠ n in atTop, x n ≤ block L + err L)
    (hlower : ∀ L, 0 < L → ∀ᶠ n in atTop, block L - err L ≤ x n) :
    Tendsto x atTop (nhds h) := by
  have hupperBlock : Tendsto (fun L => block L + err L) atTop (nhds h) := by
    simpa using hblock.add herr
  have hlowerBlock : Tendsto (fun L => block L - err L) atTop (nhds h) := by
    simpa using hblock.sub herr
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨L, hLbound, hLpos⟩ :=
      (hlowerBlock.eventually (lt_mem_nhds ha)).and (eventually_gt_atTop 0) |>.exists
    filter_upwards [hlower L hLpos] with n hn
    exact lt_of_lt_of_le hLbound hn
  · intro b hb
    obtain ⟨L, hLbound, hLpos⟩ :=
      (hupperBlock.eventually (gt_mem_nhds hb)).and (eventually_gt_atTop 0) |>.exists
    filter_upwards [hupper L hLpos] with n hn
    exact hn.trans_lt hLbound

end TiltedIsing.Impl.Dimers

end

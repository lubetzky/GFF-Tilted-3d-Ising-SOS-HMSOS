-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.BoundedBirkhoff
public import TiltedIsing.External.BoundedBirkhoff

/-!
# Internal proof of the external input (bounded Birkhoff)

`TiltedIsing.Impl.Transfer.BoundedBirkhoffInput` holds: for a measure-preserving `S` of a
probability space and a measurable, essentially bounded real `h`, the Birkhoff averages
converge almost everywhere to a finite limit. The proof replaces `h` by an everywhere bounded
measurable representative `g` and applies
`ErgodicTheory.ae_exists_tendsto_birkhoffAverage_of_bounded`; the Birkhoff averages of `h` and
`g` agree on the conull set where `h (S^[k] ω) = g (S^[k] ω)` for all `k`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace TiltedIsing.Impl.Transfer

theorem boundedBirkhoffInput_holds : BoundedBirkhoffInput := by
  intro Ω _ μ _ S h hS hhm ⟨C, hC0, hC⟩
  set g : Ω → ℝ := fun ω => if |h ω| ≤ C then h ω else 0 with hg
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_le hhm.abs measurable_const) hhm measurable_const
  have hgC : ∀ ω, |g ω| ≤ C := fun ω => by
    simp only [hg]
    split_ifs with hω
    · exact hω
    · simpa using hC0
  have hae : ∀ᵐ ω ∂μ, h ω = g ω := by
    filter_upwards [hC] with ω hω
    simp [hg, hω]
  have hiter : ∀ᵐ ω ∂μ, ∀ k : ℕ, h (S^[k] ω) = g (S^[k] ω) := by
    rw [ae_all_iff]
    intro k
    exact (hS.iterate k).quasiMeasurePreserving.ae hae
  filter_upwards [ErgodicTheory.ae_exists_tendsto_birkhoffAverage_of_bounded hS hgm hgC, hiter]
    with ω hω hk
  have heq : ∀ n : ℕ, birkhoffAverage ℝ S h n ω = birkhoffAverage ℝ S g n ω := by
    intro n
    simp only [birkhoffAverage, birkhoffSum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hk k
  simpa only [heq] using hω

end TiltedIsing.Impl.Transfer

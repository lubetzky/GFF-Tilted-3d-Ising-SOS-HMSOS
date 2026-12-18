-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Dominated limits of signed shell contacts on the original tuple labels -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- A summable envelope on the absolute contact mass of each tuple suffices
for the nested signed sum used by the shell. The retained subsets within
each tuple form a finite type. -/
theorem nativePositionContactSeries_tendsto_of_tupleEnvelope
    {ι : Type*} {l : Filter ι} {I : ℕ → Type*}
    {K : ∀ r, I r → Type*} [∀ r p, Fintype (K r p)]
    (a : ι → ∀ r p, K r p → ℂ) (b : ∀ r p, K r p → ℂ)
    (M : ∀ r, I r → ℝ≥0∞) (hM : (∑' r : ℕ, ∑' p, M r p) < ⊤)
    (hBound : ∀ᶠ i in l, ∀ r p, (∑' k, ‖a i r p k‖ₑ) ≤ M r p)
    (hRow : ∀ r p k, Tendsto (fun i => a i r p k) l (𝓝 (b r p k))) :
    Tendsto (fun i => ∑' r : ℕ, ∑' p, ∑' k, a i r p k) l
      (𝓝 (∑' r : ℕ, ∑' p, ∑' k, b r p k)) := by
  have hFinite r : (∑' p, M r p) ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hM.ne r
  have hTuple : ∀ᶠ i in l, ∀ r p, ‖∑' k, a i r p k‖ₑ ≤ M r p :=
    hBound.mono fun i hi r p => enorm_tsum_le_tsum_enorm.trans (hi r p)
  refine tendsto_tsum_of_enorm_le_envelope _ _ _ hM.ne ?_ (fun r => ?_)
  · filter_upwards [hTuple] with i hi r
    exact enorm_tsum_le_tsum_enorm.trans
      (ENNReal.tsum_le_tsum (hi r))
  · refine tendsto_tsum_of_enorm_le_envelope _ _ _ (hFinite r)
      (hTuple.mono fun i hi => hi r) (fun p => ?_)
    simp only [tsum_fintype]
    exact tendsto_finsetSum _ (fun k _ => hRow r p k)

end TiltedIsing.Impl.Reference.Packet7R1

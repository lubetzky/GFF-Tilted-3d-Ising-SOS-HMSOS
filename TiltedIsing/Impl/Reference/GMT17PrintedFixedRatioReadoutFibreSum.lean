-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Grouping an absolutely summable signed readout by occurrence -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open scoped ENNReal

/-- The absolute mass of a marked readout controls the difference of
the two ordered root sums once each finite fibre has been identified.
Apply this independently to the scalar and the raw quartic. -/
theorem printedFixedRatio_readout_sub_le_of_signedFibres {I J : Type}
    (f : J → I) [∀ i, Fintype {m : J // f m = i}]
    (C P : I → ℂ) (M : J → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hC : Summable C) (hP : Summable P)
    (hM : (∑' m, ‖M m‖ₑ) ≤ ENNReal.ofReal B)
    (hF : ∀ i, (∑ m : {m : J // f m = i}, M m.val) = P i - C i) :
    (∑' m, M m) = (∑' i, P i) - (∑' i, C i) ∧
      ‖(∑' i, P i) - (∑' i, C i)‖ ≤ B := by
  have hm : Summable (fun m => ‖M m‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp (hM.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum := hm.of_norm.hasSum.tsum_fiberwise f
  have he (i : I) : (∑' m : {m : J // f m = i}, M m.val) = P i - C i := by
    rw [tsum_fintype, hF]
  have h := (hsum.congr_fun (fun i => (he i).symm)).tsum_eq
  rw [hP.tsum_sub hC] at h
  refine ⟨h.symm, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rw [h]
  simpa only [ofReal_norm] using (enorm_tsum_le_tsum_enorm.trans hM)

end TiltedIsing.Impl.Reference.GMT17Printed

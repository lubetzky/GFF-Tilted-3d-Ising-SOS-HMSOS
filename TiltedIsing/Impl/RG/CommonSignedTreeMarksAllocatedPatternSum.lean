-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksAllocatedActivity

/-! # The full positive sum over allocated source words -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped Classical BigOperators ENNReal

/-- Summing ordered words and their owner choices with the combined
ordering share gives each tuple of child multiplicities once. -/
theorem correctionAllocatedPattern_tsum {r : ℕ}
    (f : (Fin r → FirstBulkSourceMultiIndex) → ℝ≥0∞) :
    (∑' (m : ℕ) (e : Fin m → CoefficientRgEdge) (owner : Fin m → Fin r),
      let μ := (↑(List.ofFn fun k => (owner k, e k)) :
        Multiset (Fin r × CoefficientRgEdge)).toFinsupp
      ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) *
        f (fun i => μ.curry i)) = ∑' u, f u := by
  let W (m : ℕ) := (Equiv.prodComm (Fin m → CoefficientRgEdge) (Fin m → Fin r)).trans
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin r) (fun _ => CoefficientRgEdge)).symm
  calc
    _ = ∑' (m : ℕ) (v : Fin m → Fin r × CoefficientRgEdge),
        let μ := (↑(List.ofFn v) : Multiset (Fin r × CoefficientRgEdge)).toFinsupp
        ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) *
          f (fun i => μ.curry i) := by
      apply tsum_congr
      intro m
      let g (v : Fin m → Fin r × CoefficientRgEdge) :=
        let μ := (↑(List.ofFn v) : Multiset (Fin r × CoefficientRgEdge)).toFinsupp
        ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) *
          f (fun i => μ.curry i)
      exact (ENNReal.tsum_prod' (f := g ∘ W m)).symm.trans ((W m).tsum_eq g)
    _ = _ := tsum_allocated_multiplicities r f

end TiltedIsing.Impl.RG.P188

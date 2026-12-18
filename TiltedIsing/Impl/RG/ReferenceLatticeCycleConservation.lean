-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCarrier
public import TiltedIsing.Impl.RG.ReferenceDensityGroupedWick
import TiltedIsing.Impl.RG.ReferenceDensityCycleTraceReindex
import Mathlib.Tactic

/-! # Transfer conservation for carrier cycles -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A carrier cycle with nonzero total transfer vanishes at every cutoff. -/
theorem referenceLatticeCarrierGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero
    {A : Type*} [Fintype A] [DecidableEq A]
    (D : ReferenceLatticeCarrierDatum) (χ : A → Bool) (p : A → ℤ × ℤ)
    (hp : (∑ i, p i) ≠ 0) :
    referenceDensityGroupedCycleWeight
      (fun i => referenceLatticeCarrierDensityMatrix D (χ i) (p i))
      (fun j => D.volume * D.multiplier (referenceLatticeCarrierDecode D j).1
        (referenceLatticeCarrierDecode D j).2) = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro σ _
  have hprod : (∏ i, referenceLatticeCarrierDensityMatrix D (χ i) (p i)
        (b i) (b (σ.val i)) *
      (D.volume * D.multiplier (referenceLatticeCarrierDecode D (b i)).1
        (referenceLatticeCarrierDecode D (b i)).2)) = 0 := by
    by_contra hn
    apply hp
    apply referenceDensityCycleTrace_totalTransfer_eq_zero σ.val p
      (fun i => (referenceLatticeCarrierDecode D (b i)).2.val)
    intro i
    by_contra hbad
    have hz : referenceLatticeCarrierDensityMatrix D (χ i) (p i) (b i) (b (σ.val i)) = 0 := by
      simp only [referenceLatticeCarrierDensityMatrix]
      exact ite_eq_right (fun h => hbad h.2.2)
    exact (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)) (by simp [hz])
  rw [hprod, mul_zero]

end TiltedIsing.Impl.RG

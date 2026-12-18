-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeGroupedZeroSector
public import TiltedIsing.Impl.RG.ReferenceLatticePhysicalCycleLimits
import Mathlib.Tactic

/-! # Fixed-transfer zero-sector cancellation -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- With the zero-transfer bubble limit supplied, a connected grouped weight with
one zero-transfer and one nonzero-transfer current vanishes in the UV limit. -/
theorem referenceLatticeCarrierGroupedWickWeight_tendsto_zero_of_zeroBubble
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (hzeroBubble : ∀ ω : Bool, ∃ c : ℂ,
      Tendsto (fun N => referenceLatticeTorusBubble profile B hB N ω 0) atTop (𝓝 c))
    {V : Type*} [Fintype V] [LinearOrder V] (degree : V → ℕ)
    (χ : (v : V) → Fin (degree v) → Bool) (p : (v : V) → Fin (degree v) → ℤ × ℤ)
    (z : V → Bool) (hz : ∀ v i, z v = decide (p v i = 0))
    (v w : V) (i : Fin (degree v)) (j : Fin (degree w))
    (hi : p v i = 0) (hj : p w j ≠ 0) :
    Tendsto (fun N => referenceLatticeCarrierGroupedWickWeight
      (referenceLatticeDatum profile B hB N) degree χ p) atTop (𝓝 0) := by
  let q := Fintype.card (Σ v, Fin (degree v))
  let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
  let owner (i : Fin q) := (e.symm i).1
  let pp (i : Fin q) := p (e.symm i).1 (e.symm i).2
  let cc (i : Fin q) := χ (e.symm i).1 (e.symm i).2
  have hz' : ∀ i, z (owner i) = decide (pp i = 0) := fun i => hz _ _
  have hs : pp (e ⟨v, i⟩) = 0 := by
    dsimp only [pp]
    rw [e.symm_apply_apply]
    exact hi
  have ht : pp (e ⟨w, j⟩) ≠ 0 := by
    dsimp only [pp]
    rw [e.symm_apply_apply]
    exact hj
  obtain ⟨A, hlim, _, hpair, hlong⟩ :=
    referenceLatticeTorusCycleLimits_of_zeroBubble profile B hB hzeroBubble cc pp
  have h := referenceLatticeGroupedWickSum_tendsto_zero_of_cycleLimits owner pp z hz'
    (e ⟨v, i⟩) (e ⟨w, j⟩) hs ht
    (fun N => Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum profile B hB N))))
    (fun N i => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (cc i) (pp i))
    (fun N k => (referenceLatticeDatum profile B hB N).volume *
      (referenceLatticeDatum profile B hB N).multiplier
        (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1
        (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)
    A hlim hpair hlong
  unfold referenceLatticeCarrierGroupedWickWeight
  simpa only [mul_zero] using h.const_mul (referenceDensityPairedOccurrenceFamily owner).wickSign

end TiltedIsing.Impl.RG

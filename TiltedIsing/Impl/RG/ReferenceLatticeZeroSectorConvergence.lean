-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroBubbleTail
public import TiltedIsing.Impl.RG.ReferenceLatticeZeroSectorLimit

/-! # Unconditional fixed-transfer zero-sector cancellation -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- A connected grouped weight with a zero-transfer and a nonzero-transfer
current vanishes after removing the UV cutoff. -/
theorem referenceLatticeCarrierGroupedWickWeight_tendsto_zero
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    {V : Type*} [Fintype V] [LinearOrder V] (degree : V → ℕ)
    (χ : (v : V) → Fin (degree v) → Bool) (p : (v : V) → Fin (degree v) → ℤ × ℤ)
    (z : V → Bool) (hz : ∀ v i, z v = decide (p v i = 0))
    (v w : V) (i : Fin (degree v)) (j : Fin (degree w))
    (hi : p v i = 0) (hj : p w j ≠ 0) :
    Tendsto (fun N => referenceLatticeCarrierGroupedWickWeight
      (referenceLatticeDatum profile B hB N) degree χ p) atTop (𝓝 0) :=
  referenceLatticeCarrierGroupedWickWeight_tendsto_zero_of_zeroBubble profile B hB
    (referenceLatticeTorusBubble_zero_tendsto profile B hB) degree χ p z hz v w i j hi hj

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCarrierDensity
import Mathlib.Tactic

/-! # Labelled test calibration on the finite Ward carrier

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. The periodized Fourier coefficient is
evaluated in the original momentum chart, and each label uses its own
initial outgoing density. Both original labels can use this transport
independently, with their own chirality and physical test.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The image of a periodized native test is the canonical Fourier
insertion with its native density calibration. The minus sign records
the reversal of the native field order in the canonical density. -/
theorem packet7C3WardCarrierFieldMap_periodizedDensity
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (g : ℂ) (L : ℝ) (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (ω : ℤˣ) (Jhat : (ℝ × ℝ) → ℂ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let b := gmt20NativeUVRadius N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim b L))
    F (packet7C3WardTestedDensity G g L N ω (packet7C3WardPeriodizedFourier G L Jhat)) =
      (-packet7C3WardLabelCalibration G g ω) •
        ∑ k ∈ packet7C3WardTransferSet L N,
          Jhat (P.chart (packet7C3WardPeriodicMode L k)) •
            referenceLatticeCarrierDensityFourier D (decide (ω = 1)) k := by
  intro P D b F
  rw [packet7C3WardTestedDensity_periodizedFourier G g L hL N ω Jhat, map_smul, map_sum]
  simp only [Finset.smul_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := packet7C3WardCarrierFieldMap_densityMode G hχ L hL hB N ω k
  change F (packet7C3WardDensityMode G L N ω k) =
    (-(P.sqrtDisc : ℂ)⁻¹) • referenceLatticeCarrierDensityFourier D (decide (ω = 1)) k at h
  rw [h]
  simp only [smul_smul]
  congr 1
  simp only [packet7C3WardLabelCalibration, P, mul_inv_rev]
  ring

end TiltedIsing.Impl.Reference

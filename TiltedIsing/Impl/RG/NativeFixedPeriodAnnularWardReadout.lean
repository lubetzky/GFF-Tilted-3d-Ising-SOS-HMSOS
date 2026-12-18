-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodAnnularSourceInsertion
import Mathlib.Tactic

/-! # The chiral insertions as a reference annular source -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Height
open scoped FourierTransform SchwartzMap

/-- Summing the two calibrated chiral insertions gives exactly the finite
reference annular source insertion on the honeycomb carrier. -/
theorem packet9_nativeChiralSources_eq_carrierAnnularInsertion
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (a : EdgeSourceProfiles) (k : ℕ+)
    (hcomp : ∀ ω, HasCompactSupport
      (𝓕 (packet9FullWardReferenceTest G u c a k ω : ReferenceSamplingPlane → ℂ))) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L))
    F (∑ ω : Bool, gmt20NativeProfileInsertion P packet7C3UVProfile L N
      (fun w q => if w = packet9WardUnit ω then
        packet9BareProfileFourier
          (fun (_ : Fin 1) ω' => packet9TransportedSourceR c a k ω')
          (packet9InitialDensity G u) 0 w q else 0)) =
      referenceLatticeCarrierSourceInsertion D
        (referenceLatticeAnnularSource (L • 1) hB
          (fun ω => packet9FullWardReferenceTest G u c a k ω) hcomp) := by
  intro P D F
  rw [map_sum]
  rw [packet9_referenceCarrierAnnularSourceInsertion_eq_wardTransferSum
    G hχ L hL hB N (fun ω => packet9FullWardReferenceTest G u c a k ω) hcomp]
  apply Finset.sum_congr rfl
  intro ω hω
  rw [packet9_chiralInsertion_eq_honeycombWardTest_transferSum
    G hχ L hL hB N u c a k ω]

end TiltedIsing.Impl.RG.Weak51

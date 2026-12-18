-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedCovariance
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedWrap
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # The signed retained test of the actual restored history -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A retained position test in the restored C.3 history agrees with
the same signed test in native placement coordinates. The actual Wick
entry pays its signed covariance factor once per contracted pair, and
the outgoing wrap character is the same in the two length units
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCenteredProjectedRestoredHistory_test_eq_scaledPlacement
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (L : ℝ) [hL : Fact (0 < L)] [Fact (0 < packet7InitialRadius D / 2 * L)]
    {V : Type*} [Fintype V] [LinearOrder V] {q n d t : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length) (b w : Fin q → ℤˣ × (ℝ × ℝ))
    (anchor : Fin t ⊕ Fin 0) (out : (Fin t ⊕ Fin 0) → ℝ × ℝ)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let K : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i k => ∑ l,
      packet7C3RetainedPositionProbe c L T a (decide ((b i).1 = 1),true) (s • (b i).2) (phiIdx l false) *
      nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L T a (decide ((w k).1 = 1),false) (s • (w k).2) (phiIdx l true)
    let y := fun i => s • out i
    (referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
      F (referenceUV_wrapReanchor T anchor y)) * referenceUV_markedDensity A id id e K u S H =
      (-(P.sqrtDisc : ℂ) / (s : ℂ))^q *
        ((referenceUV_liftSign (referenceUV_wrapImages L anchor out) *
          F (fun i => s • referenceUV_wrapReanchor L anchor out i)) *
          referenceUV_markedDensity A id id e (nativeReceivingPlacementCovariance D g j L b w) u S H) := by
  intro P c s T a K y
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  have hrestore (x : ℝ × ℝ) : s⁻¹ • (s • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hK : K = (-(P.sqrtDisc : ℂ) / (s : ℂ)) •
      nativeReceivingPlacementCovariance D g j L b w := by
    have h := nativeCenteredRestoredCovariance_eq_scaledPlacement D g hL.out j
      (fun i => ((b i).1, s • (b i).2)) (fun i => ((w i).1, s • (w i).2))
    change K = (-(P.sqrtDisc : ℂ) / (s : ℂ)) •
      nativeReceivingPlacementCovariance D g j L
        (fun i => ((b i).1, s⁻¹ • (s • (b i).2))) (fun i => ((w i).1, s⁻¹ • (s • (w i).2))) at h
    simpa only [hrestore] using h
  obtain ⟨hpos,himages⟩ := nativeCenteredProjectedWrap_dilate s L hs anchor out
  change (referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
      F (referenceUV_wrapReanchor T anchor y)) * _ = _
  rw [himages, funext hpos, hK, nativeCenteredProjectedHistory_covariance_smul]
  ring

end TiltedIsing.Impl.Reference.Packet7R1

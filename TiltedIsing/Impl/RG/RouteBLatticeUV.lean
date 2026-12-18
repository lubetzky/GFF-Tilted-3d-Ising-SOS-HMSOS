-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedLatticeUVTesting
public import TiltedIsing.Impl.RG.NativeSourceShellRadiusByEdgeSet

import all TiltedIsing.Impl.RG.NativeSourceShellRadiusByEdgeSet
import Mathlib.Tactic

/-! # The lattice UV estimate on the selected native response -/

public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Transfer
open scoped PNat

namespace TiltedIsing.Impl.RG.Weak51

/-- The support-indexed Taylor contract on the stopped run already gives
the stretched exponential envelope of the actual ultraviolet coefficients.
Testing these coefficients gives the lattice UV term of the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]. -/
theorem packet9RouteBLatticeUVBound_of_sourceShellByEdgeSet
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    (hNative : T.SourceShellSummabilityByEdgeSet)
    (hUV : ∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) :
    ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧
      ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₀ ≤ k →
        ‖packet9TaylorPairing (fun e => (B.sourceFunctional e).ultraviolet)
          (packet9LatticeProfiles a k)‖ ≤ C * (((k : ℕ) : ℝ)) ^ (2 - (m : ℝ)) := by
  obtain ⟨C, c, hC, hc, _, Wuv, _, hSym, _, hZero, _, _, hBound, _, hExp⟩ := hNative
  have hUVexp (E : Finset CoefficientRgEdge) :
      ∃ r : ℝ, 0 < r ∧ ∀ A : CoefficientRgFiniteSource E, ‖A‖ < r →
        HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => Wuv m (fun i => (e i).1)) A) ((B.sourceFunctional E).ultraviolet A) := by
    obtain ⟨r, hr, hAt⟩ := hExp E
    refine ⟨r, hr, fun A hA => ?_⟩
    rw [hUV E]
    exact (hAt A hA).2
  have hUniform (m : ℕ) (e : Fin m → CoefficientRgEdge) : ‖Wuv m e‖ ≤ C ^ m :=
    (hBound m e).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))))
  let s := infraredScale T.native.shell 0
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  intro m hm ε R S
  obtain ⟨C', hC', hTest⟩ := packet9LatticeUV_tested_le_of_tupleBound B m hm
    (C₀ := C ^ m) (rate := c * Real.sqrt s) (by positivity) (by positivity) (fun e => by
      rw [tupleReadout_eq_of_symmetric_expansion_byEdgeSet
        (fun E => (B.sourceFunctional E).ultraviolet) Wuv hC hUniform hZero hSym hUVexp e]
      simpa only [s, Real.sqrt_mul hs.le, neg_mul, mul_assoc] using hBound m e) ε R S
  exact ⟨1, C', hC', fun a ha k _ => (hTest a ha k).2⟩

end TiltedIsing.Impl.RG.Weak51
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall
public import TiltedIsing.Impl.RG.NativeSourceShell
import Mathlib.Tactic

/-!
# The chain to T4 with its inputs in their final form

`packet8_edgeSpectralExpansion_of_labelled_native` is PROVEN UNDER FURTHER ASSUMPTIONS. The named
inputs, and nothing else beyond the hypotheses of `packet8_edgeSpectralExpansion_of_inputs`:

* `hsmall`, `hg₀`, `hr₀`: the clause of `lem:reference-terminal-tail` on Fourier supported pairs for
 real `|g| < g₀`, `0 < r ≤ r₀` (`Packet8ReferenceTerminalTailClauseSmall`, delivered by the 
 `packet9TerminalTailClause_of_terminalTail`), with `g = R.coupling T.quarticLimit`;
* `hW`, `hUV`: the Ward and ultraviolet inputs in the pair form (`WardInputsPairs.lean`);
* `hP5`: the plane shell multiplier in the labelled form `Packet8PlaneShellMultiplierLabelled`;
* `hP4`: eq. (5.73) [`eq:two-density-shell`] for the coupled multipliers built from the labelled ones;
* `hN`: `lem:source-shell-summability` at the native member
 (`Packet8NativeTrajectoryAt.SourceShellSummability`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology FourierTransform SchwartzMap ContDiff

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer

noncomputable section

/-- **T4 from the clause on a small ball at small coupling, the labelled plane shell multiplier and the native
statement of `lem:source-shell-summability`.** PROVEN UNDER FURTHER ASSUMPTIONS (the named inputs
in the module docstring). -/
theorem packet8_edgeSpectralExpansion_of_labelled_native
    {ν : StationaryErgodicLozengeLaw} {Fs : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hF : EdgeSpectralDensity ν Fs)
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    {T : Packet8NativeTrajectoryAt hb hx w d} (Mem : Packet8NativeSelectedMemberAt ν T)
    {R : Packet8ReferenceDensityHistory T.native} {C : ℝ}
    (Md : Packet8NativeSelectedDensityAt Mem R C)
    (hread : Packet9ReferenceRunReadsNative T.native R (R.coupling T.quarticLimit))
    {m : ℝ} (hm0 : 0 < m) (hm : ∀ r, m ≤ coefficientRgLiquidEdgeWeight w r) (hCd : C * d < m)
    (hg : |R.coupling T.quarticLimit| < 4 * Real.pi * (packet7C3Parameters T.native).discriminant)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {g₀ r₀ : ℝ} (hsmall : Packet8ReferenceTerminalTailClauseSmall T.native g₀ r₀)
    (hg₀ : |R.coupling T.quarticLimit| < g₀) (hr₀ : r ≤ r₀)
    (hW : Packet8WardMultiplierInputPair T.native (R.coupling T.quarticLimit) r)
    (hUV : Packet8UVMultiplierInputPair T.native (R.coupling T.quarticLimit) r)
    {Dl : ℕ → Bool → Bool → ℝ × ℝ → ℂ}
    (hP5 : Packet8PlaneShellMultiplierLabelled T.native (R.coupling T.quarticLimit)
      (packet8NativeBall r) Dl)
    (hP4 : Packet8TwoDensityShell T r (fun j i t k => ∑ ω₁, ∑ ω₂,
      packet9ChiralityTransport T.native Md.c i ω₁ * packet9ChiralityTransport T.native Md.c t ω₂ *
        Dl j ω₁ ω₂ k))
    (hN : T.SourceShellSummability) :
    EdgeSpectralExpansion (fun p a b => Fs a b (momentumTorusPoint p))
      (packet8HeightDispersionOfChart T.native) :=
  packet8_edgeSpectralExpansion_of_pairInputs_smallClause hF Mem Md hread hm0 hm hCd hg hr hr1
    hsmall hg₀ hr₀ hW hUV
    (packet8PlaneShellMultiplier_of_labelled
      (packet8PlaneRunBilinearFor_of_clause (hsmall.testPairs hg₀ hr hr₀))
      (packet9ChiralityTransport T.native Md.c) hP5)
    hP4 hN.shellSeries hN.shellPointwise hN.uvPointwise

end

end TiltedIsing.Impl.RG.Weak51


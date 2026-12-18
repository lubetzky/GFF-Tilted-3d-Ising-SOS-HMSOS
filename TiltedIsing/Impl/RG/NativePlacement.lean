-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.EdgeSpectralChain
import Mathlib.Tactic

/-!
# Placement of the cold mass `d` in the chain to T4

The chain `packet8_edgeSpectralExpansion_of_labelled_native` asks, besides the named inputs, for

* `C * d < m` (the lower bound `m` of the liquid weights),
* `|R.coupling T.quarticLimit| < 4 π Δ` (`Δ = (packet7C3Parameters T.native).discriminant`),
* `|R.coupling T.quarticLimit| < g₀` and `r ≤ r₀` (the clause of `lem:reference-terminal-tail` on a
 small ball, `Packet8ReferenceTerminalTailClauseSmall T.native g₀ r₀`),
* `r ≤ 1`.

`packet8_edgeSpectralExpansion_of_labelled_native_placed` reduces the first three smallness
conditions to ONE inequality `C * d < min m (min g₀ (4 π Δ))` (with `|g| ≤ C * d` from
`Md.coupling_small`) and the two radius conditions to `r ≤ min 1 r₀`. `g₀`, `r₀` are parameters.
`packet8_placement_eventually` places `d = B * exp (-q * β ^ (2/5))`, the cold mass of
`Packet8NativeLawSelection.trajectory`, below any fixed `ε > 0` for large `β`.

PROVEN here: both statements, as conditional helpers (names `..._placed`); the named inputs of the
chain are unchanged. NOT proven here, and needed for a consumer that wants `d` small at all large
`β` (all three constants must precede `β`): (i) `g₀`, `r₀` of the clause uniform in the family
member (`T.native` depends on `β, x, y, w`); (ii) a uniform positive lower bound of
`4 π (packet7C3Parameters T.native).discriminant` over the family; (iii) `C` of `Md` and `m`
uniform in the family.
-/

@[expose] public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer

noncomputable section

/-- The cold mass `B * exp (-q * β ^ (2/5))` of `Packet8NativeLawSelection.trajectory` times any
constant is eventually below any positive `ε`. -/
theorem packet8_placement_eventually (C B q ε : ℝ) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ β : ℝ in atTop, C * (B * Real.exp (-q * Real.rpow β (2 / 5))) < ε := by
  have h1 : Tendsto (fun β : ℝ => Real.rpow β (2 / 5)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h2 : Tendsto (fun β : ℝ => -q * Real.rpow β (2 / 5)) atTop atBot :=
    h1.const_mul_atTop_of_neg (neg_neg_of_pos hq)
  have h3 : Tendsto (fun β : ℝ => Real.exp (-q * Real.rpow β (2 / 5))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  have h4 := (h3.const_mul B).const_mul C
  rw [mul_zero, mul_zero] at h4
  exact h4.eventually (gt_mem_nhds hε)

/-- **T4 with the smallness of `d` placed.** PROVEN UNDER FURTHER ASSUMPTIONS (the named inputs of
`packet8_edgeSpectralExpansion_of_labelled_native`). The smallness hypotheses `hCd`, `hg`, `hg₀` of
that chain follow from `hd` and `|R.coupling T.quarticLimit| ≤ C * d` (`Md.coupling_small`), and
`r ≤ 1`, `r ≤ r₀` from `hrmin`. -/
theorem packet8_edgeSpectralExpansion_of_labelled_native_placed
    {ν : StationaryErgodicLozengeLaw} {Fs : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hF : EdgeSpectralDensity ν Fs)
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    {T : Packet8NativeTrajectoryAt hb hx w d} (Mem : Packet8NativeSelectedMemberAt ν T)
    {R : Packet8ReferenceDensityHistory T.native} {C : ℝ}
    (Md : Packet8NativeSelectedDensityAt Mem R C)
    (hread : Packet9ReferenceRunReadsNative T.native R (R.coupling T.quarticLimit))
    {m : ℝ} (hm0 : 0 < m) (hm : ∀ r, m ≤ coefficientRgLiquidEdgeWeight w r)
    {g₀ r₀ : ℝ}
    (hd : C * d < min m (min g₀ (4 * Real.pi * (packet7C3Parameters T.native).discriminant)))
    {r : ℝ} (hr : 0 < r) (hrmin : r ≤ min 1 r₀)
    (hsmall : Packet8ReferenceTerminalTailClauseSmall T.native g₀ r₀)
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
      (packet8HeightDispersionOfChart T.native) := by
  have hd₁ : C * d < m := hd.trans_le (min_le_left _ _)
  have hd₂ : C * d < g₀ := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd₃ : C * d < 4 * Real.pi * (packet7C3Parameters T.native).discriminant :=
    hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact packet8_edgeSpectralExpansion_of_labelled_native hF Mem Md hread hm0 hm hd₁
    (Md.coupling_small.trans_lt hd₃) hr (hrmin.trans (min_le_left _ _)) hsmall
    (Md.coupling_small.trans_lt hd₂) (hrmin.trans (min_le_right _ _)) hW hUV hP5 hP4 hN

end

end TiltedIsing.Impl.RG.Weak51


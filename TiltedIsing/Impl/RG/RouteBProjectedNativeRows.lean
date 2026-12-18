-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedShellPrices
public import TiltedIsing.Impl.RG.RouteBPhysicalScaledAdmissibility
import TiltedIsing.Impl.RG.RouteBPhysicalSourceTable

/-! # Native rows at the common Route B prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Lozenge Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Transfer
open scoped ENNReal NNReal

/-- The projected H₄ rows follow from the corrected endpoint at the common
prices, the ordinary endpoint and history bounds, and the selected density
transfer. The interval of allowed source scales can be intersected with
the reference interval before the common scale is chosen. -/
theorem packet8RouteBProjected_nativeRows_of_causalCaps_and_ordinaryPrice
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (hPoint : T.ShellPointwise)
    {N : Packet8NativeSelectedMemberAt ν T} {R : Packet8ReferenceDensityHistory T.native}
    {L P : ℝ} (S : Packet8NativeSelectedDensityAt N R L) (hP₀ : 0 ≤ P) (hP : L * d ≤ P)
    {a c K₀ : P188.Pos} {r : ℝ≥0} (hCorr : P188.Corrected T a c K₀ r) (hr : 0 < r)
    (hCov : PhysicalT2SourceCovariant T.outer.shell.p T.correctedSource)
    (C : JetFlowConstants) {B M K cPlanar Cp : ℝ}
    (hCaps : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    {κ b ρ Cend Cz Cs c₁ cΓ δ : ℝ}
    (hκ : 0 ≤ κ) (hκC : κ ≤ C.κ) (hb₀ : 0 < b)
    (hρ : 0 < ρ) (hEnd : 0 < Cend) (hCs : 0 < Cs)
    (h₁ : 2 * C.c₁ ≤ c₁) (hΓ : 2 * C.cΓ ≤ cΓ) :
    let Y₀ := packet8NativeRunYPhysical T
    let s := infraredScale T.native.shell 0
    12 * κ * Real.sqrt s ≤ a.val → b * Real.sqrt s ≤ c.val →
    wickJoinedNormAt Y₀.ordinary κ b s ≤ ENNReal.ofReal δ →
    (∀ j, ‖(Y₀.history j).1‖ ≤ δ ∧ ‖(Y₀.history j).2‖ ≤ Cz * δ ^ 2 ∧
      ‖Y₀.outgoing j‖ ≤ Cz * δ ^ 2) →
    ∃ cap > (0 : ℝ), ∀ ell, 0 < ell → ell ≤ cap →
      Packet8RouteBProjectedNativeRowsAt T ell c₁ cΓ ρ Cend Cz Cs κ b δ := by
  intro Y₀ s ha hc hOrd hHist
  obtain ⟨cap, hcap, hAdm⟩ := packet8RouteBProjected_scaledAdmissible_of_ordinary_and_table
    T hCorr hr hCov hκ hb₀ hρ hEnd hCs (hCaps.2.1 0) ha hc hOrd (fun j => by
      obtain ⟨hQ, hz, hOut⟩ := hHist j
      exact ⟨hQ, hz, hOut, packet8RouteBProjected_sourceTable_of_density S hP₀ hP j,
        packet8RouteBProjected_shellPrices_of_causalCaps T hT C hCaps hκ hκC h₁ hΓ 1 j⟩)
  exact ⟨cap, hcap, fun ell hell hle => ⟨hPoint, hAdm ell hell hle⟩⟩

end TiltedIsing.Impl.RG.Weak51

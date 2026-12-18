-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8ExplicitComparisonCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonTerminal

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Topology

/-- Use the aligned UV winding estimate on the comparison initializer's
grid, with the terminal floor supplying the bound at the initial shell. -/
theorem s8Stopped_comparisonUVWinding_of_explicitComparisonCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    {pressure : {x : ℝ // 0 < x}} {lo extBound ρW : ℝ}
    {hlo : 0 < lo} {hExt : 0 < extBound} {hρW : 0 < ρW}
    {hFree : ∀ i : W.weights, pressure.val ≤ freeDimerPressure i.val}
    (hGuard : S8SelectedExplicitComparisonCaps S hL hP pressure hlo hExt hρW hFree) :
    ∃ κMax c C B : ℝ, 0 < κMax ∧ 0 < c ∧ 0 < C ∧ 0 < B ∧
    ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ (F.D.slice β).betaRange, ∃ N₀ : ℕ,
    ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β), N₀ ≤ p.T.scale →
      let O := S.P.O p.i p.y
      let A := movingNativeChart O
      ∀ (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
        (selected : Fin 2 → Fin p.G.modes),
      PhysicalT3TerminalGeometry p.G A u selected p.frame.J lo (2 * lo) →
      ∀ r : ℝ, r ≠ 0 →
      ∀ (o : (HexCoord ⧸ rgPeriodLattice p.T.basis) → HexCoord),
        (∀ q, (o q : HexCoord ⧸ rgPeriodLattice p.T.basis) = q) →
      ∀ {κ : ℝ} (hκ : 0 ≤ κ), κ ≤ κMax → ∀ E : Finset CoefficientRgEdge,
      physicalT3_uvSmoothAlternatingWindingAt (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
        (S.P.cut p.i) r o E κ ρW O.shell.dStar.val c C B hκ hρW O.shell.dStar.property := by
  let w := physicalT3_uvSmoothAlternatingWindingAt_on_alignedMember_of_caps
    F.D W hL hP S.support.property S.H.property hlo hExt hρW
  obtain ⟨κMax, c, C, B, hκMax, hc, hC, hB, hWinding⟩ :=
    w.choose_spec.2 S.P hGuard.windingScale hGuard.externalMass
  refine ⟨κMax, c, C, B, hκMax, hc, hC, hB, hWinding.mono ?_⟩
  intro β hβ hb
  obtain ⟨N₀, hAt⟩ := hβ hb
  refine ⟨N₀, ?_⟩
  intro Nseed p hFloor O A u selected hGeo r hr o ho κ hκ hκMax' E
  exact hAt p.ξ.val (coefficientRgSlopeMemSlice F.range p.ξ.property β) p.cert
    p.hT hFloor p.shape (p.shellFloors_of_terminalGeometry selected u hGeo).2
    p.G p.i p.frame p.hf r hr p.unit.1 p.unit.2.1 p.unit.2.2 p.y p.member_eq o ho hκ hκMax' E

end TiltedIsing.Impl.RG.Packet3

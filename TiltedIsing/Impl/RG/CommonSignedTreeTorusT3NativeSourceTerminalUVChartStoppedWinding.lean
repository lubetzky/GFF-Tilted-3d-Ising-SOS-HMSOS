-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingMember

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51 Filter
open scoped Classical Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The UV winding estimate on the original outer chart of the selected
trajectory, using the equality of the frame and trajectory parameters. -/
theorem physicalT3_uvSmoothAlternatingWindingAt_on_alignedMember_of_caps
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo extBound ρ : ℝ} (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo)
    (hExt : 0 < extBound) (hρ : 0 < ρ) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap → P.C.externalMass ≤ extBound →
      ∃ κMax c C B : ℝ, 0 < κMax ∧ 0 < c ∧ 0 < C ∧ 0 < B ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
          rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) →
        ∀ (G : CoefficientRgSampledPhysicalGrid T) (i : W.weights)
          (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
          (r : ℝ), r ≠ 0 → G.twist 0 = 1 → ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (z : DressedSourceParameter s.val b),
          (show DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar from hS ▸ S.member) = z →
        ∀ (o : X[T] → HexCoord), (∀ q, (o q : X[T]) = q) →
        ∀ {κ : ℝ} (hκ : 0 ≤ κ), κ ≤ κMax →
        ∀ E : Finset CoefficientRgEdge,
          let O := P.O i z
          physicalT3_uvSmoothAlternatingWindingAt D β ξ hT G S O (P.cut i) r o E
            κ ρ O.shell.dStar.val c C B hκ hρ O.shell.dStar.property := by
  obtain ⟨cap, hcap, hMember⟩ :=
    physicalT3_uvSmoothAlternatingChartSeed_sub_bare_of_memberCaps
      F W hexistence hparity hSupport hH hlo hExt hρ
  refine ⟨cap, hcap, ?_⟩
  intro s b P hs hExtP
  obtain ⟨κMax, c, C, B, hκMax, hc, hC, hB, hMember⟩ := hMember P hs hExtP
  refine ⟨κMax, c, C, B, hκMax, hc, hC, hB, ?_⟩
  refine hMember.mono (fun β hβ => ?_)
  intro D hb
  obtain ⟨N, hN⟩ := hβ hb
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hSize hShape hFloor G i S hS r hr h₀ h₁ h₂ z hz o ho κ hκ hκle E
  cases S with
  | mk family member discarded order J q scale hScale =>
    change family = P.fast i at hS
    subst family
    change member = z at hz
    subst member
    let frame : LastModeMovingCoordinates T G.twist :=
      ⟨P.fast i, z, discarded, order, J, q, scale, hScale⟩
    let wind (t : {v : ℝ // 0 < v}) :=
      physicalT3_uvSmoothAlternatingWindingAt D β ξ hT G frame (P.O i z) (P.cut i) r o E
        κ ρ t.val c C B hκ hρ t.property
    have hWind : wind s :=
      hN ξ hξ Q hT hSize hShape hFloor G i frame rfl r hr h₀ h₁ h₂ o ho hκ hκle E
    change wind (P.O i z).shell.dStar
    exact Eq.mpr (congrArg wind (P.chart i z).1) hWind

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAlternatingRestart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingStatement

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Re-encode the two actual signed UV series at the first regular scale. -/
@[expose] noncomputable def physicalT3_uvSmoothAlternatingRestartCharts
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    SourcedJetChart Γ[T] × SourcedJetChart Γ[T] :=
  let A := movingNativeChart O
  let D := physicalNativeShellChart A
  let e := (fun e : E => torusFirstStepModeQuotientEquiv T
    (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
  let s := O.shell.dStar.val
  let row (i : PhysicalT3RootedSourceIndex E (fun _ w => PhysicalT3UVChartFibre T w)) :=
    physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o i.2.1 κ ρ s hρ O.shell.dStar.property i.2.2
  let raw := sourcedJetHalfCarry Γ[T] e 2 κ ρ s hκ hρ O.shell.dStar.property
    (∑' i, physicalT3RootedSourceTerm row X i)
  let seed := sourcedJetChartAlternating Γ[T] e 2 κ ρ (infraredScale D.shell 0) hρ
    (div_pos D.shell.dStar.property (by positivity)) raw
  let J (m : ℕ) (w : Fin (m+1) → E) :=
    Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
      {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
  let plane (i : PhysicalT3RootedSourceIndex E J) :=
    physicalFieldBarePlanarSmoothChart F β ξ cut.cutoff.weights G S O (Subtype.val ∘ i.2.1)
      i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val (Nat.sub_add_cancel i.2.2.2.2.2.property)
      e κ ρ s hρ O.shell.dStar.property
  let planar := sourcedJetChartAlternating Γ[T] e 2 κ ρ (s/2) hρ (half_pos O.shell.dStar.property)
    (sourcedJetHalfCarry Γ[T] e 2 κ ρ s hκ hρ O.shell.dStar.property
      (∑' i, physicalT3RootedSourceTerm plane X i))
  (seed, planar)

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAlternatingWinding

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Absolute convergence and the winding comparison of the two restarted
smooth UV series at one physical member and one support. -/
@[expose] noncomputable def physicalT3_uvSmoothAlternatingWindingAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    (E : Finset CoefficientRgEdge) (κ ρ s c C B : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) : Prop :=
  let Γ := torusFirstStepModePeriodLattice T
  let src := (fun e : E => torusFirstStepModeQuotientEquiv T
    (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
  let I (m : ℕ) (w : Fin (m+1) → E) := PhysicalT3UVChartFibre T w
  let J (m : ℕ) (w : Fin (m+1) → E) :=
    Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
  let torus (i : PhysicalT3RootedSourceIndex E I) :=
    physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o i.2.1 κ ρ s hρ hs i.2.2
  let plane (i : PhysicalT3RootedSourceIndex E J) :=
    physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O (Subtype.val ∘ i.2.1)
      i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val (Nat.sub_add_cancel i.2.2.2.2.2.property)
      src κ ρ s hρ hs
  let lift (e : E) := torusFirstStepModeCoordinates e.val.1
  let price := B * Real.exp (κ * Real.sqrt (s * planarTupleDiameter lift))
  let radius := 1 / (2 * ((E.card : ℝ) + 1) * C)
  let carry := sourcedJetHalfCarry Γ src 2 κ ρ s hκ hρ hs
  let restart := sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs)
  PhysicalT3RootedSourceBudget radius price torus ∧
  PhysicalT3RootedSourceBudget radius price plane ∧
  ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius →
    ‖restart (carry (∑' i, physicalT3RootedSourceTerm torus A i)) -
      restart (carry (∑' j, physicalT3RootedSourceTerm plane A j))‖ ≤
        price * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * (s/2)))

end TiltedIsing.Impl.RG.Packet3

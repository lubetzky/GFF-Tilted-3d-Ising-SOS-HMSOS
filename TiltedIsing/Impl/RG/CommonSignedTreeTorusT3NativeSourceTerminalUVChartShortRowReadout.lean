-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularIndex

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- Read the positive smooth row with the degree proof used by the signed
history comparison. -/
theorem physicalT3_uvSmoothChartRow_eq_allocated_of_degree
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} {m n : ℕ} (w : Fin (m+1) → E)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (i : PhysicalT3UVChartFibre T w) (hn : n+2 = i.2.2.2.degree) :
    let src (e : E) := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1
    physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i =
      physicalT3_uvAllocatedSmoothChart D β ξ hT G S O cut r o w
        (i.2.2.2.assign (n := 1) (fun _ => 0)) i.2.1 hn
        (src ∘ (Fintype.equivFin E).symm) κ ρ s hρ hs := by
  intro src
  have hd : 2 ≤ i.2.2.2.degree := hn ▸ Nat.le_add_left 2 n
  have h : i.2.2.2.degree - 2 = n := by rw [← hn, Nat.add_sub_cancel]
  unfold physicalT3_uvSmoothChartRow
  rw [dite_eq_left hd]
  cases h
  rfl

end TiltedIsing.Impl.RG.Packet3

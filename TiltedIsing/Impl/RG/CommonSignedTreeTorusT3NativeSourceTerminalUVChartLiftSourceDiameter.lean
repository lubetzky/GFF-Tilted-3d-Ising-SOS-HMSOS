-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartLiftDiameter

/-! # Full-support diameter on the signed comparison fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The full-support cost of a lifted word splits into the support-only
diameter and the diameter on the original native word. -/
theorem physicalT3_uvSmoothChart_liftedSourceWeight_le
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m n : ℕ} (word : Fin (m+1) → E)
    (i : PhysicalT3UVChartFibre T word) (hi : VacuumRegularInputs D i.2.2.1.val)
    (hn : n+2 = i.2.2.2.degree) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let a := physicalT3_uvSmoothChartRegularHistory D word i hi
    let L := firstTreeInputSlotLabel (physicalTorusOuterWords a.outer.1)
    let role := firstTreeChoiceRole (fun j => (L j).2 != 0) a.outer.2.1.val
    let es := firstTreeRoleExternalSlot role a.outer.2.1.property
    let src (e : E) := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1
    let all := src ∘ (Fintype.equivFin E).symm
    let emit (j : Fin i.2.2.2.degree) := torusFirstStepModeQuotientEquiv T (i.2.2.2.emitter j).2.1
    ∀ u : a.Lifts hT,
      let z (j : Fin (n+2)) : HexCoord ⧸ Γ[T] :=
        torusFirstStepModeCoordinates (a.liftedSlot hT u (es (Fin.cast hn j)))
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim all z))) ≤
        Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src)) *
          Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim (src ∘ word) emit))) := by
  intro a L role es src all emit u z
  have hz : z = emit ∘ finCongr hn := funext (physicalT3_uvSmoothChart_liftedEmitter_mode_eq hT word i hi hn u)
  have hDiam : quotientTupleDiameter Γ[T] (Sum.elim all z) =
      quotientTupleDiameter Γ[T] (Sum.elim src emit) := by
    letI := finiteVolumeJetPseudoMetric (Γ[T])
    rw [quotientTupleDiameter_eq_diam, quotientTupleDiameter_eq_diam, Set.Sum.elim_range,
      Set.Sum.elim_range, hz, (finCongr hn).surjective.range_comp, (Fintype.equivFin E).symm.surjective.range_comp]
  rw [hDiam]
  exact quotientTupleDiameter_fullSource_exp_le Γ[T] src word emit hκ hs

end TiltedIsing.Impl.RG.Packet3

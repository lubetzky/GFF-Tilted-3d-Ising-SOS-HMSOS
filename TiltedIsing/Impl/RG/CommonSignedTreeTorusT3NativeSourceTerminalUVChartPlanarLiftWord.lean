-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarWordPermutation

/-! # The alternating planar word in lifted slot order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- Read the original planar chart in the common order of the lifted
receivers, including the exterior permutation sign on its BBF factor. -/
theorem physicalFieldBarePlanarSmoothChart_alternating_eq_liftWord_of_slots
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m l n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (src : Fin l → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (π : Equiv.Perm (Fin (n+2))) (x : Fin (n+2) → HexCoord)
    (colour : Fin (n+2) → Fin 2)
    (hSlot : ∀ i, (h.emitter (Fin.cast hn (π i))).2 = (x i, decide (colour i = 0))) :
    let Γ := torusFirstStepModePeriodLattice T
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let b := physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h
    let label i := physicalT3UVSlotLabels (colour i)
    let wave i := physicalFieldBarePlanarSmoothWave G S O (x i, decide (colour i = 0))
    alt (physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs) =
      alt (sourcedJetChartOfDegree Γ src 2 κ ρ s hρ hs n
        (fun a y => ((n+2).factorial : ℂ) *
          Function.extend (fun (τ : Fin (n+2) → Fin 2) i => (label i (τ i), JetMultiIndex.zero))
            (fun τ => ((π.sign : ℂ) * b) *
              ∏ i, physicalT3AssignedSiteReadout G (wave i) (label i (τ i)) (y i))
            (fun _ => 0) a)) := by
  intro Γ alt b label wave
  have hEmitter (i : Fin (n+2)) :
      (h.emitter (Fin.cast hn (π.symm.symm i))).2 = (x i, decide (colour i = 0)) := hSlot i
  have hColour (i : Fin (n+2)) : (if decide (colour i = 0) then 0 else 1) = colour i := by
    refine Fin.cases ?_ (fun j => ?_) (colour i)
    · simp only [decide_true, ite_true]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  have hRead := physicalFieldBarePlanarSmoothChart_alternating_eq_of_emitterPermutation
    D β ξ w G S O e owner u h hn src κ ρ s hρ hs π.symm
  simpa only [hEmitter, hColour, Equiv.Perm.sign_symm, Γ, alt, b, label, wave] using hRead

end TiltedIsing.Impl.RG.Packet3

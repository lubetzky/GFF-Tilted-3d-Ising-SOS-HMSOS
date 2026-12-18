-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarWave
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularReceiving

/-! # Gauge transport of the allocated smooth receiving chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- In the slot order of the allocated torus history, the smooth chart
can receive the lifted planar waves by putting their full product gauge
on the scalar. This is an identity of weighted charts before alternation. -/
theorem physicalT3_uvAllocatedSmoothChart_eq_gaugedLiftWord
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    (ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice T.basis) = q)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    {E : Finset CoefficientRgEdge} {k m n d l : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k d) (u : a.Lifts hT)
    (hn : n+2 = physicalT3OuterEmittedDegree a.outer)
    (e : Fin l → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords a.outer.1)
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) a.outer.2.1.val
    let es := firstTreeRoleExternalSlot role a.outer.2.1.property
    let p i := slots (es (Fin.cast hn i))
    let x i := a.liftedSlot hT u (es i)
    let gauge i := if (slots (es i)).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (x i)
      else torusFirstTreesWhiteSiteGauge G.twist (x i)
    let b := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist
      (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0) word a.outer a.1
    let label i := physicalT3UVSlotLabels (p i).2
    let recv i := physicalFieldBarePlanarSmoothWave G S O
      (x (Fin.cast hn i), decide ((p i).2 = 0))
    physicalT3_uvAllocatedSmoothChart D β ξ hT G S O cut r o word a.outer a.1 hn e κ ρ s hρ hs =
      sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n
        (fun j y => ((n+2).factorial : ℂ) *
          Function.extend (fun (v : Fin (n+2) → Fin 2) i => (label i (v i), JetMultiIndex.zero))
            (fun v => (b * ∏ i, gauge i) *
              ∏ i, physicalT3AssignedSiteReadout G (recv i) (label i (v i)) (y i))
            (fun _ => 0) j) := by
  intro Γ slots role es p x gauge b label recv
  have hWave (i : Fin (n+2)) :
      physicalT3UVSmoothOutgoingVector G S O cut r o (p i) =
        gauge (Fin.cast hn i) • recv i :=
    physicalT3_uvSmoothOutgoingVector_eq_regularLiftWave hT G S O cut r hr o ho hsep hslow
      a u (es (Fin.cast hn i))
  have hReadout (c : ℂ) (v : GeneratorSpace G.modes) (j : Fin 4)
      (y : HexCoord ⧸ Γ) :
      physicalT3AssignedSiteReadout G (c • v) j y = c * physicalT3AssignedSiteReadout G v j y := by
    simpa only [Finset.sum_singleton] using
      physicalT3AssignedSiteReadout_sum_smul G ({()} : Finset Unit) (fun _ => c) (fun _ => v) j y
  have hGauge : (∏ i : Fin (n+2), gauge (Fin.cast hn i)) = ∏ i, gauge i :=
    Equiv.prod_comp (finCongr hn) gauge
  let L (v : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
    fun i => (label i (v i), JetMultiIndex.zero)
  let F (v : Fin (n+2) → Fin 2) (y : Fin (n+2) → HexCoord ⧸ Γ) :=
    b * ∏ i, physicalT3AssignedSiteReadout G
      (physicalT3UVSmoothOutgoingVector G S O cut r o (p i)) (label i (v i)) (y i)
  let P (v : Fin (n+2) → Fin 2) (y : Fin (n+2) → HexCoord ⧸ Γ) :=
    (b * ∏ i, gauge i) * ∏ i, physicalT3AssignedSiteReadout G (recv i) (label i (v i)) (y i)
  have hFP : F = P := by
    funext v y
    simp only [F, P, hWave, hReadout]
    rw [Finset.prod_mul_distrib, hGauge, mul_assoc]
  let pack (R : (Fin (n+2) → Fin 2) → (Fin (n+2) → HexCoord ⧸ Γ) → ℂ) :=
    sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n (fun j y =>
      ((n+2).factorial : ℂ) * Function.extend L (fun v => R v y) (fun _ => 0) j)
  change pack F = pack P
  rw [hFP]

end TiltedIsing.Impl.RG.Packet3

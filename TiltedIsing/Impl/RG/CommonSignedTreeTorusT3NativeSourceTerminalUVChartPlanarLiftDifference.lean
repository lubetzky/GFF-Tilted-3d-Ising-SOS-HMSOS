-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLiftWord
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartGaugeScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftedPlanarRow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartCovarianceSeries

/-! # The signed short difference on the original planar chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- Attach the signed scalar changes to the same lifted receiving word
on both sides, and compare the two original charts after alternation. -/
theorem physicalT3_uvAllocatedAlternating_sub_norm_of_signedLiftScalar
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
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
    (src : Fin l → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (π : Equiv.Perm (Fin (n+2))) :
    let U : VacuumPlanarTuple T (Subtype.val ∘ word) a.1 := (a.planarLiftEquiv hT u).val.val
    let L := firstTreeInputSlotLabel (physicalTorusOuterWords a.outer.1)
    let role := firstTreeChoiceRole (fun j => (L j).2 != 0) a.outer.2.1.val
    let es := firstTreeRoleExternalSlot role a.outer.2.1.property
    let site i := a.liftedSlot hT u (es i)
    let x i := site (Fin.cast hn i)
    let colour i := (L (es (Fin.cast hn i))).2
    let gauge i := if (L (es i)).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (site i)
      else torusFirstTreesWhiteSiteGauge G.twist (site i)
    let b := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist
      (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0) word a.outer a.1
    let Γ := torusFirstStepModePeriodLattice T
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let label i := physicalT3UVSlotLabels (colour i)
    let recv (v : Fin (n+2) → Fin 2) (y : Fin (n+2) → HexCoord ⧸ Γ) :=
      ∏ i, physicalT3AssignedSiteReadout G
        (physicalFieldBarePlanarSmoothWave G S O (x i, decide (colour i = 0))) (label i (v i)) (y i)
    let pack (c : ℂ) : SourcedJetChart Γ := sourcedJetChartOfDegree Γ src 2 κ ρ s hρ hs n (fun j y =>
      ((n+2).factorial : ℂ) * Function.extend
        (fun (v : Fin (n+2) → Fin 2) i => (label i (v i), JetMultiIndex.zero))
        (fun v => c * recv v y) (fun _ => 0) j)
    ∀ (h : UVPlaneFastTupleHistory U.val.1) (hp : n+2 = h.degree),
      (∀ i, (h.emitter (Fin.cast hp (π i))).2 = (x i, decide (colour i = 0))) →
      let c := (π.sign : ℂ) * physicalFieldBarePlanarBBFFactor D β ξ cut.cutoff.weights
        G S O (r := k) (m := m) (Subtype.val ∘ word) a.1 U h
      ∀ {I : Type*} (mark : I → ℂ), Summable (fun i => ‖mark i‖) →
        HasSum mark (b * (∏ i, gauge i) - c) →
        ‖alt (physicalT3_uvAllocatedSmoothChart D β ξ hT G S O cut r o word
          a.outer a.1 hn src κ ρ s hρ hs) -
          alt (physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights
            G S O (r := k) (m := m) (Subtype.val ∘ word) a.1 U h hp src κ ρ s hρ hs)‖ ≤
          (∑' i, ‖mark i‖) * ‖pack 1‖ := by
  intro U L role es site x colour gauge b Γ alt label recv pack h hp hSlot c I mark hAbs hSum
  have hTorus : physicalT3_uvAllocatedSmoothChart D β ξ hT G S O cut r o word
      a.outer a.1 hn src κ ρ s hρ hs = pack (b * ∏ i, gauge i) :=
    physicalT3_uvAllocatedSmoothChart_eq_gaugedLiftWord β ξ hT G S O cut r hr o ho
      hsep hslow a u hn src κ ρ s hρ hs
  have hPlane : alt (physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights
      G S O (r := k) (m := m) (Subtype.val ∘ word) a.1 U h hp src κ ρ s hρ hs) = alt (pack c) :=
    physicalFieldBarePlanarSmoothChart_alternating_eq_liftWord_of_slots D β ξ cut.cutoff.weights
      G S O (r := k) (m := m) (Subtype.val ∘ word) a.1 U h hp src κ ρ s hρ hs π x colour hSlot
  obtain ⟨hSummable, hChart, hNorm⟩ := physicalT3_uvSlottedScalar_hasSum_sub_of_sameReadout
    Γ src κ ρ s hρ hs label recv mark (b * ∏ i, gauge i) c hAbs hSum
  rw [hTorus, hPlane]
  refine (sourcedJetChartAlternating_sub_norm_le Γ src 2 κ ρ s hρ hs _ _).trans ?_
  rw [← hChart.tsum_eq, ← hNorm]
  exact norm_tsum_le_tsum_norm hSummable

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedPlanarHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLiftMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarScalarSum

/-! # Pointwise alternating comparison on the signed history equivalence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- On the signed history equivalence at a fixed regular planar tuple,
the alternating short row is bounded by the original covariance mark
mass with the weighted smooth receiving price. -/
theorem physicalFieldRegularShort_alt_sub_norm_of_signedHistory
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O 0 p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O 0 p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0 i k))
    (hr : r ≠ 0) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (hsep : 6 * cut.cutoff.d.val < ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (hO : S2PhysicalChart S.family S.member O)
    {E : Finset CoefficientRgEdge} {k m l n : ℕ} (w : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1))
    (U : {v : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D v})
    (src : Fin l → Q[T]) {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ[T] (κ * Real.sqrt s)
      (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ R) →
    let p := vacuumRegularPlanarTupleProject D T hT w owner U
    let signed := physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT w owner U
    let H := signed.choose_spec.choose
    ∀ (h : UVNativeTupleHistory p.val) (hn : n+2 = h.degree) (hp : n+2 = (H h).degree),
      let a : PhysicalFieldRegularAllocatedHistory D T w k 1 := ⟨owner,p,(h.assign (n := 1) (fun _ => 0)).2⟩
      let u := (a.planarLiftEquiv hT).symm ⟨U,rfl⟩
      let N := physicalTorusOuterWords a.outer.1
      let L := firstTreeInputSlotLabel N
      let role := firstTreeChoiceRole (fun j => (L j).2 != 0) a.outer.2.1.val
      let es := firstTreeRoleExternalSlot role a.outer.2.1.property
      let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily N)
        (firstTreeBalancedRoleEnum role a.outer.2.1.property)
      let x i := a.liftedSlot hT u (es i)
      let gauge i := if (L (es i)).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (x i)
        else torusFirstTreesWhiteSiteGauge G.twist (x i)
      let sign := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * f.wickSign *
        (contractionHistorySign a.outer.2.2.2.1.val : ℂ) * ∏ l, gauge l
      let mark := physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r 0 sign a u
      let alt := sourcedJetChartAlternating Γ[T] src 2 κ ρ s hρ hs
      let t := physicalT3_uvAllocatedSmoothChart D β ξ hT G S O cut r o w a.outer owner hn src κ ρ s hρ hs
      let v := physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O
        (Subtype.val ∘ w) owner U.val (H h) hp src κ ρ s hρ hs
      let center i : Q[T] := torusFirstStepModeCoordinates (x (Fin.cast hn i))
      ‖alt t - alt v‖ ≤ (∑' i, ‖mark i‖) *
        (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src center))) *
          (2 * R * ρ * Real.sqrt s)^(n+2) / s^2) := by
  intro g hg p signed H h hn hp a u N L role es f x gauge sign mark alt t v center
  let F := signed.choose
  have hData := signed.choose_spec.choose_spec
  have hU : U.val = (a.planarLiftEquiv hT u).val.val :=
    (congrArg (fun v => v.val.val) ((a.planarLiftEquiv hT).apply_symm_apply ⟨U,rfl⟩)).symm
  have hF := hData.1 h
  obtain ⟨B,W,A,hB,hW,hA,hTree,hBlack,hWhite⟩ := hData.2.2.1 h
  obtain ⟨hAbs,hSum⟩ := physicalFieldRegularScalar_hasSum_originalPlane_of_slots
    D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r himage a u U.val hU (H h) F B W A hB hW hA
    (fun j => ⟨(hF j).1,congrArg Prod.fst (hF j).2⟩) hData.2.1
    (congrArg Subtype.val hTree) hBlack hWhite
  exact physicalT3_uvAllocatedAlternating_sub_norm_of_signedLiftMass β ξ hT G S O hO cut r hr o ho
    hsep hslow a u U.val hU hn src κ ρ s R hκ hρ hs hg (H h) hp F A hA
    (fun j => (hF j).2) mark hAbs hSum

end TiltedIsing.Impl.RG.Packet3

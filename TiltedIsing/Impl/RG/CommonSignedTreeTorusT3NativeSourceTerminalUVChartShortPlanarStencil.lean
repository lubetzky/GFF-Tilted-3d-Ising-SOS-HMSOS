-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortPlanarPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortStencilReserve
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal InnerProductSpace

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- At the shortest lift attached to the original planar history, the
reserved stencil pays the complete alternating chart difference. -/
theorem physicalT3_uvSmoothChartRow_short_le_of_reservedStencil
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
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (Lpatch : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O 0 (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ a : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ) (ha : 0 < a) (ha₁ : a ≤ 1)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1))
    (U : {v : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D v})
    {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hR : 0 ≤ R)
    (A : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞) :
    let mass (x : HexCoord) := firstIntegrationSpatialWeight μ x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    let price := 4*Real.exp 4
    let scale := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (η⁻¹ + 2*(M*price)/η^2)
    let C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ :=
      fun i j => (vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T i)
        (rgBerezinCoordinateIndex T j) : ℂ)
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ[T] (κ * Real.sqrt s)
      (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ R) →
    let p := vacuumRegularPlanarTupleProject D T hT w owner U
    let ref := vacuumRegularLiftReference D T hT w owner p
    let patch v tag := vacuumPlanarInputPatch Lpatch Pmatch tag (ref.endpoint v)
    let det v tag := ‖(rgTorusPatchMatrix
      (vacuumFirstChange_projectPatch T Lpatch Pmatch tag (ref.endpoint v) (ref.embedded v))
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let coeff v tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag (p.val v)
    let aCharge v := if (p.val v).isRight then a else 1
    (∀ v tag, coeff v tag ≠ 0 → det v tag ≠ 0) →
    (∀ v, (∑ tag, ENNReal.ofReal (aCharge v * coeff v tag / det v tag *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual) *
      Real.exp (5*η*((patch v tag).1 : ℝ)))) ≤ A (p.val v)) →
    let activity v := ENNReal.ofReal (Real.exp (-η *
      ((physicalTorusOuterWords (fun _ : Fin 1 => p.val v) 0).length : ℝ))) * A (p.val v)
    let signed := physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT w owner U
    let H := signed.choose_spec.choose
    ∀ (h : UVNativeTupleHistory p.val) (hn : n+2 = h.degree) (hp : n+2 = (H h).degree),
      let hist : PhysicalFieldRegularAllocatedHistory D T w k 1 := ⟨owner,p,(h.assign (n := 1) (fun _ => 0)).2⟩
      let lift := hist.shortestLift hT
      (hist.planarLiftEquiv hT).symm ⟨U,rfl⟩ = lift →
      hist.treeLength hT lift < vacuumTreeSystole T / 4 →
      let alt := sourcedJetChartAlternating Γ[T] src 2 κ ρ s hρ hs
      let i : PhysicalT3UVChartFibre T w := ⟨k,owner,⟨p.val,p.property.2⟩,h⟩
      let t := physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i
      let v := physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O
        (Subtype.val ∘ w) owner U.val (H h) hp src κ ρ s hρ hs
      let F := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T]
        (fun e : E => torusFirstStepModeQuotientEquiv T
          (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1)))
      let tPrice := 2 * R * ρ * Real.sqrt s
      ENNReal.ofReal ((a^(m+1) / F) * ‖alt t - alt v‖) ≤
        (ENNReal.ofReal (tPrice^h.degree) *
          (h.selectedMass (κ * Real.sqrt s) C * (ENNReal.ofReal (price^(h.degree + k)) *
            ∏ v, ENNReal.ofReal (Real.exp (2 * κ * Real.sqrt s *
              (torusFirstTreesInputSupport (p.val v)).card)) * activity v))) /
          ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) * ENNReal.ofReal (scale / s^2) := by
  intro mass symbol χs hSpec hRest hf hM price scale C src g hg p ref patch det coeff aCharge
    hdet hActivity activity signed H h hn hp hist lift hLift hShort alt i t v F tPrice
  have hMark := physicalT3_uvSmoothChart_shortMark_le_of_reservedStencil D β ξ Q hT G cut S O
    weight d hd hangle hchart hscale hO hinside hcut hsep r hr w i p.property.1 Lpatch Pmatch
    hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ ha ha₁ A hSpec hRest hf hM
    (fun i k x y hx hy => (himage x y i k hx hy).2) hdet hShort hActivity
  refine physicalT3_uvSmoothChartRow_short_le_of_signedMarkCap D β hβ ξ hξ hT G cut
    hy₀ hy₁ hy₂ S O r himage hr o ho ?_ hslow hO w owner U hκ hρ hs
    hR (show 0 ≤ price by dsimp only [price]; positivity) (pow_nonneg ha.le _) C activity
    hg h hn hp ?_
  · rw [hcut]
    exact hsep
  · let P (u : hist.Lifts hT) :=
      let N := physicalTorusOuterWords hist.outer.1
      let L := firstTreeInputSlotLabel N
      let role := firstTreeChoiceRole (fun j => (L j).2 != 0) hist.outer.2.1.val
      let es := firstTreeRoleExternalSlot role hist.outer.2.1.property
      let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily N)
        (firstTreeBalancedRoleEnum role hist.outer.2.1.property)
      let gauge i := if (L (es i)).2 = 0 then
        torusFirstTreesBlackSiteGauge G.twist (hist.liftedSlot hT u (es i))
        else torusFirstTreesWhiteSiteGauge G.twist (hist.liftedSlot hT u (es i))
      let sign := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * f.wickSign *
        (contractionHistorySign h.2.2.val : ℂ) * ∏ l, gauge l
      ENNReal.ofReal (a^(m+1) *
        (∑' j, ‖physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r 0 sign hist u j‖))
    let u := (hist.planarLiftEquiv hT).symm ⟨U,rfl⟩
    have hEq : P u = P lift := congrArg P hLift
    refine (le_of_eq hEq).trans ?_
    exact hMark

end TiltedIsing.Impl.RG.Packet3

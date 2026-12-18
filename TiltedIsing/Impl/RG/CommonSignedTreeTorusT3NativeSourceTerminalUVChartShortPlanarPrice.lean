-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortPlanarRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortFullSelected
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The signed mark cap pays for the alternating short difference at the
full source support, with the scalar scale outside the selected-line sum. -/
theorem physicalT3_uvSmoothChartRow_short_le_of_signedMarkCap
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
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1))
    (U : {v : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D v})
    {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {scale price charge : ℝ} (hR : 0 ≤ R) (hprice : 0 ≤ price) (hcharge : 0 ≤ charge)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ)
    (activity : Fin (k+1) → ℝ≥0∞) :
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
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
      let i : PhysicalT3UVChartFibre T w := ⟨k,owner,⟨p.val,p.property.2⟩,h⟩
      let t := physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i
      let v := physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O
        (Subtype.val ∘ w) owner U.val (H h) hp src κ ρ s hρ hs
      let b := Prod.fst ∘ L ∘ firstTreeRoleBlackSlot role h.1.property
      let q := Prod.fst ∘ L ∘ firstTreeRoleWhiteSlot role h.1.property
      let F := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T]
        (fun e : E => torusFirstStepModeQuotientEquiv T
          (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1)))
      let tPrice := 2 * R * ρ * Real.sqrt s
      ENNReal.ofReal (charge * (∑' i, ‖mark i‖)) ≤ (∏ v, activity v) *
        ENNReal.ofReal (scale * ‖contractionCovarianceProduct (C.submatrix b q) h.2.2.val‖ *
          price^(h.degree + k)) / ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) →
      ENNReal.ofReal ((charge / F) * ‖alt t - alt v‖) ≤
        (ENNReal.ofReal (tPrice^h.degree) *
          (h.selectedMass (κ * Real.sqrt s) C * (ENNReal.ofReal (price^(h.degree + k)) *
            ∏ v, ENNReal.ofReal (Real.exp (2 * κ * Real.sqrt s *
              (torusFirstTreesInputSupport (p.val v)).card)) * activity v))) /
          ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) * ENNReal.ofReal (scale / s^2) := by
  intro src g hg p signed H h hn hp a u N L role es f x gauge sign mark alt i t v b q F tPrice hMark
  have hErr := physicalT3_uvSmoothChartRow_short_sub_norm_of_signedHistory D β hβ ξ hξ hT
    G cut hy₀ hy₁ hy₂ S O r himage hr o ho hsep hslow hO w owner U hκ hρ hs hg h hn hp
  have hM : 0 ≤ ∑' i, ‖mark i‖ := tsum_nonneg fun _ => norm_nonneg _
  have hPrice : 0 ≤ tPrice := by
    dsimp only [tPrice]
    positivity
  have hBound := physicalT3_uvSmoothChart_shortFullNorm_le_selectedMass hT w i p.property.1 hn
    hκ hs hPrice hM hcharge hprice C activity u hErr hMark
  refine hBound.trans_eq ?_
  let z := ENNReal.ofReal (scale / s^2)
  let mass := ENNReal.ofReal (tPrice^h.degree) *
    (h.selectedMass (κ * Real.sqrt s) C * (ENNReal.ofReal (price^(h.degree+k)) *
      ∏ v, ENNReal.ofReal (Real.exp (2 * κ * Real.sqrt s *
        (torusFirstTreesInputSupport (p.val v)).card)) * activity v))
  let count := ((k+1).factorial : ℝ≥0∞)
  let sources := ((m+1).factorial : ℝ≥0∞)
  change z * mass / count / sources = mass / count / sources * z
  simp only [div_eq_mul_inv]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3

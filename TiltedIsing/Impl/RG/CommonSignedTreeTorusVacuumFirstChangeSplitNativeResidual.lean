-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativePairedSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusPatch
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import Mathlib.Tactic

/-! # Native residual estimate for selected patches on every torus endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Matrix Transfer Weak51
open scoped Classical InnerProductSpace

/-- The native residual estimate also applies to arbitrary cut-open
torus charts, including the charts of the first exceptional endpoint.
The selected patch multiplies the original residual determinant. -/
theorem physicalVacuumNativeTorusTreeResidual_mul_patch_le_of_stencilMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T J)
    (chart : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (i : VacuumTorusTupleHistory p) (j : Fin 2)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM₀ : 0 ≤ M) :
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords p)
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords p))
      (firstTreeBalancedRoleEnum role i.1.property)
    let bs := firstTreeRoleBlackSlot role i.1.property
    let ws := firstTreeRoleWhiteSlot role i.1.property
    let tree := i.2.1.val
    let hist := i.2.2.1.val
    let Kdet := ∏ v, ‖((chart v).patchMatrix weight G.twist).det‖
    let missing := ∑ v, Fintype.card (chart v).selected.Residual
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ * Kdet ≤
      (Real.exp (η*(firstTreeRoleCount role .fastBlack)) *
        (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
        (4*Real.exp 4)^tree.toList.length := by
  intro slots role f bs ws tree hist Kdet missing C symbol χs hSpec hmass
  let Γ := rgPeriodLattice T.basis
  let q := firstTreeRoleCount role .fastBlack
  let siteB := Prod.fst ∘ slots ∘ bs
  let siteW := Prod.fst ∘ slots ∘ ws
  obtain ⟨U,W,hUW,hU,hW⟩ := physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    G S O weight d hd hangle hchart hscale hO hinside cut hcut hsep r hr j M hM₀ hSpec
  obtain ⟨white,black,hwhite,hblack⟩ := vacuumTorus_nativeBBFPairedSlots p chart i
  let patch v := (chart v).selected
  let patchT v := torusEntropyPatches_quotientPatchSupport T (chart v).a (chart v).b
    (torusFirstTreesInputPattern (p v)) (patch v) (chart v).black_range (chart v).white_range
  let xB v l := (patch v).black l
  let xW v l := (patch v).white l
  let zW (a : Fin q) := xB (black a).1 (black a).2
  let bad := Finset.univ.filter (fun l => ¬(patch (white l).1).IsInterior (white l).2)
  have hbad : bad.card = missing := vacuumFirstChange_patchResidual_card patch white
  have hcomplete (l : Fin q) (hl : l ∉ bad) :
      ((patchT (white l).1).patch (white l).2 ≠ none) ∧
        ∀ d, ∃ l', (patchT (white l).1).patch l' = (patchT (white l).1).patch (white l).2 ∧
          xW (white l).1 l' = xB (white l).1 (white l).2 + honeycombOffset d := by
    have hi : (patch (white l).1).IsInterior (white l).2 := by
      by_contra hn
      exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    change ((patch (white l).1).patch (white l).2 ≠ none) ∧
      ∀ d, ∃ l', (patch (white l).1).patch l' = (patch (white l).1).patch (white l).2 ∧
        xW (white l).1 l' = xB (white l).1 (white l).2 + honeycombOffset d
    simpa only [xB, xW, add_zero] using
      vacuumFirstChange_patchInterior_translate (patch (white l).1) 0 (white l).2 hi
  let π := torusFirstStepModeQuotientEquiv T ∘ (QuotientAddGroup.mk' Γ)
  have hFourier (a k : Fin q) : C a k = torusFirstStepModeGauge G.twist *
      torusFirstStepMovingPeriodicRow T G.twist symbol
        (π (xW (white a).1 (white a).2) - π (zW k)) :=
    physicalVacuumFirstChange_effectiveSite_eq_periodicRow_at_lift G S O weight d hd
      hangle hchart hscale hO hinside cut hcut hsep r hr j _ _ _ _ (hwhite a).2 (hblack k).2
  have hdet := physicalVacuumTreeSplit_torusPatchResidual_of_stencilMass S O j weight hy₀ hy₁ hy₂
    patchT white tree f.blackVertex f.whiteVertex (fun a => (hwhite a).1) hist
    xB xW zW (fun _ _ => rfl) (fun _ _ => rfl) bad hcomplete hη (Real.sqrt_nonneg M) hA₀ hA₀η
    C (U ∘ siteB) (W ∘ siteW) (fun i j => hUW (siteB i) (siteW j))
    (fun a => hU (siteB a)) (fun k => hW (siteW k)) hFourier hmass
  rw [hbad] at hdet
  refine hdet.trans_eq ?_
  exact vacuumFirstChange_borderCost _ _

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusStencil
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeResidual
import Mathlib.Tactic

/-! # The actual native torus residual with emitted slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Matrix Transfer
open scoped Classical InnerProductSpace

/-- Keep the complete chart patch for each original endpoint on the
torus, using its native covariance. The additional border counts the
two emitted colours exactly. The result also applies on the exceptional
endpoint branch, where a planar lift is unavailable. -/
theorem physicalFieldNativeTorusTreeResidual_mul_patch_le_of_stencilMass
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
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T J)
    (chart : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (i : TorusFirstStepBBFCoordinateIndex (d := n)
      (firstTreeInputWordFamily (physicalTorusOuterWords p))
      (fun l => (firstTreeInputSlotLabel (physicalTorusOuterWords p) l).2 != 0)) (j : Fin 2)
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
    let pairs := ∑ v, (chart v).n
    let removed := pairs - firstTreeRoleCount role .fastBlack + tree.toList.length
    ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ * Kdet ≤
      (Real.exp (η*pairs) *
        (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
        (4*Real.exp 4)^removed ∧
    2 * (pairs - firstTreeRoleCount role .fastBlack) = firstTreeRoleCount role .external := by
  classical
  intro slots role f bs ws tree hist Kdet missing C symbol χs hSpec hmass pairs removed
  let Γ := rgPeriodLattice T.basis
  let q := firstTreeRoleCount role .fastBlack
  obtain ⟨white,black,hwhite,hblack,hcount⟩ := physicalField_nativeBBFSlots_embed_in_patch p chart i.1
  let patch v := (chart v).selected
  let patchT v := torusEntropyPatches_quotientPatchSupport T (chart v).a (chart v).b
    (torusFirstTreesInputPattern (p v)) (patch v) (chart v).black_range (chart v).white_range
  let xB v l := (patch v).black l
  let xW v l := (patch v).white l
  have hcard : Fintype.card (Σ v, Fin (chart v).n) = pairs := by
    simp [pairs, Fintype.card_sigma]
  let e : Fin pairs ≃ Σ v, Fin (chart v).n := (Fintype.equivFinOfCardEq hcard).symm
  let Wb : Fin q ↪ Fin pairs := white.trans e.symm.toEmbedding
  let Ww : Fin q ↪ Fin pairs := black.trans e.symm.toEmbedding
  let b (a : Fin pairs) := (e a).1
  let zB (a : Fin pairs) := xB (e a).1 (e a).2
  let zW (a : Fin pairs) := xW (e a).1 (e a).2
  let siteB (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm
    (zW a : HexCoord ⧸ Γ)
  let siteW (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm
    (zB a : HexCoord ⧸ Γ)
  have hsiteB (a : Fin pairs) : (zW a : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (siteB a) :=
    ((rgBerezinCoordinateIndex T).apply_symm_apply _).symm
  have hsiteW (a : Fin pairs) : (zB a : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (siteW a) :=
    ((rgBerezinCoordinateIndex T).apply_symm_apply _).symm
  let C₀ := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix siteB siteW
  have hCb : (fun a => siteB (Wb a)) = Prod.fst ∘ slots ∘ bs := by
    funext a
    apply (rgBerezinCoordinateIndex T).injective
    rw [← hsiteB]
    change ((xW (e (e.symm (white a))).1 (e (e.symm (white a))).2 : HexCoord) : HexCoord ⧸ Γ) = _
    rw [e.apply_symm_apply]
    exact (hwhite a).2
  have hCw : (fun a => siteW (Ww a)) = Prod.fst ∘ slots ∘ ws := by
    funext a
    apply (rgBerezinCoordinateIndex T).injective
    rw [← hsiteW]
    change ((xB (e (e.symm (black a))).1 (e (e.symm (black a))).2 : HexCoord) : HexCoord ⧸ Γ) = _
    rw [e.apply_symm_apply]
    exact (hblack a).2
  have hC : C₀.submatrix Wb Ww = C := by
    change (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (fun a => siteB (Wb a)) (fun a => siteW (Ww a)) = _
    rw [hCb,hCw]
  have hb : b ∘ Wb = f.blackVertex := by
    funext a
    change (e (e.symm (white a))).1 = _
    rw [e.apply_symm_apply]
    exact (hwhite a).1
  have hw : b ∘ Ww = f.whiteVertex := by
    funext a
    change (e (e.symm (black a))).1 = _
    rw [e.apply_symm_apply]
    exact (hblack a).1
  obtain ⟨U,W,hUW,hU,hW⟩ := physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    G S O weight d hd hangle hchart hscale hO hinside cut hcut hsep r hr j M hM₀ hSpec
  let bad := Finset.univ.filter (fun a : Fin pairs => ¬(patch (e a).1).IsInterior (e a).2)
  have hbad : bad.card = missing := vacuumFirstChange_patchResidual_card patch e
  have hcomplete (a : Fin pairs) (ha : a ∉ bad) :
      ((patchT (e a).1).patch (e a).2 ≠ none) ∧
        ∀ l, ∃ l', (patchT (e a).1).patch l' = (patchT (e a).1).patch (e a).2 ∧
          xW (e a).1 l' = xB (e a).1 (e a).2 + honeycombOffset l := by
    have hi : (patch (e a).1).IsInterior (e a).2 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    change ((patch (e a).1).patch (e a).2 ≠ none) ∧
      ∀ l, ∃ l', (patch (e a).1).patch l' = (patch (e a).1).patch (e a).2 ∧
        xW (e a).1 l' = xB (e a).1 (e a).2 + honeycombOffset l
    simpa only [xB, xW, add_zero] using
      vacuumFirstChange_patchInterior_translate (patch (e a).1) 0 (e a).2 hi
  let π := torusFirstStepModeQuotientEquiv T ∘ (QuotientAddGroup.mk' Γ)
  have hFourier (a k : Fin pairs) : C₀ a k = torusFirstStepModeGauge G.twist *
      torusFirstStepMovingPeriodicRow T G.twist symbol (π (zW a) - π (zB k)) :=
    physicalVacuumFirstChange_effectiveSite_eq_periodicRow_at_lift G S O weight d hd
      hangle hchart hscale hO hinside cut hcut hsep r hr j _ _ _ _ (hsiteB a) (hsiteW k)
  have hdet := physicalField_torusPatchResidual_of_stencilMass S O j weight hy₀ hy₁ hy₂
    patchT e tree b b Wb Ww (fun _ => rfl) hist
    xB xW zB (fun _ _ => rfl) (fun _ _ => rfl) bad hcomplete
    hη (Real.sqrt_nonneg M) hA₀ hA₀η C₀ (U ∘ siteB) (W ∘ siteW)
    (fun a k => hUW (siteB a) (siteW k)) (fun a => hU (siteB a)) (fun k => hW (siteW k))
    hFourier hmass
  rw [hb,hw,hC,hbad] at hdet
  refine ⟨hdet.trans_eq ?_, ?_⟩
  · exact vacuumFirstChange_borderCost _ _
  · rwa [hcard] at hcount

end TiltedIsing.Impl.RG.Packet3


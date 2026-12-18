-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortPatchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortPhysicalCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusStencil
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryMass
import Mathlib.Tactic

/-! # Native residual and mixed cofactor on the full short field patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Matrix Transfer
open scoped Classical InnerProductSpace

/-- On the full projected entropy patch, the intact residual and the
hard-mixed marked cofactor both keep the two incomplete fast blocks.
Only the selected lines, emitted pairs and one marked pair are
charged by the border. -/
theorem physicalField_regularResidual_patchCaps_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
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
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : PhysicalFieldRegularAllocatedHistory D T e k G.modes)
    (u : a.Lifts hT) (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M : ℝ} (hM₀ : 0 ≤ M) :
    let i := a.outer
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
    let x := a.referenceSlot hT
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (R.endpoint v)
    let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (R.endpoint v) (R.embedded v)
    let Kdet := ∏ v, ‖(rgTorusPatchMatrix (patchT v)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let missing := ∑ v, Fintype.card (patch v).2.2.Residual
    let lifted : Matrix (Fin (firstTreeRoleCount role .fastBlack)) (Fin (firstTreeRoleCount role .fastBlack)) ℂ :=
      fun b d => physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws d))
        (torusFirstStep_periodModeEquiv T (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex d)))
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let mass x := ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    Summable mass → (∑' x, mass x) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    let q := firstTreeRoleCount role .fastBlack
    let pairs := ∑ v, (patch v).1
    let removed := pairs - q + tree.toList.length
    let price := 4 * Real.exp 4
    let cap := (Real.exp (2*η*pairs) * (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
      price^removed
    2 * (pairs - q) = firstTreeRoleCount role .external ∧
    ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ * Kdet ≤ cap ∧
    ∀ b mark : Fin (q-tree.toList.length),
      ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted mark (Pi.single b 1)‖ *
        Kdet ≤ cap * price := by
  classical
  intro i slots role f bs ws tree hist R x patch patchT Kdet missing lifted C mass
    symbol χs hSpec hPlane hPlaneCap hmass q pairs removed price cap
  let Γ := rgPeriodLattice T.basis
  let xPatchB (v : Fin (k+1)) (l : Fin (patch v).1) :=
    (patch v).2.2.black l + (u.val.1 v).val
  let xPatchW (v : Fin (k+1)) (l : Fin (patch v).1) :=
    (patch v).2.2.white l + (u.val.1 v).val
  obtain ⟨white,black,hwhite,hblack,hcount⟩ :=
    physicalField_regularPairedSlots_embed_in_patch hT a L Pmatch fat
  have hcard : Fintype.card (Σ v, Fin (patch v).1) = pairs := by
    simp [pairs, Fintype.card_sigma]
  let E₀ : Fin pairs ≃ Σ v, Fin (patch v).1 := (Fintype.equivFinOfCardEq hcard).symm
  let Wb : Fin q ↪ Fin pairs := white.trans E₀.symm.toEmbedding
  let Ww : Fin q ↪ Fin pairs := black.trans E₀.symm.toEmbedding
  let owner (a : Fin pairs) := (E₀ a).1
  let xB (a : Fin pairs) := xPatchW (E₀ a).1 (E₀ a).2
  let xW (a : Fin pairs) := xPatchB (E₀ a).1 (E₀ a).2
  have hshift (v : Fin (k+1)) (z : HexCoord) :
      ((z + (u.val.1 v).val : HexCoord) : HexCoord ⧸ Γ) = (z : HexCoord ⧸ Γ) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by
      change z + (u.val.1 v).val - z ∈ Γ
      rw [add_sub_cancel_left]
      exact (u.val.1 v).property)
  have hxPatch (v : Fin (k+1)) (l : Fin (patch v).1) :
      (xPatchB v l : HexCoord ⧸ Γ) = ((patchT v).black l).val.1 :=
    hshift v _
  have hzPatch (v : Fin (k+1)) (l : Fin (patch v).1) :
      (xPatchW v l : HexCoord ⧸ Γ) = ((patchT v).white l).val.1 :=
    hshift v _
  have hWB (l : Fin q) : xB (Wb l) = x (bs l) + (u.val.1 (f.blackVertex l)).val := by
    change xPatchW (E₀ (E₀.symm (white l))).1 (E₀ (E₀.symm (white l))).2 = _
    rw [E₀.apply_symm_apply]
    exact congrArg₂ (· + ·) (hwhite l).2
      (congrArg (fun v => (u.val.1 v).val) (hwhite l).1)
  have hBW (l : Fin q) : xW (Ww l) = x (ws l) + (u.val.1 (f.whiteVertex l)).val := by
    change xPatchB (E₀ (E₀.symm (black l))).1 (E₀ (E₀.symm (black l))).2 = _
    rw [E₀.apply_symm_apply]
    exact congrArg₂ (· + ·) (hblack l).2
      (congrArg (fun v => (u.val.1 v).val) (hblack l).1)
  let siteB (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm (xB a : HexCoord ⧸ Γ)
  let siteW (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm (xW a : HexCoord ⧸ Γ)
  have hsiteB (a : Fin pairs) : (xB a : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (siteB a) :=
    ((rgBerezinCoordinateIndex T).apply_symm_apply _).symm
  have hsiteW (a : Fin pairs) : (xW a : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (siteW a) :=
    ((rgBerezinCoordinateIndex T).apply_symm_apply _).symm
  have hCb : (fun l => siteB (Wb l)) = Prod.fst ∘ slots ∘ bs := by
    funext l
    apply (rgBerezinCoordinateIndex T).injective
    rw [← hsiteB,hWB]
    exact (a.liftedSlot_spec hT u (bs l)).1
  have hCw : (fun l => siteW (Ww l)) = Prod.fst ∘ slots ∘ ws := by
    funext l
    apply (rgBerezinCoordinateIndex T).injective
    rw [← hsiteW,hBW]
    exact (a.liftedSlot_spec hT u (ws l)).1
  let C₀ := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix siteB siteW
  let P₀ : Matrix (Fin pairs) (Fin pairs) ℂ := fun a k => physicalVacuumNativeSiteImage S O j (xB a) (xW k) 0
  have hC : C₀.submatrix Wb Ww = C := by
    change (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (fun l => siteB (Wb l)) (fun l => siteW (Ww l)) = _
    rw [hCb,hCw]
  have hP : P₀.submatrix Wb Ww = lifted := by
    funext b k
    change physicalVacuumNativeSiteImage S O j (xB (Wb b)) (xW (Ww k)) 0 = _
    rw [hWB,hBW]
    exact (physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j (x (bs b)) (x (ws k)) _ _).symm
  have hb : owner ∘ Wb = f.blackVertex := by
    funext l
    change (E₀ (E₀.symm (white l))).1 = _
    rw [E₀.apply_symm_apply]
    exact (hwhite l).1
  have hw : owner ∘ Ww = f.whiteVertex := by
    funext l
    change (E₀ (E₀.symm (black l))).1 = _
    rw [E₀.apply_symm_apply]
    exact (hblack l).1
  obtain ⟨U,W,hUW,hU,hW⟩ := physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    G S O weight d hd hangle hchart hscale hO hinside cut hcut hsep r hr j M hM₀ hSpec
  obtain ⟨X,Y,hXY,hX,hY⟩ := physicalVacuumFirstChange_principalGram_of_latticeMass
    S O j xB xW hPlane hPlaneCap
  let bad := Finset.univ.filter (fun a : Fin pairs => ¬(patch (E₀ a).1).2.2.IsInterior (E₀ a).2)
  have hbad : bad.card = missing := vacuumFirstChange_patchResidual_card (fun v => (patch v).2.2) E₀
  have hcomplete (a : Fin pairs) (ha : a ∉ bad) :
      ((patchT (E₀ a).1).patch (E₀ a).2 ≠ none) ∧
        ∀ l, ∃ l', (patchT (E₀ a).1).patch l' = (patchT (E₀ a).1).patch (E₀ a).2 ∧
          xPatchW (E₀ a).1 l' = xPatchB (E₀ a).1 (E₀ a).2 + honeycombOffset l := by
    have hi : (patch (E₀ a).1).2.2.IsInterior (E₀ a).2 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    exact vacuumFirstChange_patchInterior_translate (patch (E₀ a).1).2.2
      (u.val.1 (E₀ a).1).val (E₀ a).2 hi
  let π := torusFirstStepModeQuotientEquiv T ∘ (QuotientAddGroup.mk' Γ)
  have hFourier (a k : Fin pairs) : C₀ a k = torusFirstStepModeGauge G.twist *
      torusFirstStepMovingPeriodicRow T G.twist symbol (π (xB a) - π (xW k)) :=
    physicalVacuumFirstChange_effectiveSite_eq_periodicRow_at_lift G S O weight d hd
      hangle hchart hscale hO hinside cut hcut hsep r hr j _ _ _ _ (hsiteB a) (hsiteW k)
  have hNative := physicalField_torusPatchResidual_of_stencilMass S O j weight hy₀ hy₁ hy₂
    patchT E₀ tree owner owner Wb Ww (fun _ => rfl) hist
    xPatchB xPatchW xW hxPatch hzPatch bad hcomplete
    hη (Real.sqrt_nonneg M) hA₀ hA₀η C₀ (U ∘ siteB) (W ∘ siteW)
    (fun a k => hUW (siteB a) (siteW k)) (fun a => hU (siteB a)) (fun k => hW (siteW k))
    hFourier hmass
  rw [hb,hw,hC,hbad] at hNative
  refine ⟨by rwa [hcard] at hcount,?_,?_⟩
  · have hExp : Real.exp (η*pairs) ≤ Real.exp (2*η*pairs) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hη.le (Nat.cast_nonneg pairs)]
    have hPow : 1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M) ≤
        1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg M]) hη.le) (by positivity)
    refine hNative.trans ?_
    have hp (n : ℕ) : Real.exp (4 * (n : ℝ)) * (4 : ℝ)^n = price^n := by
      simpa only [one_mul,price] using vacuumFirstChange_borderCost 1 n
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul hExp (pow_le_pow_left₀ (by positivity) hPow missing) (by positivity) (Real.exp_nonneg _))
      (show 0 ≤ price^(pairs-q+tree.toList.length) by unfold price; positivity)
    simpa only [mul_assoc, hp, cap] using h
  · intro b mark
    let n := q-tree.toList.length-1
    have hn : n+1 = q-tree.toList.length := by have := b.isLt; dsimp only [n]; omega
    have hq : tree.toList.length ≤ q := vacuumPlanar_history_length_le hist
    have hqp : q ≤ pairs := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Wb Wb.injective
    have hd : pairs-n = removed+1 := by dsimp only [removed]; omega
    have hm := physicalField_patchCofactor_of_stencilMass S O j weight hy₀ hy₁ hy₂
      patchT E₀ tree owner owner Wb Ww (fun _ => rfl) hist hn (b.cast hn.symm) (mark.cast hn.symm)
      xPatchB xPatchW xW hxPatch hzPatch bad hcomplete hη (Real.sqrt_nonneg M) hA₀ hA₀η
      U₀ W₀ hU₀ hW₀ hplane C₀ P₀ (U ∘ siteB) (W ∘ siteW) X Y
      (fun a k => hUW (siteB a) (siteW k)) hXY (fun a => hU (siteB a)) (fun k => hW (siteW k))
      hX hY hFourier (fun _ _ => rfl) hmass
    have hbc : (b.cast hn.symm).cast hn = b := Fin.ext rfl
    have hmc : (mark.cast hn.symm).cast hn = mark := Fin.ext rfl
    rw [hb,hw,hC,hP,hbad,hbc,hmc,hd,vacuumFirstChange_borderCost] at hm
    change _ ≤ _ * price^(removed+1) at hm
    rw [pow_succ] at hm
    simpa only [cap,price,mul_assoc] using hm

end TiltedIsing.Impl.RG.Packet3


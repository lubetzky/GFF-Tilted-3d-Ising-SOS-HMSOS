-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPatchSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusPatch
import Mathlib.Tactic

/-! # Patched determinants of the native zero-source short UV rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Matrix Transfer Weak51
open scoped Classical InnerProductSpace

noncomputable section

/-- Bound the intact torus residual and every mixed torus/principal
marked column on the original unmarked history. The two estimates use
the same projected endpoint patch determinants and the same planar
lifts used in the signed image expansion. -/
theorem physicalT3_nativeUVPatchBounds_of_stencilMass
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
    {k : ℕ}
    (i : PhysicalTorusOuterHistory (∅ : Finset (RGTorusEdgeOrbit T)) (k+1) 0)
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (i.1 v).map id Subtype.val = (P v).project T (hi v))
    (shift : Fin (k+1) → rgPeriodLattice T.basis)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O 0 (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M : ℝ} (hM₀ : 0 ≤ M) :
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (P v)
    let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (P v) (hi v)
    let Kdet := ∏ v, ‖(rgTorusPatchMatrix (patchT v)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let missing := ∑ v, Fintype.card (patch v).2.2.Residual
    let q := firstTreeRoleCount role .fastBlack
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0).submatrix
      (Prod.fst ∘ label ∘ bs) (Prod.fst ∘ label ∘ ws)
    let mass x := ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    Summable mass → (∑' x, mass x) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    ∀ (x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord),
      (∀ l, (x l : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (slots l).1).support : Set HexVertex)) →
    let lifted : Matrix (Fin q) (Fin q) ℂ := fun a b =>
      physicalVacuumNativeSiteImage S O 0 (x (bs a)) (x (ws b))
        (torusFirstStep_periodModeEquiv T (shift (f.blackVertex a) - shift (f.whiteVertex b)))
    let price := 4 * Real.exp 4
    let cap := (Real.exp (2*η*q) * (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
      price^tree.toList.length
    ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ * Kdet ≤ cap ∧
    (∀ b mark : Fin (q-tree.toList.length),
      ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted
        mark (Pi.single b 1)‖ * Kdet ≤ cap * price) := by
  intro word slots label role f bs ws tree hist patch patchT Kdet missing q C mass
    symbol χs hSpec hPlane hPlaneCap hmass x hx lifted price cap
  let Γ := rgPeriodLattice T.basis
  let siteB := Prod.fst ∘ label ∘ bs
  let siteW := Prod.fst ∘ label ∘ ws
  let xB (b : Fin q) := x (bs b) + (shift (f.blackVertex b)).val
  let xW (d : Fin q) := x (ws d) + (shift (f.whiteVertex d)).val
  obtain ⟨U,W,hUW,hU,hW⟩ := physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    G S O weight d hd hangle hchart hscale hO hinside cut hcut hsep r hr 0 M hM₀ hSpec
  obtain ⟨X,Y,hXY,hX,hY⟩ := physicalVacuumFirstChange_principalGram_of_latticeMass
    S O 0 xB xW hPlane hPlaneCap
  have hP (a k : Fin q) : lifted a k = ⟪X a,Y k⟫_ℂ :=
    (physicalVacuumNativeSiteImage_eq_zero_at_lifts S O 0 (x (bs a)) (x (ws k)) _ _).trans
      (hXY a k)
  obtain ⟨white, _, hwhite, _⟩ :=
    physicalT3_nativeUVPairedSlots i P hi hproj L Pmatch fat x hx
  let xPatchB (v : Fin (k+1)) (l : Fin (patch v).1) :=
    (patch v).2.2.black l + (shift v).val
  let xPatchW (v : Fin (k+1)) (l : Fin (patch v).1) :=
    (patch v).2.2.white l + (shift v).val
  have hWB (l : Fin q) : xPatchW (white l).1 (white l).2 = xB l := by
    dsimp only [xPatchW,xB]
    rw [(hwhite l).2,(hwhite l).1]
  have hshift (v : Fin (k+1)) (z : HexCoord) :
      ((z + (shift v).val : HexCoord) : HexCoord ⧸ Γ) = (z : HexCoord ⧸ Γ) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by
      change z + (shift v).val - z ∈ Γ
      rw [add_sub_cancel_left]
      exact (shift v).property)
  have hxPatch (v : Fin (k+1)) (l : Fin (patch v).1) :
      (xPatchB v l : HexCoord ⧸ Γ) = ((patchT v).black l).val.1 :=
    hshift v _
  have hzPatch (v : Fin (k+1)) (l : Fin (patch v).1) :
      (xPatchW v l : HexCoord ⧸ Γ) = ((patchT v).white l).val.1 :=
    hshift v _
  let bad := Finset.univ.filter (fun l => ¬(patch (white l).1).2.2.IsInterior (white l).2)
  have hbad : bad.card = missing := vacuumFirstChange_patchResidual_card
    (fun v => (patch v).2.2) white
  have hcomplete (l : Fin q) (hl : l ∉ bad) :
      ((patchT (white l).1).patch (white l).2 ≠ none) ∧
        ∀ d, ∃ l', (patchT (white l).1).patch l' = (patchT (white l).1).patch (white l).2 ∧
          xPatchW (white l).1 l' = xPatchB (white l).1 (white l).2 + honeycombOffset d := by
    have hi : (patch (white l).1).2.2.IsInterior (white l).2 := by
      by_contra hn
      exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    exact vacuumFirstChange_patchInterior_translate (patch (white l).1).2.2
      (shift (white l).1).val (white l).2 hi
  let π := torusFirstStepModeQuotientEquiv T ∘ (QuotientAddGroup.mk' Γ)
  have hFourier (a k : Fin q) : C a k = torusFirstStepModeGauge G.twist *
      torusFirstStepMovingPeriodicRow T G.twist symbol
        (π (xPatchW (white a).1 (white a).2) - π (xW k)) := by
    have hb : (xPatchW (white a).1 (white a).2 : HexCoord ⧸ Γ) =
        rgBerezinCoordinateIndex T (siteB a) := by
      rw [hWB]
      exact (hshift _ _).trans (hx (bs a)).1
    have hw' : (xW k : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (siteW k) :=
      (hshift _ _).trans (hx (ws k)).1
    exact physicalVacuumFirstChange_effectiveSite_eq_periodicRow_at_lift G S O weight d hd
      hangle hchart hscale hO hinside cut hcut hsep r hr 0 _ _ _ _ hb hw'
  have hImage (a k : Fin q) :
      lifted a k = physicalVacuumNativeSiteImage S O 0 (xPatchW (white a).1 (white a).2) (xW k) 0 := by
    rw [hWB]
    exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O 0 (x (bs a)) (x (ws k)) _ _
  have hprice (n : ℕ) : Real.exp (4 * n) * (4 : ℝ)^n = price^n := by
    simp only [price, mul_pow, ← Real.exp_nat_mul]
    rw [mul_comm (n : ℝ) 4, mul_comm]
  refine ⟨?_, ?_⟩
  · have hdet := physicalVacuumTreeSplit_torusPatchResidual_of_stencilMass S O 0 weight hy₀ hy₁ hy₂
      patchT white tree f.blackVertex f.whiteVertex (fun a => (hwhite a).1) hist
      xPatchB xPatchW xW hxPatch hzPatch bad hcomplete hη (Real.sqrt_nonneg M) hA₀ hA₀η
      C (U ∘ siteB) (W ∘ siteW) (fun i j => hUW (siteB i) (siteW j))
      (fun a => hU (siteB a)) (fun k => hW (siteW k)) hFourier hmass
    change ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ * Kdet ≤ _ at hdet
    rw [hbad, mul_assoc, hprice] at hdet
    refine hdet.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      (by unfold price; positivity))
    · apply Real.exp_le_exp.mpr
      have h : 0 ≤ η * q := mul_nonneg hη.le (Nat.cast_nonneg _)
      linarith
    · apply pow_le_pow_left₀ (by positivity)
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg M]) hη.le) (by positivity)
  · intro b mark
    let p := q-tree.toList.length-1
    have hp : p+1 = q-tree.toList.length := by have := b.isLt; dsimp only [p]; omega
    have hq : q-p = tree.toList.length+1 := by omega
    let b' := b.cast hp.symm
    let mark' := mark.cast hp.symm
    have hb : b'.cast hp = b := Fin.ext rfl
    have hm : mark'.cast hp = mark := Fin.ext rfl
    have hCof := physicalVacuumFirstChange_patchCofactor_of_stencilMass S O 0 weight hy₀ hy₁ hy₂
      patchT white tree f.blackVertex f.whiteVertex (fun a => (hwhite a).1) hist hp b' mark'
      xPatchB xPatchW xW hxPatch hzPatch bad hcomplete hη (Real.sqrt_nonneg M) hA₀ hA₀η
      U₀ W₀ hU₀ hW₀ hplane C lifted (U ∘ siteB) (W ∘ siteW) X Y
      (fun a k => hUW (siteB a) (siteW k)) hP (fun a => hU (siteB a)) (fun k => hW (siteW k))
      hX hY hFourier hImage hmass
    change ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted
      (mark'.cast hp) (Pi.single (b'.cast hp) 1)‖ * Kdet ≤ _ at hCof
    rw [hb, hm, hbad, mul_assoc, hprice, hq, pow_succ, ← mul_assoc] at hCof
    exact hCof

end

end TiltedIsing.Impl.RG.Packet3

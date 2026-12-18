-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPatchBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportProducts
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortMarkCount
import Mathlib.Tactic

/-! # Patched determinants of the native zero-source short UV rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Matrix Transfer Weak51
open scoped Classical InnerProductSpace

noncomputable section

private theorem nativeUVShortMark_reserve_rearrange (δ A J B G m t : ℝ) :
    δ * (A * m) * ((J * B) * (G * t)) = δ * (A * J) * (B * G) * t * m := by ring

/-- Apply the physical patch bounds to the short image sum before
converting its selected line factors to quotient support weights. -/
private theorem nativeUVShortLift_mass_le_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d₀ : ℝ) (hd : 0 < d₀)
    (hangle : d₀ ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d₀)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d₀ + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d₀ hd hangle)
    (hsep : 6*d₀ < ‖liquidRootPlus weight - liquidRootMinus weight‖)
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
    {M μ : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 ≤ μ) :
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
    let q := firstTreeRoleCount role .fastBlack
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0).submatrix
      (Prod.fst ∘ label ∘ bs) (Prod.fst ∘ label ∘ ws)
    let mass x := firstIntegrationSpatialWeight μ x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    ∀ (x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord),
      (∀ l, (x l : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (slots l).1).support : Set HexVertex)) →
    let pos l := x l + (shift (slots l).1).val
    let d a b := torusFirstStepModeCoordinates (pos (bs a)) - torusFirstStepModeCoordinates (pos (ws b))
    (∀ a b, momentumNorm (rgIntegerDisplacement (d a b)) ≤ vacuumTreeSystole T / 4) →
    (∀ a b, HasSum (physicalVacuumNativeSiteImage S O 0 (x (bs a)) (x (ws b))) (C a b)) →
    let amp v := physicalTorusOuterAmplitude F β ξ hT cut G.twist 0 (i.1 v)
    let image a b (γ : rgPeriodLattice T.basis) := physicalVacuumNativeSiteImage S O 0
      (x (bs a)) (x (ws b)) (torusFirstStep_periodModeEquiv T γ)
    let row := vacuumShortLiftChanges tree f.blackVertex f.whiteVertex hist
      (physicalVacuumOrderSign 0 i) amp C image shift
    let price := 4 * Real.exp 4
    let G₀ := Real.exp (2*η*q) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(∑ v, Fintype.card (patch v).2.2.Residual)
    let cap := G₀ * price^tree.toList.length
    let δ := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4))
    let Mline l := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (d (jetKernelOneStepHistoryBlackEmbedding hist l) (jetKernelOneStepHistoryWhiteEmbedding hist l))
    Summable (fun u => ‖row u‖) ∧
      (∑' u, ‖row u‖) * Kdet ≤
        δ * (‖physicalVacuumOrderSign 0 i * ∏ v, amp v‖ * ∏ l, Mline l) *
          ((tree.toList.length : ℝ) * cap + ((q-tree.toList.length : ℕ) : ℝ)^2 *
            ((∑' t, mass t) * (cap*price))) := by
  intro word slots label role f bs ws tree hist patch patchT Kdet q C mass symbol χs
    hSpec hRest hMass hMassCap x hx pos d hShort hC amp image row price G₀ cap δ Mline
  let unweighted x := ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
  have hle (x : HexCoord) : unweighted x ≤ mass x :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hμ (Real.sqrt_nonneg _)))
  have hPlane : Summable unweighted := hMass.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hPlaneCap : (∑' x, unweighted x) ≤ M := (hPlane.tsum_le_tsum hle hMass).trans hMassCap
  have hPatch := physicalT3_nativeUVPatchBounds_of_stencilMass G cut S O
    weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr i P hi hproj shift L Pmatch fat
    hy₀ hy₁ hy₂ (η := η) (A₀ := A₀) hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane (M := M) hM₀
  dsimp only at hPatch
  have hPatch := hPatch hSpec hPlane hPlaneCap hRest x hx
  have hKdet : 0 ≤ Kdet := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hShortMass := physicalT3_nativeUVShortHistory_mass_le S O tree
    f.blackVertex f.whiteVertex hist (physicalVacuumOrderSign 0 i) amp C (x ∘ bs) (x ∘ ws) shift
    (a := μ) (P₀ := Kdet) (Gl := cap) (Gr := cap*price) hμ hKdet hC hMass hShort hPatch.1 hPatch.2
  exact hShortMass

private theorem nativeUVShortMass_le_of_markCount
    {q t : ℕ} (htq : t ≤ q) {η M m price δ A L G : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (hm : m ≤ M) (hprice : 0 ≤ price)
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hL : 0 ≤ L) (hG : 0 ≤ G) :
    let cap := G * price^t
    δ * (A * L) * ((t : ℝ) * cap + ((q-t : ℕ) : ℝ)^2 * (m * (cap*price))) ≤
      δ * (A * (η⁻¹ + 2*(M*price)/η^2)) * (Real.exp (η*q) * G) * price^t * L := by
  intro cap
  have hcap : 0 ≤ cap := mul_nonneg hG (pow_nonneg hprice _)
  have hfactor := mul_nonneg hδ (mul_nonneg hA hL)
  have hcount := vacuumShortMarkCount_le_exp q t htq hη (mul_nonneg hM hprice)
  calc
    _ ≤ δ * (A * L) * (((t : ℝ) + ((q-t : ℕ) : ℝ)^2 * (M*price)) * cap) := by
      refine mul_le_mul_of_nonneg_left ?_ hfactor
      rw [add_mul, mul_assoc (((q-t : ℕ) : ℝ)^2) (M*price) cap]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      calc
        _ ≤ M * (cap * price) := mul_le_mul_of_nonneg_right hm (mul_nonneg hcap hprice)
        _ = (M * price) * cap := by ring
    _ ≤ δ * (A * L) * (((η⁻¹ + 2*(M*price)/η^2) * Real.exp (η*q)) * cap) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount hcap) hfactor
    _ = _ := nativeUVShortMark_reserve_rearrange _ _ _ _ _ _ _

private theorem nativeUVShortLineProduct_eq_quotient {T : RGTorusShape} {q t : ℕ}
    (hist : ContractionHistory q t) (mass : HexCoord → ℝ) (hMass : ∀ x, 0 ≤ mass x)
    (x y : Fin q → HexCoord) (a b : Fin q → HexCoord ⧸ rgPeriodLattice T.basis)
    (ha : ∀ j, (x j : HexCoord ⧸ rgPeriodLattice T.basis) = a j)
    (hb : ∀ j, (y j : HexCoord ⧸ rgPeriodLattice T.basis) = b j) :
    let matrix : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      (vacuumShortQuotientLine T mass (a i) (b j) : ℂ)
    let Mline (l : Fin t) := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (torusFirstStepModeCoordinates (x (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        torusFirstStepModeCoordinates (y (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    (∏ l, Mline l) = ‖contractionCovarianceProduct matrix hist‖ := by
  intro matrix Mline
  rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
  apply Finset.prod_congr rfl
  intro l _
  let i := jetKernelOneStepHistoryBlackEmbedding hist l
  let j := jetKernelOneStepHistoryWhiteEmbedding hist l
  change Mline l = ‖(vacuumShortQuotientLine T mass (a i) (b j) : ℂ)‖
  have h₀ : 0 ≤ vacuumShortQuotientLine T mass (a i) (b j) := tsum_nonneg (fun _ => hMass _)
  rw [Complex.norm_real, Real.norm_of_nonneg h₀]
  exact (vacuumShortQuotientLine_eq_of_positions T mass _ _ _ _ (ha i) (hb j)).symm

/-- The full short-image mass for one native unmarked history, with the
endpoint patch determinants retained. The support-line factors use the
original quotient slots, and an endpoint reserve pays for the number of
possible marks. The estimate uses both covariance stencil bounds. -/
theorem physicalT3_nativeUVShortPatchMass_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d₀ : ℝ) (hd : 0 < d₀)
    (hangle : d₀ ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d₀)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d₀ + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d₀ hd hangle)
    (hsep : 6*d₀ < ‖liquidRootPlus weight - liquidRootMinus weight‖)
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
    {M μ : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 ≤ μ) :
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
    let q := firstTreeRoleCount role .fastBlack
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0).submatrix
      (Prod.fst ∘ label ∘ bs) (Prod.fst ∘ label ∘ ws)
    let mass x := firstIntegrationSpatialWeight μ x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    ∀ (x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord),
      (∀ l, (x l : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (slots l).1).support : Set HexVertex)) →
    let pos l := x l + (shift (slots l).1).val
    let d a b := torusFirstStepModeCoordinates (pos (bs a)) - torusFirstStepModeCoordinates (pos (ws b))
    (∀ a b, momentumNorm (rgIntegerDisplacement (d a b)) ≤ vacuumTreeSystole T / 4) →
    (∀ a b, HasSum (physicalVacuumNativeSiteImage S O 0 (x (bs a)) (x (ws b))) (C a b)) →
    let amp v := physicalTorusOuterAmplitude F β ξ hT cut G.twist 0 (i.1 v)
    let image a b (γ : rgPeriodLattice T.basis) := physicalVacuumNativeSiteImage S O 0
      (x (bs a)) (x (ws b)) (torusFirstStep_periodModeEquiv T γ)
    let row := vacuumShortLiftChanges tree f.blackVertex f.whiteVertex hist
      (physicalVacuumOrderSign 0 i) amp C image shift
    let site l := rgBerezinCoordinateIndex T (label l).1
    let lines : Matrix (Fin q) (Fin q) ℂ := fun a b =>
      (vacuumShortQuotientLine T mass (site (bs a)) (site (ws b)) : ℂ)
    let price := 4 * Real.exp 4
    let cost v := Real.exp (3*η*((patch v).1 : ℝ)) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v).2.2.Residual)
    let δ := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4))
    let factor := δ * (‖physicalVacuumOrderSign 0 i * ∏ v, amp v‖ * (η⁻¹ + 2*(M*price)/η^2))
    Summable (fun u => ‖row u‖) ∧
      (∑' u, ‖row u‖) * Kdet ≤ factor * (∏ v, cost v) * price^k *
        ‖contractionCovarianceProduct lines hist‖ := by
  intro word slots label role f bs ws tree hist patch patchT Kdet q C mass symbol χs
    hSpec hRest hMass hMassCap x hx pos d hShort hC amp image row site lines price cost δ factor
  let Mline l := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
    (d (jetKernelOneStepHistoryBlackEmbedding hist l) (jetKernelOneStepHistoryWhiteEmbedding hist l))
  have hmass₀ (x : HexCoord) : 0 ≤ mass x := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let G₀ := Real.exp (2*η*q) *
    (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(∑ v, Fintype.card (patch v).2.2.Residual)
  let cap := G₀ * price^tree.toList.length
  obtain ⟨hSum, hBound⟩ := nativeUVShortLift_mass_le_of_stencilMass F β ξ hT G cut S O
    weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr i P hi hproj shift L Pmatch fat
    hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ
    hSpec hRest hMass hMassCap x hx hShort hC
  refine ⟨hSum, ?_⟩
  have hPos (l : Fin (Fintype.card (FirstTreeInputSlot word))) :
      (pos l : HexCoord ⧸ rgPeriodLattice T.basis) = site l := by
    change QuotientAddGroup.mk' (rgPeriodLattice T.basis) (x l + (shift (slots l).1).val) = _
    have hzero : QuotientAddGroup.mk' (rgPeriodLattice T.basis) (shift (slots l).1).val = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (shift (slots l).1).property
    rw [map_add, hzero, add_zero]
    exact (hx l).1
  have hProd : (∏ l, Mline l) = ‖contractionCovarianceProduct lines hist‖ :=
    nativeUVShortLineProduct_eq_quotient hist mass hmass₀
      (pos ∘ bs) (pos ∘ ws) (site ∘ bs) (site ∘ ws) (fun i => hPos (bs i)) (fun j => hPos (ws j))
  obtain ⟨ew, _, _, _⟩ := physicalT3_nativeUVPairedSlots i P hi hproj L Pmatch fat x hx
  have hq : (q : ℝ) = ∑ v, ((patch v).1 : ℝ) := by
    have he := Fintype.card_congr ew
    simp only [Fintype.card_fin, Fintype.card_sigma] at he
    exact_mod_cast he
  have hCost : Real.exp (η*q) * G₀ = ∏ v, cost v := by
    unfold G₀ cost
    rw [← mul_assoc, ← Real.exp_add, show η*(q : ℝ) + 2*η*q = 3*η*q by ring, hq,
      Finset.mul_sum, Real.exp_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  have hlen : tree.toList.length = k := wickSpanningTrees_toList_length _ i.2.2.1.property
  have htq : tree.toList.length ≤ q := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (jetKernelOneStepHistoryBlackEmbedding hist) (jetKernelOneStepHistoryBlackEmbedding hist).injective
  let normLines := ‖contractionCovarianceProduct lines hist‖
  let A := ‖physicalVacuumOrderSign 0 i * ∏ v, amp v‖
  have hPrice : 0 ≤ price := by unfold price; positivity
  have hG₀ : 0 ≤ G₀ := by unfold G₀; positivity
  have hMark := nativeUVShortMass_le_of_markCount (δ := δ) (A := A) (L := normLines)
    htq hη hM₀ hMassCap hPrice (Real.exp_nonneg _) (norm_nonneg _) (norm_nonneg _) hG₀
  change (∑' u, ‖row u‖) * Kdet ≤
    δ * (A * ∏ l, Mline l) * ((tree.toList.length : ℝ) * cap +
      ((q-tree.toList.length : ℕ) : ℝ)^2 * ((∑' t, mass t) * (cap*price))) at hBound
  rw [hProd] at hBound
  refine hBound.trans (hMark.trans_eq ?_)
  rw [hCost, congrArg (fun n : ℕ => price^n) hlen]

end

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedCovarianceFourier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusStencil
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePhysicalCofactor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeResidual
import TiltedIsing.Impl.RG.InfraredTorusSpectralCounting
import Mathlib.Tactic

/-! # Native patch determinants for the tagged covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Matrix Transfer PhysicalT3Successor
open scoped Classical InnerProductSpace

/-- Apply the complete-stencil patch bound to a multiplier on the original
shifted character grid. -/
private theorem uvPatchResidual_of_symbolStencilMass
    {T : RGTorusShape} {y : Fin 3 → ℂ}
    (m : ℝ × ℝ → ℂ)
    (w : LiquidHoneycombWeights) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {p q : ℕ} {n t : V → ℕ} (P : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin p ≃ Σ v, Fin (n v))
    (tree : Finset (ForestPair V)) (b z : Fin p → V)
    (slotsB slotsW : Fin q ↪ Fin p) (he : ∀ a, (e a).1 = b a)
    (h : ContractionHistory q tree.toList.length)
    (xB xW : ∀ v, Fin (n v) → HexCoord) (zB : Fin p → HexCoord)
    (hx : ∀ v a, (xB v a : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).black a).val.1)
    (hz : ∀ v a, (xW v a : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).white a).val.1)
    (bad : Finset (Fin p))
    (hcomplete : ∀ a ∉ bad, let v := (e a).1; let l := (e a).2
      (P v).patch l ≠ none ∧ ∀ d, ∃ l', (P v).patch l' = (P v).patch l ∧
        xW v l' = xB v l + honeycombOffset d)
    {η M A₀ : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀)
    (hA₀η : Real.sqrt A₀ ≤ η/4)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin p) (Fin p) ℂ) (U W : Fin p → H)
    (hC : ∀ i j, C i j = ⟪U i,W j⟫_ℂ)
    (hU : ∀ i, ‖U i‖ ≤ M) (hW : ∀ j, ‖W j‖ ≤ M) :
    let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
    let π := torusFirstStepModeQuotientEquiv T ∘
      (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
    (∀ a k, C a k = torusFirstStepModeGauge y *
      torusFirstStepMovingPeriodicRow T y m (π (xW (e a).1 (e a).2) - π (zB k))) →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : AddChar Q ℂ, ‖(fun k => kasteleynSymbol w k * m k - 1)
        (torusFirstStepActualModeMomentum y χ)‖) ≤ A₀ →
    ‖outerResidualIntegral tree (b ∘ slotsB) (z ∘ slotsW) h (C.submatrix slotsB slotsW)‖ *
      (∏ v, ‖(rgTorusPatchMatrix (P v)
        (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖) ≤
      (Real.exp (η*p) * (1+(4*(1+M)/η)*(3*M))^bad.card) *
        Real.exp (4 * (p-q+tree.toList.length : ℕ)) * (4 : ℝ)^(p-q+tree.toList.length) := by
  classical
  let patchDecidableEq : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  intro Q π hFourier hmass
  let A := vacuumFirstChangeLeftPatch P e w y
  let x (a : Fin p) := xB (e a).1 (e a).2
  have hy (d : Fin 3) : ‖y d‖ = 1 := by
    fin_cases d
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hA : ∀ a k, A a k ≠ 0 → b a = b k := by
    intro a k hne
    rw [← he a,← he k]
    by_contra hdiff
    apply hne
    cases ha : e a with
    | mk v i =>
      cases hk : e k with
      | mk u l =>
        simp only [ha,hk] at hdiff
        simp only [A,vacuumFirstChangeLeftPatch,Matrix.submatrix_apply,ha,hk]
        let K v := rgTorusPatchMatrix (P v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
        exact Matrix.blockDiagonal'_apply_ne K i l (show v ≠ u from hdiff)
  have hbounds := vacuumFirstChangeLeftPatch_bounds P e w y hy
  obtain ⟨D,F,hDF,hD,hF⟩ := vacuumFirstChange_periodicRow_gram_of_mass T y
    (fun k => kasteleynSymbol w k * m k - 1) hA₀ hmass
  let complete (p : Σ v, Fin (n v)) :=
    (P p.1).patch p.2 ≠ none ∧ ∀ d, ∃ l', (P p.1).patch l' = (P p.1).patch p.2 ∧
      xW p.1 l' = xB p.1 p.2 + honeycombOffset d
  have hAt (v : V) (l : Fin (n v)) (ha : e.symm ⟨v,l⟩ ∉ bad) : complete ⟨v,l⟩ := by
    have h := hcomplete _ ha
    change complete (e (e.symm ⟨v,l⟩)) at h
    rwa [Equiv.apply_symm_apply] at h
  have hX (v : V) (l : Fin (n v)) : x (e.symm ⟨v,l⟩) = xB v l :=
    congrArg (fun p : Σ v, Fin (n v) => xB p.1 p.2) (e.apply_symm_apply ⟨v,l⟩)
  have hY (v : V) (l : Fin (n v)) :
      xW (e (e.symm ⟨v,l⟩)).1 (e (e.symm ⟨v,l⟩)).2 = xW v l :=
    congrArg (fun p : Σ v, Fin (n v) => xW p.1 p.2) (e.apply_symm_apply ⟨v,l⟩)
  have hgoodC : ∀ a ∉ bad, ∀ k, (A*C) a k =
      (if π (x a) = π (zB k) then 1 else 0) + ⟪D (π (x a)),F (π (zB k))⟫_ℂ := by
    intro a ha k
    obtain ⟨v,l,hl⟩ : ∃ v l, a = e.symm ⟨v,l⟩ := by
      cases h : e a with
      | mk v l => exact ⟨v,l,(e.symm_apply_eq.mpr h.symm).symm⟩
    subst a
    have hComplete := hAt v l ha
    have hi : ∀ d, ∃ l', (P v).patch l' = (P v).patch l ∧
        ((P v).white l').val = quotientNeighbor (rgPeriodLattice T.basis) ((P v).black l).val d := by
      intro d
      obtain ⟨l',hl',he'⟩ := hComplete.2 d
      refine ⟨l',hl',Prod.ext ?_ ?_⟩
      · simp only [quotientNeighbor,((P v).black l).property,ite_true]
        rw [← hz,he',← hx]
        rfl
      · simp [quotientNeighbor,((P v).black l).property,((P v).white l').property]
    change (A*C) (e.symm ⟨v,l⟩) k = _
    rw [vacuumFirstChangeLeftPatch_mul_apply P e w y C v l k,hX]
    simp_rw [hFourier,hY]
    have hpc := physicalVacuumFirstChange_quotientLeftStencil_eq (P v) w y hy₀ hy₁ hy₂ l
      hComplete.1 hi m (π (zB k))
    have hbasis : (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
        (torusFirstStepModeCoordinates (honeycombOffset 2)) = 0 := by
      rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) from rfl,map_zero,map_zero]
    simp only [hbasis,add_zero,← hx,← hz] at hpc
    have heq : torusFirstStepMovingPeriodicRow T y (fun k => kasteleynSymbol w k * m k)
        (π (xB v l) - π (zB k)) =
        (if π (xB v l) = π (zB k) then 1 else 0) +
          torusFirstStepMovingPeriodicRow T y (fun k => kasteleynSymbol w k * m k - 1)
            (π (xB v l) - π (zB k)) := by
      rw [← physicalVacuumFirstChange_periodicStencil_sub_delta]
      by_cases hz' : π (xB v l) = π (zB k) <;> simp [hz',sub_eq_zero]
    change _ = (if π (xB v l) = π (zB k) then 1 else 0) +
      ⟪D (π (xB v l)),F (π (zB k))⟫_ℂ
    rw [← hDF]
    exact hpc.trans heq
  have hbound := physicalField_outerResidual_mul_leftPatchDet_le_of_completeStencil
    tree b z slotsB slotsW h C A hA (π ∘ x) (π ∘ zB) bad hη hM (by norm_num : (0 : ℝ) ≤ 3)
    hbounds.1 hbounds.2 (D ∘ π ∘ x) (F ∘ π ∘ zB)
    U W hC hU hW (fun a => (hD _).trans (hA₀η.trans (by linarith)))
    (fun k => (hF _).trans hA₀η) hgoodC
  simpa only [A,vacuumFirstChangeLeftPatch_det,norm_prod,show (3 : ℝ)+1 = 4 by norm_num] using hbound

/-- The tagged residual at a fixed history retains every original torus
endpoint patch. The spectral and stencil bounds are evaluated at the same
compensator value as the residual. The chart may be exceptional and no
planar lift is required. -/
theorem uvTaggedNativeTreeResidual_mul_patch_le_of_spectralMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T J)
    (chart : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (i : TorusFirstStepBBFCoordinateIndex (d := n)
      (firstTreeInputWordFamily (physicalTorusOuterWords p))
      (fun l => (firstTreeInputSlotLabel (physicalTorusOuterWords p) l).2 != 0))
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
    let C := (uvTaggedSiteCovariance G S O cut r G.sites z).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let symbol := uvTaggedNativeFastSample G S O z
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol χ‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖kasteleynSymbol weight (torusFirstStepActualModeMomentum G.twist χ) * symbol χ - 1‖) ≤ A₀ →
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
  let C₀ := (uvTaggedSiteCovariance G S O cut r G.sites z).submatrix siteB siteW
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
    change (uvTaggedSiteCovariance G S O cut r G.sites z).submatrix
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
  obtain ⟨U,W,hUW,hU,hW⟩ := PhysicalT3Successor.uvTaggedSiteCovariance_gram_of_spectralMass
    G S O cut r hr hsep z hslow M hM₀ hSpec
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
  let momentum := torusFirstStepActualModeMomentum (T := T) G.twist
  have hinj : Function.Injective momentum := by
    intro χ ψ h
    apply infraredShiftedCharacter_momentum_injective (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter G.twist) (torusFirstStepOrientationCharacter_norm _)
    exact neg_injective h
  let m := Function.extend momentum symbol (fun _ => 0)
  have hm (χ : χs) : m (momentum χ) = symbol χ :=
    Function.Injective.extend_apply hinj _ _ _
  have hFourier (a k : Fin pairs) : C₀ a k = torusFirstStepModeGauge G.twist *
      torusFirstStepMovingPeriodicRow T G.twist m (π (zW a) - π (zB k)) := by
    have h := PhysicalT3Successor.uvTaggedSiteCovariance_eq_nativeFourier_of_plateau
      G S O cut r hr hsep z hslow (siteB a) (siteW k)
    dsimp only at h
    rw [map_sub, ← hsiteB, ← hsiteW] at h
    change uvTaggedSiteCovariance G S O cut r G.sites z (siteB a) (siteW k) =
      torusFirstStepModeGauge G.twist * ((Fintype.card (HexCoord ⧸ Γ) : ℂ)⁻¹ *
        ∑ χ : χs, m (momentum χ) * χ (-(π (zW a) - π (zB k))))
    simp only [hm, ← mul_assoc]
    exact h
  have hStencil :
      (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
        (∑ χ : χs, ‖kasteleynSymbol weight (momentum χ) * m (momentum χ) - 1‖) ≤ A₀ := by
    simpa only [hm] using hmass
  have hdet := uvPatchResidual_of_symbolStencilMass m weight hy₀ hy₁ hy₂
    patchT e tree b b Wb Ww (fun _ => rfl) hist
    xB xW zB (fun _ _ => rfl) (fun _ _ => rfl) bad hcomplete
    hη (Real.sqrt_nonneg M) hA₀ hA₀η C₀ (U ∘ siteB) (W ∘ siteW)
    (fun a k => hUW (siteB a) (siteW k)) (fun a => hU (siteB a)) (fun k => hW (siteW k))
    hFourier hStencil
  rw [hb,hw,hC,hbad] at hdet
  refine ⟨hdet.trans_eq ?_, ?_⟩
  · exact vacuumFirstChange_borderCost _ _
  · rwa [hcard] at hcount

end TiltedIsing.Impl.RG.Packet3

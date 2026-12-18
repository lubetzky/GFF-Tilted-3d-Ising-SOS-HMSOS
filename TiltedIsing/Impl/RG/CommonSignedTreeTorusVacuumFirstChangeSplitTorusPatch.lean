-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitUnmixedPatch
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeLongRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePhysicalCofactor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import Mathlib.Tactic

/-! # The original torus determinant on the long-tree carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix Lozenge Transfer Weak51
open scoped Classical InnerProductSpace

/-- The torus covariance alone supplies the full patch determinant bound.
Each complete stencil gives its unit delta. Only incomplete stencils and
deleted tree slots incur their respective additional factors. -/
theorem physicalVacuumTreeSplit_torusPatchResidual_of_stencilMass
    {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j₀ : Fin 2)
    (w : LiquidHoneycombWeights) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {q : ℕ} {n t : V → ℕ} (P : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin q ≃ Σ v, Fin (n v))
    (tree : Finset (ForestPair V)) (b z : Fin q → V) (he : ∀ a, (e a).1 = b a)
    (h : ContractionHistory q tree.toList.length)
    (xB xW : ∀ v, Fin (n v) → HexCoord) (zB : Fin q → HexCoord)
    (hx : ∀ v a, (xB v a : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).black a).val.1)
    (hz : ∀ v a, (xW v a : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).white a).val.1)
    (bad : Finset (Fin q))
    (hcomplete : ∀ a ∉ bad, let v := (e a).1; let l := (e a).2
      (P v).patch l ≠ none ∧ ∀ d, ∃ l', (P v).patch l' = (P v).patch l ∧
        xW v l' = xB v l + honeycombOffset d)
    {η M A₀ : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀)
    (hA₀η : Real.sqrt A₀ ≤ η/4)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin q) (Fin q) ℂ) (U W : Fin q → H)
    (hC : ∀ i j, C i j = ⟪U i,W j⟫_ℂ)
    (hU : ∀ i, ‖U i‖ ≤ M) (hW : ∀ j, ‖W j‖ ≤ M) :
    let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
    let π := torusFirstStepModeQuotientEquiv T ∘
      (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
    let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j₀
    (∀ a k, C a k = torusFirstStepModeGauge y *
      torusFirstStepMovingPeriodicRow T y m (π (xW (e a).1 (e a).2) - π (zB k))) →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : AddChar Q ℂ, ‖(fun k => kasteleynSymbol w k * m k - 1)
        (torusFirstStepActualModeMomentum y χ)‖) ≤ A₀ →
    ‖outerResidualIntegral tree b z h C‖ *
      (∏ v, ‖(rgTorusPatchMatrix (P v)
        (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖) ≤
      (Real.exp (η*q) * (1+(4*(1+M)/η)*(3*M))^bad.card) *
        Real.exp (4 * tree.toList.length) * (4 : ℝ)^tree.toList.length := by
  classical
  letI patchDecidableEq : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  intro Q π m hFourier hmass
  let A := vacuumFirstChangeLeftPatch P e w y
  let x (a : Fin q) := xB (e a).1 (e a).2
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
  have hbound := outerResidualIntegral_mul_leftPatchDet_le_of_completeStencil
    tree b z h C A hA (π ∘ x) (π ∘ zB) bad hη hM (by norm_num : (0 : ℝ) ≤ 3)
    hbounds.1 hbounds.2 (D ∘ π ∘ x) (F ∘ π ∘ zB)
    U W hC hU hW (fun a => (hD _).trans (hA₀η.trans (by linarith)))
    (fun k => (hF _).trans hA₀η) hgoodC
  simpa only [A,vacuumFirstChangeLeftPatch_det,norm_prod,show (3 : ℝ)+1 = 4 by norm_num] using hbound

/-- The actual torus residual with the selected patch in fast-slot
order. Its full patch determinant is kept together with the residual. -/
theorem physicalVacuumRegularTorusTreeResidual_mul_patch_le_of_stencilMass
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
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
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
    let x := vacuumRegularReferenceSlot a R
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (R.endpoint v)
    let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (R.endpoint v) (R.embedded v)
    let Kdet := ∏ v, ‖(rgTorusPatchMatrix (patchT v)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let missing := ∑ v, Fintype.card (patch v).2.2.Residual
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
      ((Real.exp (η*(firstTreeRoleCount role .fastBlack)) *
        (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
        (4*Real.exp 4)^tree.toList.length) := by
  intro i slots role f bs ws tree hist R x patch patchT Kdet missing C symbol χs hSpec hmass
  let u := a.shortestLift hT
  let Γ := rgPeriodLattice T.basis
  let q := firstTreeRoleCount role .fastBlack
  let siteB := Prod.fst ∘ slots ∘ bs
  let siteW := Prod.fst ∘ slots ∘ ws
  let xB (b : Fin q) := x (bs b) + (u.val.1 (f.blackVertex b)).val
  let xW (d : Fin q) := x (ws d) + (u.val.1 (f.whiteVertex d)).val
  obtain ⟨U,W,hUW,hU,hW⟩ := physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    G S O weight d hd hangle hchart hscale hO hinside cut hcut hsep r hr j M hM₀ hSpec
  obtain ⟨white,black,hwhite,hblack⟩ :=
    physicalVacuumFirstChange_regularPairedSlots hT a L Pmatch fat
  let xPatchB (v : Fin (k+1)) (l : Fin (patch v).1) :=
    (patch v).2.2.black l + (u.val.1 v).val
  let xPatchW (v : Fin (k+1)) (l : Fin (patch v).1) :=
    (patch v).2.2.white l + (u.val.1 v).val
  have hWB (l : Fin q) : xPatchW (white l).1 (white l).2 = xB l := by
    dsimp only [xPatchW,xB]
    rw [(hwhite l).2,(hwhite l).1]
  have hBW (l : Fin q) : xPatchB (black l).1 (black l).2 = xW l := by
    dsimp only [xPatchB,xW]
    rw [(hblack l).2,(hblack l).1]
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
  have hProj (l : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords i.1)))) :
      (x l : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (slots l).1 := by
    have hv := ((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
      i R.endpoint R.embedded R.projects).choose_spec 0).1 l
    have h := hv.1
    simp only [Pi.zero_apply,AddSubgroup.coe_zero,add_zero] at h
    exact h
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
      (u.val.1 (white l).1).val (white l).2 hi
  let π := torusFirstStepModeQuotientEquiv T ∘ (QuotientAddGroup.mk' Γ)
  have hFourier (a k : Fin q) : C a k = torusFirstStepModeGauge G.twist *
      torusFirstStepMovingPeriodicRow T G.twist symbol
        (π (xPatchW (white a).1 (white a).2) - π (xW k)) := by
    have hb : (xPatchW (white a).1 (white a).2 : HexCoord ⧸ Γ) =
        rgBerezinCoordinateIndex T (siteB a) := by
      rw [hWB]
      exact (hshift _ _).trans (hProj (bs a))
    have hw' : (xW k : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (siteW k) :=
      (hshift _ _).trans (hProj (ws k))
    exact physicalVacuumFirstChange_effectiveSite_eq_periodicRow_at_lift G S O weight d hd
      hangle hchart hscale hO hinside cut hcut hsep r hr j _ _ _ _ hb hw'
  have hdet := physicalVacuumTreeSplit_torusPatchResidual_of_stencilMass S O j weight hy₀ hy₁ hy₂
    patchT white tree f.blackVertex f.whiteVertex (fun a => (hwhite a).1) hist
    xPatchB xPatchW xW hxPatch hzPatch bad hcomplete hη (Real.sqrt_nonneg M) hA₀ hA₀η
    C (U ∘ siteB) (W ∘ siteW) (fun i j => hUW (siteB i) (siteW j))
    (fun a => hU (siteB a)) (fun k => hW (siteW k)) hFourier hmass
  rw [hbad] at hdet
  refine hdet.trans_eq ?_
  exact vacuumFirstChange_borderCost _ _

/-- The actual absorbed torus row uses its own residual determinant and
all selected endpoint patch determinants. This estimate applies to the
long torus sum before extracting its spatial reserve. -/
theorem physicalVacuumRegularTorusTreeRow_mul_patch_le_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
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
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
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
    let x := vacuumRegularReferenceSlot a R
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (R.endpoint v)
    let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (R.endpoint v) (R.embedded v)
    let Kdet := ∏ v, ‖(rgTorusPatchMatrix (patchT v)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let missing := ∑ v, Fintype.card (patch v).2.2.Residual
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    ‖physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j a‖ * Kdet ≤
      ‖physicalVacuumOrderSign (m+1) i * (∏ v, alloc v) * contractionCovarianceProduct C hist‖ *
        ((Real.exp (η*(firstTreeRoleCount role .fastBlack)) *
          (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
          (4*Real.exp 4)^tree.toList.length) := by
  intro i slots role f bs ws tree hist R x patch patchT Kdet missing C symbol χs hSpec hmass alloc
  have hdet := physicalVacuumRegularTorusTreeResidual_mul_patch_le_of_stencilMass D hT G cut S O
    weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j a L Pmatch fat hy₀ hy₁ hy₂
    hη hA₀ hA₀η hM₀ hSpec hmass
  have hrow : physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j a =
      outerBBFProduct tree f.blackVertex f.whiteVertex hist (physicalVacuumOrderSign (m+1) i) alloc C :=
    physicalVacuumAllocatedCutoffRow_eq_outerBBFProduct D β ξ hT cut G.twist
      (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j) e i a.1
  rw [hrow, outerBBFProduct, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hdet (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3


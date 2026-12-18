-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePhysicalCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeLongRows
import Mathlib.Tactic

/-! # Pressure-preserving spatial reserve on the actual regular vacuum rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix Lozenge Transfer Weak51
open scoped Classical InnerProductSpace

private theorem physicalVacuumFirstChange_effectiveSite_eq_periodicRow_at_lift
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    (a b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (x z : HexCoord) (hx : (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T a)
    (hz : (z : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T b) :
    let π := torusFirstStepModeQuotientEquiv T ∘ (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j a b =
      torusFirstStepModeGauge G.twist *
        torusFirstStepMovingPeriodicRow T G.twist symbol (π x - π z) := by
  intro π symbol
  have h := physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier G S O weight d hd hangle
      hchart hscale hO hinside cut hcut hsep r hr j a b
  change (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) x = _ at hx
  change (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) z = _ at hz
  simpa only [π,Function.comp_apply,hx,hz,torusFirstStepMovingPeriodicRow,map_sub,mul_assoc] using h

private theorem vacuumFirstChange_borderCost (a : ℝ) (n : ℕ) :
    a * Real.exp (4*n) * (4 : ℝ)^n = a * (4 * Real.exp 4)^n := by
  rw [mul_pow,← Real.exp_nat_mul,mul_comm (n : ℝ) 4]
  ring

private theorem vacuumFirstChange_mulCofactorBudget
    {mass det decay activity cofactor budget weight M : ℝ}
    (hdet : 0 ≤ det) (hdecay : 0 ≤ decay) (hact : 0 ≤ activity)
    (hw : 0 ≤ weight) (hM : 0 ≤ M)
    (h : mass ≤ decay * ((activity * cofactor) * weight * M))
    (hc : cofactor * det ≤ budget) :
    mass*det ≤ decay * (activity * budget * weight * M) := by
  refine (mul_le_mul_of_nonneg_right h hdet).trans ?_
  calc
    _ = decay * ((activity * (cofactor * det)) * weight * M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc hact) hw) hM) hdecay

/-- The actual quotient/principal cofactor in the named regular
residual row, in its original colour and residual column order.
The projected entropy patch contributes its full determinant
product. Incomplete stencils and the contraction deletions carry
the only losses besides the chosen pressure tolerance per pair.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_regularResidual_patchCofactor_of_stencilMass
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
    let x := vacuumRegularReferenceSlot a R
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
    ∀ {p : ℕ} (hp : p+1 = firstTreeRoleCount role .fastBlack - tree.toList.length)
      (b mark : Fin (p+1)),
      ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted
          (mark.cast hp) (Pi.single (b.cast hp) 1)‖ * Kdet ≤
        (Real.exp (2*η*(firstTreeRoleCount role .fastBlack)) *
          (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
          (4*Real.exp 4)^(tree.toList.length+1) := by
  intro i slots role f bs ws tree hist R x patch patchT Kdet missing lifted C mass
    symbol χs hSpec hPlane hPlaneCap hmass p hp b mark
  let Γ := rgPeriodLattice T.basis
  let q := firstTreeRoleCount role .fastBlack
  let siteB := Prod.fst ∘ slots ∘ bs
  let siteW := Prod.fst ∘ slots ∘ ws
  let xB (b : Fin q) := x (bs b) + (u.val.1 (f.blackVertex b)).val
  let xW (d : Fin q) := x (ws d) + (u.val.1 (f.whiteVertex d)).val
  obtain ⟨U,W,hUW,hU,hW⟩ := physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    G S O weight d hd hangle hchart hscale hO hinside cut hcut hsep r hr j M hM₀ hSpec
  obtain ⟨X,Y,hXY,hX,hY⟩ := physicalVacuumFirstChange_principalGram_of_latticeMass
    S O j xB xW hPlane hPlaneCap
  have hP (a k : Fin q) : lifted a k = ⟪X a,Y k⟫_ℂ :=
    (physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j (x (bs a)) (x (ws k)) _ _).trans
      (hXY a k)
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
  have hImage (a k : Fin q) :
      lifted a k = physicalVacuumNativeSiteImage S O j (xPatchW (white a).1 (white a).2) (xW k) 0 := by
    rw [hWB]
    exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j (x (bs a)) (x (ws k)) _ _
  have hCof := physicalVacuumFirstChange_patchCofactor_of_stencilMass S O j weight hy₀ hy₁ hy₂
    patchT white tree f.blackVertex f.whiteVertex (fun a => (hwhite a).1) hist hp b mark
    xPatchB xPatchW xW hxPatch hzPatch bad hcomplete hη (Real.sqrt_nonneg M) hA₀ hA₀η
    U₀ W₀ hU₀ hW₀ hplane C lifted (U ∘ siteB) (W ∘ siteW) X Y
    (fun a k => hUW (siteB a) (siteW k)) hP (fun a => hU (siteB a)) (fun k => hW (siteW k))
    hX hY hFourier hImage hmass
  have hq : q-p = tree.toList.length+1 := by omega
  have hCof' : ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted
      (mark.cast hp) (Pi.single (b.cast hp) 1)‖ * Kdet ≤
      (Real.exp (2*η*q) * (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
        (4*Real.exp 4)^(tree.toList.length+1) := by
    have h₁ : ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted
        (mark.cast hp) (Pi.single (b.cast hp) 1)‖ * Kdet ≤
        (Real.exp (2*η*q) * (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^bad.card) *
          Real.exp (4 * (q-p : ℕ)) * (4 : ℝ)^(q-p) := hCof
    refine h₁.trans_eq ?_
    rw [hbad,hq]
    exact vacuumFirstChange_borderCost _ _
  exact hCof'

/-- The named regular residual rows, summed only over the changed
image. Both physical covariances use the patch of the complete lifted
endpoint. The cofactor charges the two spectral remainders, incomplete
stencils and the deleted slots. The spatial loss is taken from the
whole lifted path or the marked image. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_regularResidual_pressureWinding_of_stencilMass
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
    (u : a.Lifts hT) (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {w H s M : ℝ} (hw : 0 < w) (hH : 0 < H) (hs : 0 < s)
    (hshape : D.shapeConstant ≤ H) :
    let c := w * Real.sqrt ((48 * H * s)⁻¹)
    let decay := Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s))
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
    let Γ := rgPeriodLattice T.basis
    let lifted : Matrix (Fin (firstTreeRoleCount role .fastBlack)) (Fin (firstTreeRoleCount role .fastBlack)) ℂ :=
      fun b d => physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws d))
        (torusFirstStep_periodModeEquiv T (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex d)))
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (x : HexCoord) := firstIntegrationSpatialWeight w x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    Summable mass → (∑' x, mass x) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    ∀ {p : ℕ} (hp : p+1 = firstTreeRoleCount role .fastBlack - tree.toList.length)
      (b mark : Fin (p+1)),
      let n := firstTreeRoleCount role .external
      let en := firstTreeBalancedRoleEnum role i.2.1.property
      let y (l : Fin ((firstTreeRoleCount role .fastBlack) +
          (firstTreeRoleCount role .fastBlack) + n)) :=
        rgIntegerDisplacement (torusFirstStepModeCoordinates (x (en l) + (u.val.1 (f.owner l)).val))
      let length := (∑ v, Real.sqrt (Metric.diam (Set.range (fun t => y ((f.words v).get t))))) +
        ∑ l : Fin tree.toList.length, Real.sqrt (dist
          (y (Fin.castAdd n (Fin.castAdd _ (jetKernelOneStepHistoryBlackEmbedding hist l))))
          (y (Fin.castAdd n (Fin.natAdd _ (jetKernelOneStepHistoryWhiteEmbedding hist l)))))
      let activity := ‖physicalVacuumOrderSign (m+1) i * (∏ v, alloc v) *
          contractionCovarianceProduct lifted hist‖
      let row (γ : {γ : Γ // γ ≠ 0}) :=
        physicalVacuumFirstChangeRow D β ξ hT G cut S O r e (.regular j a u (.inr (.inr ((b.cast hp,mark.cast hp),γ))))
      Summable (fun γ => ‖row γ‖) ∧
        (∑' γ, ‖row γ‖) * Kdet ≤ decay *
          (activity * ((Real.exp (2*η*(firstTreeRoleCount role .fastBlack)) *
            (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
            (4*Real.exp 4)^(tree.toList.length+1)) *
            Real.exp (w * length) * M) := by
  intro c decay i slots role f bs ws tree hist R x patch patchT Kdet missing Γ lifted alloc mass
    symbol χs hSpec hMass hM hmass
    p hp b mark n en y length activity row
  let q := firstTreeRoleCount role .fastBlack
  let siteB := Prod.fst ∘ slots ∘ bs
  let siteW := Prod.fst ∘ slots ∘ ws
  let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix siteB siteW
  have hM₀ : 0 ≤ M := (tsum_nonneg fun z => by dsimp only [mass, firstIntegrationSpatialWeight]; positivity).trans hM
  have hle (t : HexCoord) : ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖ ≤ mass t := by
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg hw.le (Real.sqrt_nonneg _))
  have hPlane := hMass.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hPlaneCap := (hPlane.tsum_le_tsum hle hMass).trans hM
  have hCof' := physicalVacuumFirstChange_regularResidual_patchCofactor_of_stencilMass D hT G cut S O
    weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j a u L Pmatch fat
    hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀
    hSpec hPlane hPlaneCap hmass hp b mark
  have h := physicalVacuumFirstChange_regularResidual_winding_of_weightedCovariance D β ξ hT G cut
    S O r e j a u hw hH hs hshape hMass hM (b.cast hp) (mark.cast hp)
  change Summable (fun γ => ‖row γ‖) ∧
    (∑' γ, ‖row γ‖) ≤ decay * ((activity * ‖shellResidualMarkedColumn tree f.blackVertex
      f.whiteVertex hist C lifted (mark.cast hp) (Pi.single (b.cast hp) 1)‖) *
        Real.exp (w * length) * M) at h
  have hdet : 0 ≤ Kdet := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  exact ⟨h.1, vacuumFirstChange_mulCofactorBudget hdet (Real.exp_nonneg _)
    (norm_nonneg _) (Real.exp_nonneg _) hM₀ h.2 hCof'⟩

end TiltedIsing.Impl.RG.Packet3


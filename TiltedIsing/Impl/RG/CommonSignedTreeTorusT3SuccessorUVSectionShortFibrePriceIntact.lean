-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceComparison
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePatch
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreeResidual
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBudgetInputs

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 PhysicalT3Successor
open scoped Matrix Topology ENNReal InnerProductSpace

attribute [local instance] Classical.propDecidable

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

variable {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
  {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
  {P : VacuumPacketOneMember W support s b} {β : ℝ}

private theorem uvSectionS8ShortWickSign_norm
    {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ}
    (F : GaussianOccurrenceFamily V (m + m + n)) : ‖F.wickSign‖ = 1 := by
  obtain ⟨sgn, hsgn⟩ := F.wickSign_is_unit_sign
  rw [hsgn]
  exact firstTree_unitSign_norm _

private theorem uvSectionS8ShortIntact_price_of_real
    {k : ℕ} {value selected K : ℝ} {price : Fin (k + 1) → ℝ}
    {activity : Fin (k + 1) → ℝ≥0∞} (hs : 0 ≤ selected) (hK : 0 ≤ K)
    (hp : ∀ i, 0 ≤ price i) (hPrice : ∀ i, ENNReal.ofReal (price i) ≤ activity i)
    (h : value ≤ ((k + 1).factorial : ℝ)⁻¹ * selected * (K * ∏ i, price i)) :
    ENNReal.ofReal value ≤
      ENNReal.ofReal selected * (ENNReal.ofReal K * ∏ i, activity i) /
        ((k + 1).factorial : ℝ≥0∞) := by
  have hf : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hf.le) hs),
    ENNReal.ofReal_mul (inv_nonneg.mpr hf.le), ENNReal.ofReal_mul hK,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hp i), ENNReal.ofReal_inv_of_pos hf,
    ENNReal.ofReal_natCast, div_eq_mul_inv]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => hPrice i))).trans_eq ?_
  ac_rfl

private theorem uvSectionS8ShortNorm_mul_eq
    {k : ℕ} (f t selected residual : ℂ) (amp : Fin (k + 1) → ℂ)
    (hf : ‖f‖ = 1) (ht : ‖t‖ = 1) :
    ‖((((k + 1).factorial : ℂ)⁻¹ * f * t) * (∏ i, amp i) * selected * residual)‖ =
      ((k + 1).factorial : ℝ)⁻¹ * (∏ i, ‖amp i‖) * ‖selected‖ * ‖residual‖ := by
  simp only [norm_mul, norm_prod, norm_inv, Complex.norm_natCast, hf, ht, mul_one]

private theorem uvSectionS8ShortAllocated_norm_eq
    (d : UVSectionS8PhysicalDatum F P β) {k : ℕ} (h : UVNativeFieldHistory d.T k)
    (C : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ) :
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.val.1)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.val.1))
      (firstTreeBalancedRoleEnum role h.val.2.1.property)
    let tree := h.val.2.2.1.val
    let hist := h.val.2.2.2.1.val
    let amp i := physicalTorusOuterAmplitude F β d.ξ d.hT (P.cut d.i) d.G.twist
      (torusFirstStepProjectSources d.T (∅ : Finset CoefficientRgEdge) 0) (h.val.1 i)
    ‖physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖ =
      ((k + 1).factorial : ℝ)⁻¹ * (∏ i, ‖amp i‖) *
        ‖contractionCovarianceProduct (C.submatrix l m) hist‖ *
        ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist (C.submatrix l m)‖ := by
  intro label role l m f tree hist amp
  have hRead : physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0 =
      outerBBFProduct tree f.blackVertex f.whiteVertex hist
        (((k + 1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)) amp
        (C.submatrix l m) := by
    dsimp only [physicalT3OuterAllocatedBBFFactor]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, sourceAllocatedDirections,
      List.ofFn_zero, List.filterMap_nil, sourceDirectionalDerivative]
    rfl
  have hf : ‖f.wickSign‖ = 1 :=
    uvSectionS8ShortWickSign_norm (m := firstTreeRoleCount role .fastBlack)
      (n := firstTreeRoleCount role .external) f
  have hsign : ‖(contractionHistorySign hist : ℂ)‖ = 1 := firstTree_unitSign_norm _
  refine (congrArg (fun y : ℂ => ‖y‖) hRead).trans ?_
  exact uvSectionS8ShortNorm_mul_eq f.wickSign (contractionHistorySign hist : ℂ)
    (contractionCovarianceProduct (C.submatrix l m) hist)
    (outerResidualIntegral tree f.blackVertex f.whiteVertex hist (C.submatrix l m)) amp hf hsign

private theorem uvSectionS8ShortCovariance_norm_le
    (d : UVSectionS8PhysicalDatum F P β)
    (mass : HexCoord → ℝ) (hWeighted : Summable mass)
    (hMass : ∀ v, ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member (P.O d.i d.y) 0 v‖ ≤ mass v)
    (i j : Fin (Fintype.card X[d.T])) (c : ℂ) :
    let x := uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)
    let y := uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T j)
    HasSum (physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0 x y) c →
    ‖c‖ ≤ ‖(vacuumShortQuotientLine d.T mass
      (rgBerezinCoordinateIndex d.T i) (rgBerezinCoordinateIndex d.T j) : ℂ)‖ := by
  intro x y hHas
  let q := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y
  have hp₀ (v : HexCoord) : 0 ≤ mass v := (norm_nonneg _).trans (hMass v)
  have hsum : Summable (fun γ : Γ[d.T] => mass (q + γ.val)) :=
    hWeighted.comp_injective (fun _ _ he => Subtype.ext (add_left_cancel he))
  have hnorm (γ : Γ[d.T]) :
      ‖physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0 x y γ‖ ≤ mass (q + γ.val) := by
    rw [physicalVacuumNativeSiteImage_norm_eq]
    exact hMass _
  have hq := vacuumShortQuotientLine_eq_of_positions d.T mass
    (rgBerezinCoordinateIndex d.T i) (rgBerezinCoordinateIndex d.T j) x y
    (physicalT3_uvMatchedSiteLift_project d.T 0 _) (physicalT3_uvMatchedSiteLift_project d.T 0 _)
  change _ = ∑' γ : Γ[d.T], mass (q + γ.val) at hq
  rw [← hHas.tsum_eq, hq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => hp₀ _)]
  have hn := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hnorm hsum)

private theorem uvSectionS8ShortSelectedProduct_norm_le
    {q r : ℕ} (C D : Matrix (Fin q) (Fin q) ℂ) (hist : ContractionHistory q r)
    (h : ∀ i j, ‖C i j‖ ≤ ‖D i j‖) :
    ‖contractionCovarianceProduct C hist‖ ≤ ‖contractionCovarianceProduct D hist‖ := by
  simp only [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)

private theorem uvSectionS8ShortAllocatedIntact_enorm_le_of_historyProjectedCap
    (d : UVSectionS8PhysicalDatum F P β) (hSupport : 0 < support)
    (floorRate : {x : ℝ // 0 < x})
    {shape : {x : ℝ // 0 < x}} (hShapeCap : F.shapeConstant ≤ shape.val) (hcap : s.val ≤ (uvSectionS8JointMemberShortCap
      ⟨support, hSupport⟩ shape floorRate).val)
    (hr : d.receivingRadius ≠ 0) {k n : ℕ} (h : UVNativeFieldHistory d.T k)
    (σ : Equiv.Perm (Fin (n + 2))) (e : n + 2 = physicalT3OuterEmittedDegree h.val)
    (hOrd : ∀ i, (h.val.1 i).isLeft)
    (hshort : (uvSectionFieldLength F d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true)
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    {η a M A₀ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀)
    (hA₀η : Real.sqrt A₀ ≤ η / 4)
    (lift : Fin (k + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice d.T.basis)) ((lift i).support : Set HexVertex))
    (hp : ∀ i, (h.val.1 i).map id Subtype.val = (lift i).project d.T (hi i))
    (hlift : ∀ i x, x ∈ (lift i).support → uvSectionOwners d.T 0 (x.1 : X[d.T]) = x.1)
    (A : UVNativeFieldEndpoint d.T → ℝ≥0∞) :
    let O := P.O d.i d.y
    let w := d.i.val
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i) d.receivingRadius d.G.sites 0
    let B C' := physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C'
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let row x := ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member O 0 x‖
    let mass x := firstIntegrationSpatialWeight a x * row x
    let line : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ :=
      fun i j => vacuumShortQuotientLine d.T mass
        (rgBerezinCoordinateIndex d.T i) (rgBerezinCoordinateIndex d.T j)
    let cost i t := vacuumPlanarInputPatch P.packingSize (P.packing d.i) t (lift i)
    let det i t := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch d.T P.packingSize
      (P.packing d.i) t (lift i) (hi i)) (torusEntropyPatches_actualBerezinPatchKernel d.T w d.G.twist)).det‖
    let coeff i t := vacuumTorusEndpointSplitMass d.Q d.hT w d.G.twist t (h.val.1 i)
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup d.frame.family d.frame.member) O 0
    let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ M →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun q => kasteleynSymbol w q * symbol q - 1)
      (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ A₀ →
    Summable mass →
    (∀ i, (∀ t, coeff i t ≠ 0 → det i t ≠ 0) ∧
      (∑ t, ENNReal.ofReal (coeff i t / det i t * (Real.exp (5 * η * (cost i t).1) *
        (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)) ^
          Fintype.card (cost i t).2.2.Residual))) ≤ A (h.val.1 i)) →
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.val.1)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let hist := h.val.2.2.2.1.val
    ‖B C‖ₑ ≤ (ENNReal.ofReal ‖contractionCovarianceProduct (line.submatrix l m) hist‖ *
      (ENNReal.ofReal ((4 * Real.exp 4) ^ (k + physicalT3OuterEmittedDegree h.val / 2)) *
        ∏ i, uvShortProjectedActivity η A (h.val.1 i))) / ((k + 1).factorial : ℝ≥0∞) := by
  classical
  intro O w C B row mass line cost det coeff symbol χs hSpec hRest hWeighted hA label role l m hist
  have hChart : d.frame.family.source.chart = kasteleynFamilyChart w := by
    rw [d.hFrameFamily]
    rfl
  have hScale : firstStepFamilyMovingSupportConstant d.frame.family.source * d.frame.family.s₀.val ≤ P.d := by
    rw [d.hFrameFamily]
    change firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w (P.Wt d.i)) *
      s.val ≤ P.d
    rw [P.support_eq, P.d_eq]
  have hO := uvSectionLongNativeFrameChart_of_binding P d.i d.G O d.y d.frame
    d.hFrameFamily d.hScale d.hStar d.hFrameMember
  have hPairs := uvSectionS8ShortRolePair_covariance_hasSum_and_close d hSupport floorRate hShapeCap hcap hr
    h σ e hshort
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.val.1))
    (firstTreeBalancedRoleEnum role h.val.2.1.property)
  let tree := h.val.2.2.1.val
  let amp i := physicalTorusOuterAmplitude F β d.ξ d.hT (P.cut d.i) d.G.twist
    (torusFirstStepProjectSources d.T (∅ : Finset CoefficientRgEdge) 0) (h.val.1 i)
  let R := ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist (C.submatrix l m)‖
  let K := (4 * Real.exp 4) ^ (k + physicalT3OuterEmittedDegree h.val / 2)
  let band := 1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)
  let patchCost i tag := Real.exp (3 * η * (cost i tag).1) * band ^ Fintype.card (cost i tag).2.2.Residual
  let price i := ∑ tag, coeff i tag / det i tag * patchCost i tag
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBand : 1 + (4 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M) ≤ band := by
    dsimp only [band]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg M]) hη.le
  have hPatch (tag : Fin (k+1) → Bool) :
      R * (∏ i, det i (tag i)) ≤ K * ∏ i, patchCost i (tag i) := by
    let pairs := ∑ i, (cost i (tag i)).1
    let missing := ∑ i, Fintype.card (cost i (tag i)).2.2.Residual
    have hres := physicalT3_uvTupleShortResidual_le_of_projectedStencils_allDegrees d.G d.frame O w
      P.d P.d_pos (P.angle d.i) hChart hScale hO (P.inside d.i) (P.cut d.i) (P.cut_eq d.i)
      (P.sep d.i) d.receivingRadius hr h.val (by omega) lift hi hp (uvSectionOwners d.T 0)
      (physicalT3_uvMatchedSiteLift_project d.T 0) hlift P.packingSize (P.packing d.i) tag
      hy₀ hy₁ hy₂ hη hM hA₀ hA₀η hSpec hRest
    change R * (∏ i, det i (tag i)) ≤
      (Real.exp (η * pairs) * (1 + (4 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)) ^ missing) * K at hres
    have hc : (∏ i, patchCost i (tag i)) = Real.exp (3 * η * pairs) * band ^ missing := by
      simp only [patchCost, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum,
        Nat.cast_sum, Finset.mul_sum, pairs, missing]
    refine hres.trans ?_
    rw [hc, mul_comm K]
    apply mul_le_mul_of_nonneg_right _ hK
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hη.le (Nat.cast_nonneg pairs)]))
      (pow_le_pow_left₀ (by positivity) hBand _) (by positivity) (Real.exp_nonneg _)
  have hCoeff (i : Fin (k + 1)) (tag : Bool) : 0 ≤ coeff i tag := by
    unfold coeff
    cases h.val.1 i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
  have hCost (i : Fin (k + 1)) (tag : Bool) : 0 ≤ patchCost i tag := by
    dsimp only [patchCost, band]
    positivity
  have hAmp (i : Fin (k + 1)) : ‖amp i‖ ≤ ∑ tag, coeff i tag := by
    have hw : (P.cut d.i).cutoff.weights = w := by rw [P.cut_eq]; rfl
    simpa only [amp, coeff, hw] using
      physicalT3_uvAmplitude_zero_norm_le_split d.Q d.hT (P.cut d.i) d.G.twist (h.val.1 i)
  have hPrice (i : Fin (k + 1)) :
      ENNReal.ofReal (price i) ≤ uvShortProjectedActivity η A (h.val.1 i) := by
    exact physicalT3_uvShortProjectedPrice_le_of_chartCap d.Q d.hT w d.G.twist (h.val.1 i) (hOrd i)
      (lift i) (hi i) (hp i) P.packingSize (P.packing d.i) hη A (a := 1)
      (by simpa only [ite_self, one_mul] using (hA i).2)
  have hEndpoint : (∏ i, ‖amp i‖) * R ≤ K * ∏ i, price i :=
    (mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hAmp i)) (norm_nonneg _)).trans
      (prod_mul_residual_le_of_patchPrices coeff det patchCost (norm_nonneg _) hK hCoeff
        (fun _ _ => norm_nonneg _) hCost (fun i => (hA i).1) hPatch)
  have hLine (i j : Fin (firstTreeRoleCount role .fastBlack)) : ‖C (l i) (m j)‖ ≤ ‖line (l i) (m j)‖ :=
    uvSectionS8ShortCovariance_norm_le d mass hWeighted
      (fun v => le_mul_of_one_le_left (norm_nonneg _) (one_le_firstIntegrationSpatialWeight ha v))
      (l i) (m j) (C (l i) (m j)) (hPairs i j).1
  have hSelected :
      ‖contractionCovarianceProduct (C.submatrix l m) hist‖ ≤
        ‖contractionCovarianceProduct (line.submatrix l m) hist‖ :=
    uvSectionS8ShortSelectedProduct_norm_le (C.submatrix l m) (line.submatrix l m) hist hLine
  have hReal : ‖B C‖ ≤ ((k + 1).factorial : ℝ)⁻¹ *
      ‖contractionCovarianceProduct (line.submatrix l m) hist‖ * (K * ∏ i, price i) := by
    have he : ‖B C‖ = ((k + 1).factorial : ℝ)⁻¹ * (∏ i, ‖amp i‖) *
        ‖contractionCovarianceProduct (C.submatrix l m) hist‖ * R :=
      uvSectionS8ShortAllocated_norm_eq d h C
    refine he.le.trans ?_
    calc
      _ = (((k + 1).factorial : ℝ)⁻¹ * ‖contractionCovarianceProduct (C.submatrix l m) hist‖) *
          ((∏ i, ‖amp i‖) * R) := by ac_rfl
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hSelected (by positivity)) hEndpoint
        (by positivity) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _))
  have hPrice₀ (i : Fin (k + 1)) : 0 ≤ price i :=
    Finset.sum_nonneg fun tag _ => mul_nonneg (div_nonneg (hCoeff i tag) (norm_nonneg _)) (hCost i tag)
  calc
    ‖B C‖ₑ = ENNReal.ofReal ‖B C‖ := (ofReal_norm _).symm
    _ ≤ _ := uvSectionS8ShortIntact_price_of_real (norm_nonneg _) hK hPrice₀ hPrice hReal

private theorem uvSectionS8ShortSelectedMass_zero_eq
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {P : Fin (k + 1) → TorusFirstTreesInput T J} (h : UVNativeTupleHistory P)
    (line : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ) :
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords P)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.1.property
    ENNReal.ofReal ‖contractionCovarianceProduct (line.submatrix l m) h.2.2.val‖ =
      h.selectedMass 0 line := by
  intro label role l m
  rw [ofReal_norm]
  simp only [UVNativeTupleHistory.selectedMass, firstIntegrationSpatialWeight, zero_mul,
    Real.exp_zero, Complex.ofReal_one, one_mul]
  rfl

/-- The intact native primitive with the same projected activity and
selected-line majorant as the two covariance mark families. -/
theorem uvSectionS8ShortAllocatedIntact_enorm_le_of_projectedCap
    (d : UVSectionS8PhysicalDatum F P β) (hSupport : 0 < support)
    (floorRate : {x : ℝ // 0 < x})
    {shape : {x : ℝ // 0 < x}} (hShapeCap : F.shapeConstant ≤ shape.val) (hcap : s.val ≤ (uvSectionS8JointMemberShortCap
      ⟨support, hSupport⟩ shape floorRate).val)
    (hr : d.receivingRadius ≠ 0) {k n : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (n + 2))) (e : n + 2 = z.2.val.degree)
    (hshort : (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true)
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    {η a M A₀ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀)
    (hA₀η : Real.sqrt A₀ ≤ η / 4)
    (lift : Fin (k + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice d.T.basis)) ((lift i).support : Set HexVertex))
    (hp : ∀ i, ((uvSmallTupleToField z).val.1 i).map id Subtype.val = (lift i).project d.T (hi i))
    (hlift : ∀ i x, x ∈ (lift i).support → uvSectionOwners d.T 0 (x.1 : X[d.T]) = x.1)
    (A : UVNativeFieldEndpoint d.T → ℝ≥0∞) :
    let O := P.O d.i d.y
    let w := d.i.val
    let h := uvSmallTupleToField z
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i) d.receivingRadius d.G.sites 0
    let B C' := physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C'
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let row x := ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member O 0 x‖
    let mass x := firstIntegrationSpatialWeight a x * row x
    let line : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ :=
      fun i j => vacuumShortQuotientLine d.T mass
        (rgBerezinCoordinateIndex d.T i) (rgBerezinCoordinateIndex d.T j)
    let cost i t := vacuumPlanarInputPatch P.packingSize (P.packing d.i) t (lift i)
    let det i t := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch d.T P.packingSize
      (P.packing d.i) t (lift i) (hi i)) (torusEntropyPatches_actualBerezinPatchKernel d.T w d.G.twist)).det‖
    let coeff i t := vacuumTorusEndpointSplitMass d.Q d.hT w d.G.twist t (h.val.1 i)
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup d.frame.family d.frame.member) O 0
    let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ M →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun q => kasteleynSymbol w q * symbol q - 1)
      (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ A₀ →
    Summable mass →
    (∀ i, (∀ t, coeff i t ≠ 0 → det i t ≠ 0) ∧
      (∑ t, ENNReal.ofReal (coeff i t / det i t * (Real.exp (5 * η * (cost i t).1) *
        (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)) ^
          Fintype.card (cost i t).2.2.Residual))) ≤ A (h.val.1 i)) →
    ‖B C‖ₑ ≤ (z.2.val.selectedMass 0 line *
      (ENNReal.ofReal ((4 * Real.exp 4) ^ (k + z.2.val.degree / 2)) *
        ∏ i, uvShortProjectedActivity η A (h.val.1 i))) / ((k + 1).factorial : ℝ≥0∞) := by
  intro O w h C B row mass line cost det coeff symbol χs hSpec hRest hWeighted hA
  have hPrice := uvSectionS8ShortAllocatedIntact_enorm_le_of_historyProjectedCap d hSupport floorRate
    hShapeCap hcap hr h σ (e.trans (uvSmallTupleToField_degree z).symm) (fun _ => rfl)
    hshort hy₀ hy₁ hy₂ hη ha hM hA₀ hA₀η lift hi hp hlift A hSpec hRest hWeighted hA
  refine hPrice.trans_eq ?_
  exact congrArg₂ (fun sel degree => sel *
    (ENNReal.ofReal ((4 * Real.exp 4) ^ (k + degree / 2)) *
      ∏ i, uvShortProjectedActivity η A (h.val.1 i)) / ((k + 1).factorial : ℝ≥0∞))
    (uvSectionS8ShortSelectedMass_zero_eq z.2.val line) (uvSmallTupleToField_degree z)

end TiltedIsing.Impl.RG.Packet3


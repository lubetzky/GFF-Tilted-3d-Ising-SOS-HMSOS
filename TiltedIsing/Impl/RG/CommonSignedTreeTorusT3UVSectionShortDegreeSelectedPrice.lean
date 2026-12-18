-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortProjectedActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreeSelectedPressure
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortPatchActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortResidualColumns
import Mathlib.Tactic

/-! # Projected activity for the short quartet selected marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped InnerProductSpace ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem shortColumnPrice_le_degree
    {ι : Type*} [Fintype ι] {k q : ℕ} {J : Type*} (B : Finset J)
    (row : J → ℂ) (price : ι → ℝ) (activity : ι → ℝ≥0∞)
    (decay moment K principal : ℝ) (selected : ℝ≥0∞)
    (hMoment : 0 ≤ moment) (hK : 0 ≤ K) (hprincipal : 0 ≤ principal)
    (hprice : ∀ i, 0 ≤ price i)
    (hactivity : ∀ i, ENNReal.ofReal (price i) ≤ activity i)
    (hselected : ENNReal.ofReal principal ≤ selected)
    (hrow : ∑ j ∈ B, ‖row j‖ ≤
      Real.exp decay * (((k+1).factorial : ℝ)⁻¹ * principal *
        (moment * K^(k+q+1) * ∏ v, price v))) :
    (∑ j ∈ B, ‖row j‖ₑ) ≤ ENNReal.ofReal (Real.exp decay * (moment*K)) *
      ((selected * (ENNReal.ofReal (K^(k+q)) * ∏ v, activity v)) /
        ((k+1).factorial : ℝ≥0∞)) := by
  have hf : (0 : ℝ) < (k+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hreal := ENNReal.ofReal_le_ofReal hrow
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at hreal
  simp only [ofReal_norm] at hreal
  refine hreal.trans ?_
  have hfactor :
      ENNReal.ofReal (Real.exp decay * (((k+1).factorial : ℝ)⁻¹ * principal *
        (moment * K^(k+q+1) * ∏ v, price v))) =
      ENNReal.ofReal (Real.exp decay * (moment*K)) *
        ((ENNReal.ofReal principal * (ENNReal.ofReal (K^(k+q)) *
          ∏ v, ENNReal.ofReal (price v))) / ((k+1).factorial : ℝ≥0∞)) := by
    rw [show k+q+1 = (k+q)+1 by omega, pow_succ]
    have hscale : 0 ≤ Real.exp decay * (moment*K) :=
      mul_nonneg (Real.exp_nonneg _) (mul_nonneg hMoment hK)
    rw [show Real.exp decay * (((k+1).factorial : ℝ)⁻¹ * principal *
        (moment * (K^(k+q)*K) * ∏ v, price v)) =
          (Real.exp decay * (moment*K)) *
            (((k+1).factorial : ℝ)⁻¹ * (principal * (K^(k+q) * ∏ v, price v))) by ac_rfl]
    rw [ENNReal.ofReal_mul hscale, ENNReal.ofReal_mul (inv_nonneg.mpr hf.le),
      ENNReal.ofReal_mul hprincipal, ENNReal.ofReal_mul (pow_nonneg hK _),
      ENNReal.ofReal_prod_of_nonneg (fun v _ => hprice v), ENNReal.ofReal_inv_of_pos hf,
      ENNReal.ofReal_natCast, div_eq_mul_inv]
    ac_rfl
  rw [hfactor]
  exact mul_le_mul' le_rfl (ENNReal.div_le_div_right
    (mul_le_mul' hselected (mul_le_mul' le_rfl (Finset.prod_le_prod' fun v _ => hactivity v))) _)

/-- The selected-line marks of a positive-degree native history fit the same incident
projected activity as its residual cofactor marks. The complete selected
line mass covers the marked displacement as well as the other lines. -/
theorem physicalT3_uvTuple_shortSelectedPrice_le_of_projectedCap_allDegrees
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {k : ℕ} {P₀ : Fin (k+1) → TorusFirstTreesInput T J[T,E]}
    (h₀ : UVNativeTupleHistory P₀) (hdegree : 0 < h₀.degree)
    (hOrd : ∀ v, (P₀ v).isLeft)
    (P' : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P' v).support : Set HexVertex))
    (hp : ∀ v, (P₀ v).map id Subtype.val = (P' v).project T (hi v))
    (o : X[T] → HexCoord) (ho : ∀ z, (o z : X[T]) = z)
    (hlift : ∀ v x, x ∈ (P' v).support → o (x.1 : X[T]) = x.1)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η a M A₀ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) :
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun k => kasteleynSymbol w k * symbol k - 1)
      (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    let h := h₀.assign (n := 1) (fun _ => 0)
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let tree := h.2.2.1.val
    let hist := h.2.2.2.1.val
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let lift i := o (rgBerezinCoordinateIndex T i)
    let P : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun a k => physicalVacuumNativeSiteImage S O 0 (lift a) (lift k) 0
    let patch v tag := vacuumPlanarInputPatch L Pmatch tag (P' v)
    let det v tag := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch tag (P' v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w G.twist)).det‖
    let coeff v tag := vacuumTorusEndpointSplitMass Q hT w G.twist tag (h.1 v)
    let mass (x : HexCoord) := firstIntegrationSpatialWeight a x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    ∀ (A : TorusFirstTreesInput T J[T,E] → ℝ≥0∞) (charge : ℝ),
    (∀ v, (∀ tag, coeff v tag ≠ 0 → det v tag ≠ 0) ∧
      (∑ tag, ENNReal.ofReal ((if (P₀ v).isRight then charge else 1) * coeff v tag / det v tag *
        (Real.exp (5*η*((patch v tag).1 : ℝ)) *
          (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)))) ≤
        A (P₀ v)) →
    Summable mass →
    (∀ j : Fin tree.toList.length,
      let x := lift (l (jetKernelOneStepHistoryBlackEmbedding hist j))
      let z := lift (m (jetKernelOneStepHistoryWhiteEmbedding hist j))
      HasSum (physicalVacuumNativeSiteImage S O 0 x z)
        (C (l (jetKernelOneStepHistoryBlackEmbedding hist j))
          (m (jetKernelOneStepHistoryWhiteEmbedding hist j)))) →
    (∀ j : Fin tree.toList.length,
      let x := lift (l (jetKernelOneStepHistoryBlackEmbedding hist j))
      let z := lift (m (jetKernelOneStepHistoryWhiteEmbedding hist j))
      let t := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z
      momentumNorm (t.1,t.2) ≤ vacuumTreeSystole T / 4) →
    let amp v := physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E 0) (h.1 v)
    let sign := ((k+1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)
    let row (j : Fin tree.toList.length) := outerBBFFirstChange tree f.blackVertex f.whiteVertex hist sign amp amp
      (C.submatrix l m) (P.submatrix l m) (.inr (.inl j))
    let L₀ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun i j => vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T i) (rgBerezinCoordinateIndex T j)
    let K := 4 * Real.exp 4
    ∀ B : Finset (Fin tree.toList.length),
      (∑ j ∈ B, ‖row j‖ₑ) ≤
        ENNReal.ofReal (Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) * η⁻¹) *
          ((h₀.selectedMass 0 L₀ * (ENNReal.ofReal (K^(k + h₀.degree/2)) *
            ∏ v, uvShortProjectedActivity η A (P₀ v))) / ((k+1).factorial : ℝ≥0∞)) := by
  intro symbol χs hSpec hRest h label role f l m tree hist C lift P patch det coeff mass
    A charge hA hMass hC hClose amp sign row L₀ K B
  let cost v tag := Real.exp (3*η*(patch v tag).1) *
    (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)
  let price (v : Fin (k+1)) := ∑ tag, coeff v tag / det v tag * cost v tag
  let decay := -a * Real.sqrt (3 * vacuumTreeSystole T / 4)
  let selected := ‖contractionCovarianceProduct (L₀.submatrix l m) hist‖
  have hrows : ∑ j ∈ B, ‖row j‖ ≤ Real.exp decay *
      (((k+1).factorial : ℝ)⁻¹ * selected *
        (η⁻¹ * K^(k + h₀.degree/2) * ∏ v, price v)) :=
    physicalT3_uvTuple_shortSelectedChanges_le_of_projectedPressure_allDegrees Q hT G cut S O w d hd
      hangle hchart hscale hO hinside hcut hsep r hr h hdegree P' hi hp L Pmatch hy₀ hy₁ hy₂
      o ho hlift ha hη hA₀ hA₀η hM hSpec hRest (fun v => (hA v).1) hMass hC hClose B
  have hpos (v : Fin (k+1)) : 0 ≤ price v := by
    apply Finset.sum_nonneg
    intro tag _
    have hc : 0 ≤ coeff v tag := by
      unfold coeff
      cases h.1 v <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
    dsimp only [det, cost]
    positivity
  have hprice (v : Fin (k+1)) : ENNReal.ofReal (price v) ≤ uvShortProjectedActivity η A (P₀ v) := by
    exact physicalT3_uvShortProjectedPrice_le_of_chartCap Q hT w G.twist (P₀ v) (hOrd v)
      (P' v) (hi v) (hp v) L Pmatch hη A (a := charge) (hA v).2
  have hselected : ENNReal.ofReal selected = h₀.selectedMass 0 L₀ := by
    rw [ofReal_norm]
    simp only [UVNativeTupleHistory.selectedMass, firstIntegrationSpatialWeight, zero_mul,
      Real.exp_zero, Complex.ofReal_one, one_mul]
    rfl
  have hK : 0 < K := by dsimp only [K]; positivity
  let moment := η⁻¹ / K
  have hmoment : 0 ≤ moment := div_nonneg (inv_nonneg.mpr hη.le) hK.le
  have hmomentK : moment * K = η⁻¹ := div_mul_cancel₀ _ hK.ne'
  have hfactor : moment * K^(k + h₀.degree/2 + 1) = η⁻¹ * K^(k + h₀.degree/2) := by
    rw [show k + h₀.degree/2 + 1 = k + h₀.degree/2 + 1 by rfl, pow_succ, ← hmomentK]
    ac_rfl
  rw [← hfactor] at hrows
  have hbound := shortColumnPrice_le_degree (k := k) (q := h₀.degree/2) B row price
    (uvShortProjectedActivity η A ∘ P₀)
    decay moment K selected (h₀.selectedMass 0 L₀)
    hmoment hK.le (norm_nonneg _) hpos hprice hselected.le hrows
  rwa [hmomentK] at hbound

end TiltedIsing.Impl.RG.Packet3

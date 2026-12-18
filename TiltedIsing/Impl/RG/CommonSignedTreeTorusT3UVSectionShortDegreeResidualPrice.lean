-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortProjectedActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreePressure
import Mathlib.Tactic

/-! # Projected pressure on the original short quartet histories -/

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

/-- The absolute column marks of a positive-degree short mixed history consume the projected
activity on the original native owners. The weighted line price is taken
on the original native history before enlarging any window. -/
theorem physicalT3_uvTuple_shortResidualPrice_le_of_projectedCap_allDegrees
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
    {η a M A₀ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U W : HexCoord → K) (hU : ∀ a, ‖U a‖ ≤ η/4) (hW : ∀ a, ‖W a‖ ≤ η/4)
    (hplane : ∀ x z, (∑ l : Fin 3, rgBerezinLiquidEdgeWeight w l * G.twist l *
        physicalVacuumNativeSiteImage S O 0 (x + honeycombOffset l) z 0) =
        (if x = z then 1 else 0) + ⟪U x,W z⟫_ℂ) :
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun k => kasteleynSymbol w k * symbol k - 1)
      (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable (fun x => ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖) →
    (∑' x, ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖) ≤ M →
    let h := h₀.assign (n := 1) (fun _ => 0)
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let tree := h.2.2.1.val
    let hist := h.2.2.2.1.val
    let n := firstTreeRoleCount role .fastBlack - tree.toList.length
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let lift i := o (rgBerezinCoordinateIndex T i)
    let P : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun a k => physicalVacuumNativeSiteImage S O 0 (lift a) (lift k) 0
    let patch v tag := vacuumPlanarInputPatch L Pmatch tag (P' v)
    let det v tag := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch tag (P' v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w G.twist)).det‖
    let coeff v tag := vacuumTorusEndpointSplitMass Q hT w G.twist tag (h.1 v)
    let cost v tag := Real.exp (3*η*(patch v tag).1) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)
    let mass (x : HexCoord) := firstIntegrationSpatialWeight a x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    ∀ (A : TorusFirstTreesInput T J[T,E] → ℝ≥0∞) (charge : ℝ),
    (∀ v, (∀ tag, coeff v tag ≠ 0 → det v tag ≠ 0) ∧
      (∑ tag, ENNReal.ofReal ((if (P₀ v).isRight then charge else 1) * coeff v tag / det v tag *
        (Real.exp (5*η*((patch v tag).1 : ℝ)) *
          (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)))) ≤
        A (P₀ v)) →
    Summable mass →
    (∀ i j : Fin n, HasSum (physicalVacuumNativeSiteImage S O 0
      (lift (l (contractionResidualBlack hist i))) (lift (m (contractionResidualWhite hist j))))
      (C (l (contractionResidualBlack hist i)) (m (contractionResidualWhite hist j)))) →
    (∀ i j : Fin n,
      let t := torusFirstStepModeCoordinates (lift (l (contractionResidualBlack hist i))) -
        torusFirstStepModeCoordinates (lift (m (contractionResidualWhite hist j)))
      momentumNorm (t.1, t.2) ≤ vacuumTreeSystole T / 4) →
    let amp v := physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E 0) (h.1 v)
    let sign := ((k+1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)
    let row (j : Fin n) := outerBBFFirstChange tree f.blackVertex f.whiteVertex hist sign amp amp
      (C.submatrix l m) (P.submatrix l m) (.inr (.inr j))
    let L₀ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun i j => vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T i) (rgBerezinCoordinateIndex T j)
    let K := 4 * Real.exp 4
    ∀ B : Finset (Fin n),
      (∑ j ∈ B, ‖row j‖ₑ) ≤
        ENNReal.ofReal (Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          ((2 / η^2) * (∑' x, mass x) * K)) *
          ((h₀.selectedMass 0 L₀ * (ENNReal.ofReal (K^(k + h₀.degree/2)) *
            ∏ v, uvShortProjectedActivity η A (P₀ v))) / ((k+1).factorial : ℝ≥0∞)) := by
  intro symbol χs hSpec hRest hsum hmass h label role f l m tree hist n C lift P patch det coeff cost mass
    A charge hA hMass hC hClose amp sign row L₀ K B
  let price (v : Fin (k+1)) := ∑ tag, coeff v tag / det v tag * cost v tag
  let M₁ := ∑' x, mass x
  let decay := -a * Real.sqrt (3 * vacuumTreeSystole T / 4)
  let principal := ‖contractionCovarianceProduct (P.submatrix l m) hist‖
  have hrows : ∑ j ∈ B, ‖row j‖ ≤ Real.exp decay *
      (((k+1).factorial : ℝ)⁻¹ * principal *
        ((2 / η^2) * M₁ * K^(k + h₀.degree/2 + 1) * ∏ v, price v)) := by
    have hdet : ∀ v tag, coeff v tag ≠ 0 → det v tag ≠ 0 := fun v => (hA v).1
    exact physicalT3_uvTuple_shortResidualChanges_le_of_projectedPressure_allDegrees
      Q hT G S O w d hd hangle hchart hscale hO hinside cut hcut hsep r hr h hdegree P' hi hp o ho hlift
      L Pmatch hy₀ hy₁ hy₂ hη ha hM hA₀ hA₀η U W hU hW hplane hSpec hRest hsum hmass hdet hMass hC hClose B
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
  have hprincipal : ENNReal.ofReal principal ≤ h₀.selectedMass 0 L₀ := by
    rw [ofReal_norm]
    exact h₀.principalSelected_enorm_le_of_latticeMass S O 0 o ho mass hMass (fun z =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))))
  have hmass₀ : 0 ≤ M₁ := tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  exact shortColumnPrice_le_degree (k := k) (q := h₀.degree/2) B row price (uvShortProjectedActivity η A ∘ P₀)
    decay ((2 / η^2) * M₁) K principal (h₀.selectedMass 0 L₀)
    (mul_nonneg (by positivity) hmass₀) hK (norm_nonneg _) hpos hprice hprincipal hrows

end TiltedIsing.Impl.RG.Packet3

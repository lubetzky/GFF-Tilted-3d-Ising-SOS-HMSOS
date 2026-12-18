-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreeSelectedPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreeResidualPrice
import Mathlib.Tactic

/-! # The grouped covariance change of a short native history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped InnerProductSpace ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Compare the absorbed native covariance with its principal image
at a fixed positive-degree history, keeping the original primitive amplitudes.
The signed sum uses the original selected lines and residual columns,
and both mark families spend one common projected activity. -/
theorem physicalT3_uvTuple_shortBBFDifference_le_of_projectedCap_allDegrees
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
    let L₀ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun i j => vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T i) (rgBerezinCoordinateIndex T j)
    let K := 4 * Real.exp 4
    let price := ENNReal.ofReal (Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (η⁻¹ + (2 / η^2) * (∑' x, mass x) * K)) *
        ((h₀.selectedMass 0 L₀ * (ENNReal.ofReal (K^(k + h₀.degree/2)) *
          ∏ v, uvShortProjectedActivity η A (P₀ v))) / ((k+1).factorial : ℝ≥0∞))
    let row := outerBBFFirstChange tree f.blackVertex f.whiteVertex hist sign amp amp
      (C.submatrix l m) (P.submatrix l m)
    let B (C' : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ) :=
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C'
        (Fin.elim0 : Fin 0 → E) h Fin.elim0
    B C - B P = ∑ u, row u ∧ (∑ u, ‖row u‖ₑ) ≤ price ∧ ‖B C - B P‖ₑ ≤ price := by
  intro symbol χs hSpec hRest hsum hmass h label role f l m tree hist n C lift P patch det coeff mass
    A charge hA hMass hCsel hCloseSel hCres hCloseRes amp sign L₀ K price row B
  have hread (C' : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ) :
      B C' = outerBBFProduct tree f.blackVertex f.whiteVertex hist sign amp (C'.submatrix l m) := by
    dsimp only [B, physicalT3OuterAllocatedBBFFactor]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, sourceAllocatedDirections,
      List.ofFn_zero, List.filterMap_nil, sourceDirectionalDerivative]
    rfl
  have hsub : B C - B P = ∑ u, row u := by
    rw [hread C, hread P]
    exact outerBBFProduct_sub_eq_sum_firstChanges tree h.2.2.1.property f.blackVertex f.whiteVertex
      hist sign amp amp (C.submatrix l m) (P.submatrix l m)
  have hzero (i : Fin (k+1)) : row (.inl i) = 0 := by
    have he : outerFirstChangedFactor amp amp i = 0 := by
      unfold outerFirstChangedFactor
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    simp only [row, outerBBFFirstChange, he, mul_zero, zero_mul]
  let common := (h₀.selectedMass 0 L₀ *
    (ENNReal.ofReal (K^(k + h₀.degree/2)) * ∏ v, uvShortProjectedActivity η A (P₀ v))) /
      ((k+1).factorial : ℝ≥0∞)
  let decay := Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4))
  let ℓ := (2 / η^2) * (∑' x, mass x) * K
  have hsel : (∑ j : Fin tree.toList.length, ‖row (.inr (.inl j))‖ₑ) ≤
      ENNReal.ofReal (decay * η⁻¹) * common :=
    physicalT3_uvTuple_shortSelectedPrice_le_of_projectedCap_allDegrees Q hT G S O w d hd
      hangle hchart hscale hO hinside cut hcut hsep r hr h₀ hdegree hOrd P' hi hp o ho hlift L Pmatch
      hy₀ hy₁ hy₂ hη ha hM hA₀ hA₀η hSpec hRest A charge hA hMass hCsel hCloseSel Finset.univ
  have hres : (∑ j : Fin n, ‖row (.inr (.inr j))‖ₑ) ≤ ENNReal.ofReal (decay * ℓ) * common :=
    physicalT3_uvTuple_shortResidualPrice_le_of_projectedCap_allDegrees Q hT G S O w d hd
      hangle hchart hscale hO hinside cut hcut hsep r hr h₀ hdegree hOrd P' hi hp o ho hlift L Pmatch
      hy₀ hy₁ hy₂ hη ha hM hA₀ hA₀η U W hU hW hplane hSpec hRest hsum hmass
      A charge hA hMass hCres hCloseRes Finset.univ
  have hdecay : 0 ≤ decay := Real.exp_nonneg _
  have hline : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.le
  have hℓ : 0 ≤ ℓ := by
    have hmass₀ : 0 ≤ ∑' x, mass x :=
      tsum_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    dsimp only [ℓ, K]
    positivity
  have habs : (∑ u, ‖row u‖ₑ) ≤ price := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hzero, enorm_zero, Finset.sum_const_zero, zero_add]
    refine (add_le_add hsel hres).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hdecay hline) (mul_nonneg hdecay hℓ),
      ← mul_add]
  exact ⟨hsub, habs, hsub ▸ (enorm_sum_le Finset.univ row).trans habs⟩

end TiltedIsing.Impl.RG.Packet3

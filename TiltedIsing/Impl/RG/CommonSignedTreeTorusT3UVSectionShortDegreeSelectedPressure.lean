-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortSelectedChanges
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreeResidual
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePatch
import Mathlib.Tactic

/-! # Projected pressure for short selected-line changes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- On a common lift, all selected-line marks of the native quartet use
the same projected thin and fat patches as the residual cofactor
marks. The pressure reserve pays the selected-slot count. Every
finite set of selected marks retains the connected factorial. -/
theorem physicalT3_uvTuple_shortSelectedChanges_le_of_projectedPressure_allDegrees
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J[T,E] (k+1) n)
    (hdegree : 0 < physicalT3OuterEmittedDegree h)
    (P' : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P' v).support : Set HexVertex))
    (hp : ∀ v, (h.1 v).map id Subtype.val = (P' v).project T (hi v))
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (o : X[T] → HexCoord) (ho : ∀ z, (o z : X[T]) = z)
    (hlift : ∀ v x, x ∈ (P' v).support → o (x.1 : X[T]) = x.1)
    {a : ℝ} (ha : 0 ≤ a)
    {η A₀ M : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol (torusFirstStepActualModeMomentum G.twist χ) - 1‖) ≤ A₀ →
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let hist := h.2.2.2.1.val
    let patch v tag := vacuumPlanarInputPatch L Pmatch tag (P' v)
    let det v tag := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch tag (P' v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w G.twist)).det‖
    let coeff v tag := vacuumTorusEndpointSplitMass Q hT w G.twist tag (h.1 v)
    let cost v tag := Real.exp (3*η*(patch v tag).1) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)
    (∀ v tag, coeff v tag ≠ 0 → det v tag ≠ 0) →
    let tree := h.2.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let lift (i : Fin (Fintype.card X[T])) := o (rgBerezinCoordinateIndex T i)
    let P : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun i l => physicalVacuumNativeSiteImage S O 0 (lift i) (lift l) 0
    let mass (x : HexCoord) := firstIntegrationSpatialWeight a x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    let W₀ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun i l => vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T i) (rgBerezinCoordinateIndex T l)
    Summable mass →
    (∀ j : Fin tree.toList.length,
      let x := lift (b (jetKernelOneStepHistoryBlackEmbedding hist j))
      let z := lift (v (jetKernelOneStepHistoryWhiteEmbedding hist j))
      HasSum (physicalVacuumNativeSiteImage S O 0 x z)
        (C (b (jetKernelOneStepHistoryBlackEmbedding hist j))
          (v (jetKernelOneStepHistoryWhiteEmbedding hist j)))) →
    (∀ j : Fin tree.toList.length,
      let x := lift (b (jetKernelOneStepHistoryBlackEmbedding hist j))
      let z := lift (v (jetKernelOneStepHistoryWhiteEmbedding hist j))
      let t := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z
      momentumNorm (t.1,t.2) ≤ vacuumTreeSystole T / 4) →
    let endpoint (i : Fin (k+1)) :=
      physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E 0) (h.1 i)
    let sign := ((k+1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)
    let row (j : Fin tree.toList.length) := outerBBFFirstChange tree f.blackVertex f.whiteVertex
      hist sign endpoint endpoint (C.submatrix b v) (P.submatrix b v) (.inr (.inl j))
    ∀ W : Finset (Fin tree.toList.length),
      (∑ j ∈ W, ‖row j‖) ≤
        Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (((k+1).factorial : ℝ)⁻¹ * ‖contractionCovarianceProduct (W₀.submatrix b v) hist‖ *
            (η⁻¹ * (4 * Real.exp 4)^(k + physicalT3OuterEmittedDegree h / 2) *
              ∏ i, ∑ tag, coeff i tag / det i tag * cost i tag)) := by
  intro C symbol χs hSpec hStencil label role b v hist patch det coeff cost hdet tree f lift P mass W₀
    hsum himages hshort endpoint sign row W
  let A := C.submatrix b v
  let B := ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist A‖
  let K := (4 * Real.exp 4)^(k + physicalT3OuterEmittedDegree h / 2)
  let band := 1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M)
  have hw : cut.cutoff.weights = w := by rw [hcut]; rfl
  have ht : tree.toList.length = k := by
    rw [Finset.length_toList]
    apply Nat.add_right_cancel (m := 1)
    simpa only [tree, Fintype.card_fin] using wickSpanningTrees_card h.2.2.1.property
  have hpatch (tag : Fin (k+1) → Bool) :
      ((k : ℝ) * B) * (∏ i, det i (tag i)) ≤ (η⁻¹ * K) * ∏ i, cost i (tag i) := by
    let pairs := ∑ i, (patch i (tag i)).1
    let missing := ∑ i, Fintype.card (patch i (tag i)).2.2.Residual
    have hres := physicalT3_uvTupleShortResidual_le_of_projectedStencils_allDegrees G S O w d hd hangle
      hchart hscale hO hinside cut hcut hsep r hr h hdegree P' hi hp o ho hlift L Pmatch tag
      hy₀ hy₁ hy₂ hη hM hA₀ hA₀η hSpec hStencil
    change B * (∏ i, det i (tag i)) ≤
      (Real.exp (η*pairs) * (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) * K at hres
    have hband : 1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M) ≤ band := by
      dsimp only [band]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg M]) hη.le
    have hcount : k ≤ pairs := by
      obtain ⟨white, _, _, _, _⟩ :=
        physicalT3_uvProjectedPatch_pairedSlots h P' hi hp o hlift L Pmatch tag
      have hk := contractionHistory_le hist
      rw [ht] at hk
      refine hk.trans ?_
      simpa only [Fintype.card_fin, Fintype.card_sigma, pairs, patch] using
        Fintype.card_le_of_injective white white.injective
    have hpay : (k : ℝ) ≤ η⁻¹ * Real.exp (η*pairs) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hη, mul_comm]
      have hcount' : (k : ℝ) ≤ pairs := by exact_mod_cast hcount
      exact (mul_le_mul_of_nonneg_left hcount' hη.le).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have hcostProd : (∏ i, cost i (tag i)) = Real.exp (3*η*pairs) * band^missing := by
      simp only [cost, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum,
        pairs, Nat.cast_sum, Finset.mul_sum, band, missing]
    calc
      _ = (k : ℝ) * (B * ∏ i, det i (tag i)) := by ring
      _ ≤ (η⁻¹ * Real.exp (η*pairs)) * ((Real.exp (η*pairs) * band^missing) * K) := by
        refine mul_le_mul hpay (hres.trans ?_) (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by dsimp only [K]; positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hband _) (Real.exp_nonneg _)
      _ = (η⁻¹ * K) * (Real.exp (2*η*pairs) * band^missing) := by
        rw [show 2*η*(pairs : ℝ) = η*pairs + η*pairs by ring, Real.exp_add]
        ring
      _ ≤ _ := by
        rw [hcostProd]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by dsimp only [band]; positivity))
          (by dsimp only [K]; positivity)
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg hη.le (Nat.cast_nonneg pairs)]
  have hcoeff (i : Fin (k+1)) (tag : Bool) : 0 ≤ coeff i tag := by
    unfold coeff
    cases h.1 i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
  have hcost (i : Fin (k+1)) (tag : Bool) : 0 ≤ cost i tag := by
    dsimp only [cost]
    positivity
  have hAmp (i : Fin (k+1)) : ‖endpoint i‖ ≤ ∑ tag, coeff i tag := by
    simpa only [endpoint, coeff, hw] using physicalT3_uvAmplitude_zero_norm_le_split Q hT cut G.twist (h.1 i)
  have hmass : (∏ i, ‖endpoint i‖) * ((k : ℝ) * B) ≤
      (η⁻¹ * K) * ∏ i, ∑ tag, coeff i tag / det i tag * cost i tag :=
    (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hAmp i))
      (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).trans
      (prod_mul_residual_le_of_patchPrices coeff det cost
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (by dsimp only [K]; positivity)
        hcoeff (fun _ _ => norm_nonneg _) hcost hdet hpatch)
  have hf : ‖f.wickSign‖ = 1 := by
    obtain ⟨ε,hε⟩ := f.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm _
  have hsign : ‖(contractionHistorySign hist : ℂ)‖ = 1 := firstTree_unitSign_norm _
  let line (A : Matrix (Fin (firstTreeRoleCount role .fastBlack))
      (Fin (firstTreeRoleCount role .fastBlack)) ℂ) (j : Fin tree.toList.length) :=
    A (jetKernelOneStepHistoryBlackEmbedding hist j) (jetKernelOneStepHistoryWhiteEmbedding hist j)
  let changes := ∑ j ∈ W, ‖outerFirstChangedFactor (line A) (line (P.submatrix b v)) j‖
  have hlines := physicalT3_uvShortSelectedChanges_le_of_fibreMass S O 0 hist
    (rgBerezinCoordinateIndex T ∘ b) (rgBerezinCoordinateIndex T ∘ v) o ho A ha hsum himages hshort W
  change changes ≤ Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
    ((tree.toList.length : ℝ) * ‖contractionCovarianceProduct (W₀.submatrix b v) hist‖) at hlines
  have hcount : (tree.toList.length : ℝ) = k := by exact_mod_cast ht
  rw [hcount] at hlines
  have hrow : (∑ j ∈ W, ‖row j‖) =
      ((k+1).factorial : ℝ)⁻¹ * changes * ((∏ v, ‖endpoint v‖) * B) := by
    simp only [row, outerBBFFirstChange, sign, norm_mul, norm_inv, Complex.norm_natCast,
      hf, hsign, mul_one, norm_prod]
    trans ∑ j ∈ W, ((k+1).factorial : ℝ)⁻¹ *
        ‖outerFirstChangedFactor (line A) (line (P.submatrix b v)) j‖ *
        ((∏ v, ‖endpoint v‖) * B)
    · apply Finset.sum_congr rfl
      intro j _
      dsimp only [B, A, line]
      ac_rfl
    · rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hrow]
  calc
    _ ≤ ((k+1).factorial : ℝ)⁻¹ *
        (Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          ((k : ℝ) * ‖contractionCovarianceProduct (W₀.submatrix b v) hist‖)) *
        ((∏ i, ‖endpoint i‖) * B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlines (by positivity)) (by positivity)
    _ = (Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (((k+1).factorial : ℝ)⁻¹ * ‖contractionCovarianceProduct (W₀.submatrix b v) hist‖)) *
        ((∏ i, ‖endpoint i‖) * ((k : ℝ) * B)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq (by dsimp only [K]; ac_rfl)

end TiltedIsing.Impl.RG.Packet3

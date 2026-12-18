-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingTupleBound
public import TiltedIsing.Impl.Transfer.WitnessSlotSplit
import Mathlib.Tactic

/-! # The coefficient split for the once-marked moving tree estimate -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Grassmann Lozenge Dimers MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace FirstSourceGaussianBanach

noncomputable section

/-- Activity of one chart with specified Gram norms. -/
def witnessMovingChartActivity {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (a c : ℝ) {P : RGTorusPattern T} (ch : TorusFirstTreesInputChart P) (z : ℂ)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ) : ℝ :=
  witnessMovingChartEnvelope cut.cutoff (torusFirstStepModePeriodLattice T)
    (torusFirstStepOrientationCharacter y)⁻¹ cut.profile cut.cutoff.d.1 a c ch.selected
    z (ch.patchMatrix cut.cutoff.weights y).det W B

/-- The paired physical tuple with split scalars is bounded by the
positive support-tree weights of the sum of the two chart activities.
Each choice has its own chart per input and the same original supports. -/
theorem witnessMovingSiteTuple_split_le_of_bareSymbol
    {r d : ℕ} (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z₀).mu = kasteleynSymbol D.cutoff.weights)
    (P : Fin (r+1) → RGTorusPattern T)
    (ch : Bool → ∀ v, TorusFirstTreesInputChart (P v))
    (coef : Bool → Fin (r+1) → ℂ)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (hdet : ∀ b v, coef b v ≠ 0 → ((ch b v).patchMatrix D.cutoff.weights y).det ≠ 0)
    :
    let Γ := rgPeriodLattice T.basis
    let support v := rgTorusPatternSupport (P v)
    let q := 2*s + ε
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T) x z
    let input v := torusFirstTreesPhysicalSiteInput D y (c/Real.sqrt D.cutoff.d.1) (c*Real.sqrt D.cutoff.d.1)
      out (P v) (coef true v + coef false v)
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z₀ y) input)‖ *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    let H := WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))
    ∀ (W : HexCoord → H) (B : CorrectGramBlackForm → H),
      (∀ form b, witnessMovingCorrectedCovariance T y D.cutoff.weights (sourceFastSetup F z₀)
        form b = ⟪W b, B form⟫_ℂ) →
    let place b v := ENNReal.ofReal (witnessMovingChartActivity D y q (c*Real.exp q) (ch b v) (coef b v) (fun b => ‖W b‖) (fun f => ‖B f‖) *
      Real.exp (2*s*(3*(support v).card)))
    let bound := firstTreePatternTupleWeight support (fun v => place true v + place false v) k id
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound := by
  intro Γ support q k input wt H W B hrep place bound
  let select (E : Finset (Fin (r+1))) v : Bool := decide (v ∈ E)
  let subInput E v := torusFirstTreesPhysicalSiteInput D y (c/Real.sqrt D.cutoff.d.1)
    (c*Real.sqrt D.cutoff.d.1) out (P v) (coef (select E v) v)
  let spatialWeight (U : Finset (Fin (2*d))) :=
    Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
  let subWt E U := ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (witnessMovingPhysicalSiteCovariance T F z₀ y) (subInput E))‖ * spatialWeight U
  let subBound E := firstTreePatternTupleWeight support (fun v => place (select E v) v) k id
  have hwt (U : Finset (Fin (2*d))) : wt U ≤ ∑ E, subWt E U := by
    let X v := ((torusFirstTreesPatternWord (P v)).map
      (fun p => ExteriorAlgebra.ι ℂ (torusFirstTreesPhysicalSiteVector T D y
        (c/Real.sqrt D.cutoff.d.1) (c*Real.sqrt D.cutoff.d.1) out p))).prod
    have H := torusFirstTrees_cumulantCoord_norm_le_split
      (witnessMovingPhysicalSiteCovariance T F z₀ y) X (coef true) (coef false) U
    rw [show (∑ E, subWt E U) = (∑ E, ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (witnessMovingPhysicalSiteCovariance T F z₀ y) (subInput E))‖) * spatialWeight U from
      (Finset.sum_mul ..).symm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    convert H using 1
    · rfl
    · apply Finset.sum_congr rfl
      intro E _
      have he : subInput E = fun v => (E.piecewise (coef true) (coef false) v) • X v := by
        funext v
        unfold subInput select torusFirstTreesPhysicalSiteInput Finset.piecewise
        by_cases hv : v ∈ E <;> simp [hv, X]
      rw [he]
  have hB : (∑ E, subBound E) = bound := by
    let trees := ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge k (support (firstTreeLabelledParent F j)) (support j.succ)
    have hshape (f : Fin (r+1) → ℝ≥0∞) : firstTreePatternTupleWeight support f k id =
        (∏ v, f v) * trees := by
      unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm trees
      rw [Finset.mul_sum]
      rfl
    simp only [bound, subBound, hshape, ← Finset.sum_mul]
    congr 1
    rw [Fintype.prod_add]
    apply Finset.sum_congr rfl
    intro E _
    have he (v : Fin (r+1)) : place (select E v) v = E.piecewise (place true) (place false) v := by
      unfold select Finset.piecewise
      by_cases hv : v ∈ E <;> simp [hv]
    simp_rw [he]
    rw [Finset.prod_piecewise, Finset.univ_inter, Finset.compl_eq_univ_sdiff]
  have hmajor (E : Finset (Fin (r+1))) := witnessMovingSiteTuple_le_of_bareSymbol T D F z₀ hw P
    (fun v => ch (select E v) v) y hy0 hy1 hy2 s ε c hs hε hc (fun v => coef (select E v) v)
    out marks hmarks (fun v => hdet (select E v) v) W B hrep
  calc
    (∑ U, ENNReal.ofReal (wt U)) ≤ ∑ U, ∑ E, ENNReal.ofReal (subWt E U) := by
      apply Finset.sum_le_sum
      intro U _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun E _ => by dsimp [subWt]; positivity)]
      exact ENNReal.ofReal_le_ofReal (hwt U)
    _ = ∑ E, ∑ U, ENNReal.ofReal (subWt E U) := Finset.sum_comm
    _ ≤ bound := (Finset.sum_le_sum fun E _ => hmajor E).trans_eq hB

/-- The positive activity of one slot with chart `ch` and coefficient `z`: the completed
leg-and-Gram product at exponent `q = 2s + ε`, times the internal traversal reserve. -/
def witnessMovingChartPlace {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c : ℝ)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    {P : RGTorusPattern T} (ch : TorusFirstTreesInputChart P) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε)) ch z W B *
    Real.exp (2 * s * (3 * (rgTorusPatternSupport P).card)))

namespace WitnessSlotSplit

variable {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D}
  {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} {T : RGTorusShape}
  {hT : T ∈ D.tori} {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s' : ℕ} {hs' : 1 ≤ s'}
  {cut : TorusFirstStepCutoff} {y : Fin 3 → ℂ}

/-- The ordinary activity of a pattern: thin part on the ordinary chart plus fat part on its chart. -/
def movingOrdPlace (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y) (s ε c : ℝ)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  witnessMovingChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P) (sp.ordT P) +
    witnessMovingChartPlace cut y s ε c W B (sp.ordChart P) (sp.ordF P)

/-- The marked activity of a pattern: thin part on the ordinary chart plus fat part on its chart. -/
def movingMarkPlace (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y) (s ε c : ℝ)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  witnessMovingChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P) (sp.mkT P) +
    witnessMovingChartPlace cut y s ε c W B (sp.mkChart P) (sp.mkF P)

end WitnessSlotSplit

/-- The per-tuple Gram/patch bound with marked slots `S` (the moving tuple bound, one chart per thin and fat part of every slot). -/
theorem witnessMovingSelectedTuple_le_of_bareSymbol {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} {T : RGTorusShape}
    {hT : T ∈ D.tori} {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s' : ℕ} {hs' : 1 ≤ s'}
    {cut : TorusFirstStepCutoff} {y : Fin 3 → ℂ}
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z₀).mu = kasteleynSymbol cut.cutoff.weights)
    (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (W : HexCoord → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))) (B : CorrectGramBlackForm → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y)))
    (hrep : ∀ form b, witnessMovingCorrectedCovariance T y cut.cutoff.weights (sourceFastSetup F z₀)
        form b = ⟪W b, B form⟫_ℂ)
    {r : ℕ} (p : Fin (r + 1) → RGTorusPattern T) (S : Finset (Fin (r + 1)))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ z ∈ marks, ∃ i, z ∈ rgTorusPatternSupport (p i)) :
    (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z₀ y)
        (fun v => (if v ∈ S then
            witnessMarkedCoef D marked β hβ ξ hξ T hT x s' hs' cut.cutoff.weights y (p v)
          else witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (p v)) •
          witnessPatternInput cut y c out (p v)))‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
        (marks ∪ U.image out)))) ≤
    firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (p v))
      (fun v => if v ∈ S then sp.movingMarkPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) (p v) else sp.movingOrdPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) (p v))
      (fun a b => 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
        (witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T) a b) id := by
  let ch : Bool → ∀ v, TorusFirstTreesInputChart (p v) := fun b v =>
    cond b (TorusFirstTreesInputChart.ordinary (p v))
      (if v ∈ S then sp.mkChart (p v) else sp.ordChart (p v))
  let coef : Bool → Fin (r + 1) → ℂ := fun b v =>
    cond b (if v ∈ S then sp.mkT (p v) else sp.ordT (p v))
      (if v ∈ S then sp.mkF (p v) else sp.ordF (p v))
  have hdet : ∀ b v, coef b v ≠ 0 → ((ch b v).patchMatrix cut.cutoff.weights y).det ≠ 0 := by
    intro b v hb
    cases b
    · by_cases hv : v ∈ S
      · have e1 : ch false v = sp.mkChart (p v) := if_pos hv
        have e2 : coef false v = sp.mkF (p v) := if_pos hv
        rw [e1]
        rw [e2] at hb
        exact sp.mk_det _ hb
      · have e1 : ch false v = sp.ordChart (p v) := if_neg hv
        have e2 : coef false v = sp.ordF (p v) := if_neg hv
        rw [e1]
        rw [e2] at hb
        exact sp.ord_det _ hb
    · have e0 : ch true v = TorusFirstTreesInputChart.ordinary (p v) := rfl
      rw [e0, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact one_ne_zero
  have h := witnessMovingSiteTuple_split_le_of_bareSymbol T cut F z₀ hw p ch coef y hy0 hy1 hy2 s ε c hs hε hc
    out marks hmarks hdet W B hrep
  have hin : (fun v => (if v ∈ S then
        witnessMarkedCoef D marked β hβ ξ hξ T hT x s' hs' cut.cutoff.weights y (p v)
      else witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (p v)) •
        witnessPatternInput cut y c out (p v)) =
      fun v => torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out (p v) (coef true v + coef false v) := by
    funext v
    rw [torusFirstTreesPhysicalSiteInput_eq_smul]
    by_cases hv : v ∈ S
    · have e2 : coef true v = sp.mkT (p v) := if_pos hv
      have e3 : coef false v = sp.mkF (p v) := if_pos hv
      rw [if_pos hv, e2, e3, sp.mk_eq]
      rfl
    · have e2 : coef true v = sp.ordT (p v) := if_neg hv
      have e3 : coef false v = sp.ordF (p v) := if_neg hv
      rw [if_neg hv, e2, e3, sp.ord_eq]
      rfl
  have hact : (fun v => if v ∈ S then sp.movingMarkPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) (p v)
      else sp.movingOrdPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) (p v)) =
      fun v => ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
          (ch true v) (coef true v) (fun b => ‖W b‖) (fun f => ‖B f‖) * Real.exp (2 * s * (3 * (rgTorusPatternSupport (p v)).card))) +
        ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
          (ch false v) (coef false v) (fun b => ‖W b‖) (fun f => ‖B f‖) * Real.exp (2 * s * (3 * (rgTorusPatternSupport (p v)).card))) := by
    funext v
    have e0 : ch true v = TorusFirstTreesInputChart.ordinary (p v) := rfl
    by_cases hv : v ∈ S
    · have e1 : ch false v = sp.mkChart (p v) := if_pos hv
      have e2 : coef true v = sp.mkT (p v) := if_pos hv
      have e3 : coef false v = sp.mkF (p v) := if_pos hv
      rw [if_pos hv, e0, e1, e2, e3]
      rfl
    · have e1 : ch false v = sp.ordChart (p v) := if_neg hv
      have e2 : coef true v = sp.ordT (p v) := if_neg hv
      have e3 : coef false v = sp.ordF (p v) := if_neg hv
      rw [if_neg hv, e0, e1, e2, e3]
      rfl
  rw [hin, hact]
  exact h

end

end TiltedIsing.Impl.Transfer
end

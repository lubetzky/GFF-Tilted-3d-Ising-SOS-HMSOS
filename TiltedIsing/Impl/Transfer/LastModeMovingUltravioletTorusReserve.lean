-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExceptional
public import TiltedIsing.Impl.Transfer.WitnessMovingSlotSplit
public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionTreeBound
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusSplit
import TiltedIsing.Impl.RG.TorusFirstTreesBulkCommonEnvelope
import Mathlib.Tactic

/-! # The moving exceptional vacuum bound from the physical chart rates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical ENNReal InnerProductSpace

private theorem summable_of_windowTupleWeight
    {P X U : Type*} (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (term : FirstTreeInputTupleIndex P → ℂ)
    (hWindow : firstTreeWindowPatternSeries support activity k ≠ ⊤)
    (index : FirstTreeInputTupleIndex U → FirstTreeInputTupleIndex P)
    (hinj : Function.Injective index)
    (read : FirstTreeInputTupleIndex U → ℂ)
    (hread : ∀ i, read i = term (index i))
    (hterm : ∀ p : FirstTreeInputTupleIndex P, ENNReal.ofReal ‖term p‖ ≤
      firstTreePatternTupleWeight support activity k p.2 * ((p.1 + 1).factorial : ℝ≥0∞)⁻¹) :
    Summable (fun i => ‖read i‖) := by
  have hsum : (∑' p, ENNReal.ofReal ‖term p‖) ≤ firstTreeWindowPatternSeries support activity k := by
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_sigma']
    unfold firstTreeWindowPatternSeries
    apply ENNReal.tsum_le_tsum
    intro r
    change (∑' p : Fin (r + 1) → P,
      firstTreePatternTupleWeight support activity k p * ((r + 1).factorial : ℝ≥0∞)⁻¹) ≤ _
    rw [ENNReal.tsum_mul_right, div_eq_mul_inv]
    have hfac : ((r + 1).factorial : ℝ≥0∞)⁻¹ ≤ (r.factorial : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.factorial_le (Nat.le_succ r))
    refine mul_le_mul' ?_ hfac
    simp only [firstTreePatternTupleWeight]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    simpa only [tsum_fintype] using (le_rfl : (∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
      ∑' p : Fin (r + 1) → P,
        firstTreePatternUnrootedTerm (firstTreeLabelledParent T) support activity k p) ≤ _)
  simp only [hread]
  exact ((torusFirstStep_summable_of_ofReal_le (fun i => norm_nonneg (term i))
    hWindow hsum).1).comp_injective hinj

/-- The ordinary thin and fat moving charts supply the exceptional
vacuum estimate on the actual signed physical cumulants. The size
reserve is spent once per input (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingOrdinaryTuples_and_VacuumExceptional_of_chartRates
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ A.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) {T : RGTorusShape} (hT : T ∈ A.tori)
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (S : LastModeMovingCoordinates T y)
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((fatChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (a c η v : ℝ) (hc : 0 ≤ c) (hη : 0 ≤ η) (hv : 0 < v)
    (G δ : ℝ≥0∞) (hδ : δ ≠ ⊤) (hsmall : 4 * (G * δ / ENNReal.ofReal v) < 1)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) :
    let Γ := rgPeriodLattice T.basis
    let k x z := 2 * torusFirstTreesStencilEdge Γ 0
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) x z
    (∀ x, (∑' z, k x z) ≤ G) →
    let H := WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))
    ∀ (W : HexCoord → H) (B : CorrectGramBlackForm → H),
      (∀ f b, witnessMovingCorrectedCovariance T y cut.cutoff.weights (sourceFastSetup S.family S.member)
        f b = ⟪W b, B f⟫_ℂ) →
    let thin P := ENNReal.ofReal (witnessMovingChartActivity cut y 0 c
      (TorusFirstTreesInputChart.ordinary P)
      (rgTorusLabelledThinCoefficient A β hβ ξ hξ hT Q cut.cutoff.weights y P) (‖W ·‖) (‖B ·‖))
    let fat P := ENNReal.ofReal (witnessMovingChartActivity cut y 0 c (fatChart P)
      (rgTorusLabelledFatCoefficient A β hβ ξ hξ hT Q cut.cutoff.weights y P) (‖W ·‖) (‖B ·‖))
    (∀ root : QuotientHexVertex Γ, (∑' P, if root ∈ rgTorusPatternSupport P then
      (thin P + fat P) * TiltedIsing.Impl.rootedTreeExpWeight
        (ENNReal.ofReal (v + η)) (rgTorusPatternSupport P) else 0) ≤ δ) →
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T E)
    let input (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out
      (torusFirstTreesInputPattern p)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT cut.cutoff.weights y p *
        torusFirstTreesInputSourceFactor (fun _ => 0) p)
    let coeff (p : I) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
        (fun i => input (p.2 i)))
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y c out ∧
    (∀ x : HexCoord ⧸ Γ,
      (∑' p : I, if torusFirstStepImageTorusLarge T a p ∧ x ∈ witnessFirstStepVacuumCells p then
        ENNReal.ofReal ‖coeff p / ((p.1 + 1).factorial : ℂ) /
          ((witnessFirstStepVacuumCells p).card : ℂ)‖ else 0) ≤
        ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) *
          ((δ / (1 - 4 * (G * δ / ENNReal.ofReal v))) * 2)) := by
  intro Γ k hrow H W B hrep thin fat hrate E I input coeff
  let w := cut.cutoff.weights
  let interaction P := thin P + fat P
  let activity := torusFirstTreesCombinedActivity (F := E) w y 0 interaction 0
  let reserve P := ENNReal.ofReal (Real.exp (η * (rgTorusPatternSupport P).card)) * interaction P
  have hres (p : TorusFirstTreesInput T E) :
      torusFirstTreesCombinedActivity w y 0 reserve 0 p =
        ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport p).card)) * activity p := by
    cases p with
    | inl P => rfl
    | inr e => exact (Finset.notMem_empty e.val e.property).elim
  have hnode x : (∑' P, if x ∈ rgTorusPatternSupport P then
      reserve P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
        (rgTorusPatternSupport P) else 0) ≤ δ := by
    have h := torusFirstTrees_rootMass_sizeReserve_le interaction 0 η v le_rfl hη hv.le x
    simp only [zero_mul, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one, add_zero] at h
    exact h.trans (hrate x)
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · exact hy₀ ▸ norm_one
    · exact hy₁
    · exact hy₂
  have hroot := torusFirstTrees_combinedRootedSeries_le_of_interactionRooted E w y hy
    (0 : RGTorusEdgeOrbit T → ℂ) 0 le_rfl zero_le_one (fun _ _ => by simp)
    reserve k v hv G δ 0 hrow hnode
  let denominator := 1 - 4 * (G * δ / ENNReal.ofReal v)
  have hfinite : δ / denominator ≠ ⊤ :=
    ENNReal.div_ne_top hδ (ne_of_gt (tsub_pos_iff_lt.mpr hsmall))
  have hk (x z : QuotientHexVertex Γ) : k x z = k z x :=
    congrArg (2 * ·) (torusFirstTrees_stencilEdge_comm Γ 0
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) x z)
  have hbound (p : I) :
      (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
          (fun i => input (p.2 i)))‖) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p.2 := by
    let P i := torusFirstTreesInputPattern (p.2 i)
    let charts (b : Bool) i := if b then fatChart (P i) else TorusFirstTreesInputChart.ordinary (P i)
    let z b i := torusFirstStepImageSplitScalar Q hT cut y b (P i)
    have hchart b i : ((charts b i).patchMatrix w y).det ≠ 0 := by
      cases b
      · change ((TorusFirstTreesInputChart.ordinary (P i)).patchMatrix w y).det ≠ 0
        rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
        exact one_ne_zero
      · exact hdet (P i)
    have h := witnessMovingSiteTuple_split_le_of_bareSymbol T cut S.family S.member hbare P charts z
      y hy₀ hy₁ hy₂ 0 0 c le_rfl le_rfl hc out ∅
      (fun x hx => (Finset.notMem_empty x hx).elim) (fun b i _ => hchart b i) W B hrep
    dsimp only at h
    let X i := torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out (P i) (z true i + z false i)
    have hX (i : Fin (p.1 + 1)) : X i = input (p.2 i) := by
      unfold X input z P
      rw [torusFirstStep_imageSplitScalar_add Q hT cut y (p.2 i)]
      rfl
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let row (U : Finset (Fin (2 * d))) := ENNReal.ofReal
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C X)‖
    have hact : activity = fun t => interaction (torusFirstTreesInputPattern t) := by
      funext t
      cases t with
      | inl P => rfl
      | inr e => exact (Finset.notMem_empty e.val e.property).elim
    rw [hact]
    have hsign (P : RGTorusPattern T) : ‖torusFirstTreesPatchInputSign P‖ = 1 := by
      simp [torusFirstTreesPatchInputSign]
    have hsignActivity (P₀ : RGTorusPattern T) (ch : TorusFirstTreesInputChart P₀) (μ : ℂ) :
        witnessMovingChartActivity cut y 0 c ch (torusFirstTreesPatchInputSign P₀ * μ) (‖W ·‖) (‖B ·‖) =
          witnessMovingChartActivity cut y 0 c ch μ (‖W ·‖) (‖B ·‖) := by
      unfold witnessMovingChartActivity witnessMovingChartEnvelope
      rw [mul_div_assoc, norm_mul, hsign, one_mul]
    have hfat (i : Fin (p.1 + 1)) :
        ENNReal.ofReal (witnessMovingChartActivity cut y 0 c (charts true i) (z true i)
          (‖W ·‖) (‖B ·‖)) = fat (P i) :=
      congrArg ENNReal.ofReal (hsignActivity (P i) (fatChart (P i))
        (rgTorusLabelledFatCoefficient A β hβ ξ hξ hT Q w y (P i)))
    have hthin (i : Fin (p.1 + 1)) :
        ENNReal.ofReal (witnessMovingChartActivity cut y 0 c (charts false i) (z false i)
          (‖W ·‖) (‖B ·‖)) = thin (P i) :=
      congrArg ENNReal.ofReal (hsignActivity (P i) (TorusFirstTreesInputChart.ordinary (P i))
        (rgTorusLabelledThinCoefficient A β hβ ξ hξ hT Q w y (P i)))
    simp only [mul_zero, zero_mul, zero_add, add_zero, Real.exp_zero, mul_one, hfat, hthin] at h
    have hactivities : (fun i => fat (P i) + thin (P i)) = interaction ∘ P :=
      funext fun i => add_comm _ _
    rw [hactivities] at h
    rw [show (fun i => input (p.2 i)) = X from (funext hX).symm]
    change (∑ U, row U) ≤ firstTreePatternTupleWeight torusFirstTreesInputSupport
      (interaction ∘ torusFirstTreesInputPattern) k p.2
    unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm at h ⊢
    simpa only [row, X, C, P, k, Function.comp_apply, id_eq,
      torusFirstTrees_inputPattern_support] using h

  refine ⟨?_, ?_⟩
  · intro U
    let term (i : I) :=
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant
        (witnessMovingPhysicalSiteCovariance T S.family S.member y)
        (fun j => input (i.2 j))) / ((i.1 + 1).factorial : ℂ)
    let e (i : FirstTreeInputTupleIndex (RGTorusPattern T)) : I :=
      ⟨i.1, fun j => .inl (i.2 j)⟩
    have hin (P : RGTorusPattern T) : input (.inl P) =
        witnessOrdinaryCoef A β ξ hT w y P • witnessPatternInput cut y c out P := by
      unfold input
      rw [torusFirstTreesPhysicalSiteInput_eq_smul]
      simp only [torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar,
        torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, Complex.exp_zero,
        Finset.prod_const_one, mul_one, witnessOrdinaryCoef, witnessPatternInput, w]
    refine summable_of_windowTupleWeight torusFirstTreesInputSupport activity k term ?_
      e ?_ _ ?_ ?_
    · have hWindow := torusFirstTrees_combinedWindowSeries_le_of_interactionRooted E w y hy
        (0 : RGTorusEdgeOrbit T → ℂ) 0 le_rfl zero_le_one (fun _ _ => by simp)
        interaction k v hv G δ 0 hrow (fun x => (le_trans ?_ (hrate x)))
      · simp only [mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero] at hWindow
        exact ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) hδ)
          (ne_of_gt (tsub_pos_iff_lt.mpr hsmall))) hWindow
      · apply ENNReal.tsum_le_tsum
        intro P
        split_ifs
        · exact mul_le_mul_of_nonneg_left
            (by unfold TiltedIsing.Impl.rootedTreeExpWeight
                apply EReal.exp_monotone
                exact_mod_cast mul_le_mul_of_nonneg_right
                  (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hη))
                  (by positivity : 0 ≤ ((rgTorusPatternSupport P).card : ℝ≥0∞))) bot_le
        · rfl
    · rintro ⟨r, p⟩ ⟨r', p'⟩ he
      have hr := congrArg Sigma.fst he
      dsimp [e] at hr
      subst r'
      have hh := (Sigma.mk.inj_iff.mp he).2
      exact congrArg (Sigma.mk r) (funext fun i => Sum.inl.inj (congrFun (eq_of_heq hh) i))
    · intro i
      dsimp only [term, e]
      simp only [hin, w]
    · intro i
      dsimp only [term]
      rw [norm_div, Complex.norm_natCast, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_natCast, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ U)).trans (hbound i)
  · apply lastMode_movingVacuumExceptional_le_of_rootedSeries A β ξ hT cut S c out a η hη activity k hk
      (δ / denominator) hfinite
    · intro root
      rw [← funext hres]
      simpa only [mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero, ENNReal.zero_div] using hroot root
    · intro p
      exact (Finset.single_le_sum (s := Finset.univ) (f := fun U : Finset (Fin (2 * d)) =>
        ENNReal.ofReal ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
          (witnessMovingPhysicalSiteCovariance T S.family S.member y) (fun i => input (p.2 i)))‖)
        (fun _ _ => bot_le) (Finset.mem_univ ∅)).trans (hbound p)

/-- The exceptional vacuum estimate at a fixed chart. -/
theorem lastMode_movingVacuumExceptional_le_of_chartRates
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ A.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) {T : RGTorusShape} (hT : T ∈ A.tori)
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (S : LastModeMovingCoordinates T y)
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((fatChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (a c η v : ℝ) (hc : 0 ≤ c) (hη : 0 ≤ η) (hv : 0 < v)
    (G δ : ℝ≥0∞) (hδ : δ ≠ ⊤) (hsmall : 4 * (G * δ / ENNReal.ofReal v) < 1)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) :
    let Γ := rgPeriodLattice T.basis
    let k x z := 2 * torusFirstTreesStencilEdge Γ 0
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) x z
    (∀ x, (∑' z, k x z) ≤ G) →
    let H := WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))
    ∀ (W : HexCoord → H) (B : CorrectGramBlackForm → H),
      (∀ f b, witnessMovingCorrectedCovariance T y cut.cutoff.weights (sourceFastSetup S.family S.member)
        f b = ⟪W b, B f⟫_ℂ) →
    let thin P := ENNReal.ofReal (witnessMovingChartActivity cut y 0 c
      (TorusFirstTreesInputChart.ordinary P)
      (rgTorusLabelledThinCoefficient A β hβ ξ hξ hT Q cut.cutoff.weights y P) (‖W ·‖) (‖B ·‖))
    let fat P := ENNReal.ofReal (witnessMovingChartActivity cut y 0 c (fatChart P)
      (rgTorusLabelledFatCoefficient A β hβ ξ hξ hT Q cut.cutoff.weights y P) (‖W ·‖) (‖B ·‖))
    (∀ root : QuotientHexVertex Γ, (∑' P, if root ∈ rgTorusPatternSupport P then
      (thin P + fat P) * TiltedIsing.Impl.rootedTreeExpWeight
        (ENNReal.ofReal (v + η)) (rgTorusPatternSupport P) else 0) ≤ δ) →
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T E)
    let input (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out
      (torusFirstTreesInputPattern p)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT cut.cutoff.weights y p *
        torusFirstTreesInputSourceFactor (fun _ => 0) p)
    let coeff (p : I) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
        (fun i => input (p.2 i)))
    ∀ x : HexCoord ⧸ Γ,
      (∑' p : I, if torusFirstStepImageTorusLarge T a p ∧ x ∈ witnessFirstStepVacuumCells p then
        ENNReal.ofReal ‖coeff p / ((p.1 + 1).factorial : ℂ) /
          ((witnessFirstStepVacuumCells p).card : ℂ)‖ else 0) ≤
        ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) *
          ((δ / (1 - 4 * (G * δ / ENNReal.ofReal v))) * 2) := by
  intro Γ k hrow H W B hrep thin fat hrate E I input coeff
  exact (lastMode_movingOrdinaryTuples_and_VacuumExceptional_of_chartRates A β hβ ξ hξ hT
    Q cut y hy₀ hy₁ hy₂ S hbare fatChart hdet a c η v hc hη hv G δ hδ hsmall out
    hrow W B hrep hrate).2

end TiltedIsing.Impl.Transfer

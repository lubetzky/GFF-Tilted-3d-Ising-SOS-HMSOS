-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusReserve
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusSplit
import TiltedIsing.Impl.RG.TorusFirstTreesBulkCommonEnvelope
import Mathlib.Tactic

/-! # The exceptional moving ultraviolet mass with exterior fields -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical ENNReal InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
private theorem exceptionalMass_at_cell
    {T : RGTorusShape} (a η : ℝ) (hη : 0 ≤ η)
    (activity : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x z, k x z = k z x) (δ : ℝ≥0∞) (hδ : δ ≠ ⊤) :
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T E)
    let support := torusFirstTreesInputSupport (T := T) (F := E)
    let reserved P := ENNReal.ofReal (Real.exp (η * (support P).card)) * activity P
    (∀ x, firstTreePatternSeries support reserved k x ≤ δ) →
    ∀ coeffMass : I → ℝ≥0∞,
    (∀ p : I, coeffMass p ≤ firstTreePatternTupleWeight support activity k p.2) →
    ∀ x : HexCoord ⧸ rgPeriodLattice T.basis,
      (∑' p : I, if torusFirstStepImageTorusLarge T a p ∧ x ∈ witnessFirstStepVacuumCells p then
        coeffMass p / ((p.1 + 1).factorial : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) * (δ * 2) := by
  intro E I support reserved hroot coeffMass hcoeff x
  let leg (v : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ := if v.1 = x then 1 else 0
  have hleg : (∑' v, leg v) ≤ 2 := by
    have hlegSum : (∑' v, leg v) = leg (x, false) + leg (x, true) := by
      rw [tsum_eq_sum (s := {(x, false), (x, true)})]
      · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      · rintro ⟨z, color⟩ hz
        have hzx : z ≠ x := by
          rintro rfl
          cases color <;> simp at hz
        simp [leg, hzx]
    rw [hlegSum]
    norm_num [leg]
  let mass (p : I) := if x ∈ witnessFirstStepVacuumCells p then
    firstTreePatternTupleWeight support reserved k p.2 else 0
  have hmass (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T E) :
      mass ⟨r, p⟩ ≤ firstTreePatternTupleWeight support reserved k p *
        ∑ i, ∑ z ∈ support (p i), leg z := by
    by_cases hx : x ∈ witnessFirstStepVacuumCells ⟨r, p⟩
    · have ht := hx
      unfold witnessFirstStepVacuumCells at ht
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp ht
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
      have hle : 1 ≤ ∑ i, ∑ z ∈ support (p i), leg z := by
        rw [← show leg z = 1 by simp [leg, hzx]]
        have hi' : z ∈ support (p i) := hi
        exact (Finset.single_le_sum (f := leg) (fun _ _ => zero_le) hi').trans
          (Finset.single_le_sum (f := fun j => ∑ v ∈ support (p j), leg v)
            (fun _ _ => zero_le) (Finset.mem_univ i))
      simpa only [mass, ite_eq_left hx] using
        (le_mul_of_one_le_right' (a := firstTreePatternTupleWeight support reserved k p) hle)
    · simp only [mass, ite_eq_right hx, zero_le]
  have hb := (torusFirstTrees_absoluteMarkedMassSeries_le_of_tupleBound reserved k hk leg δ 2
    hδ (by norm_num) hleg hroot mass hmass).1
  let decay := ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb bot_le)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  split_ifs with hp
  · have hn : 2 * (a * (T.scale : ℝ)) ≤ ∑ i, ((support (p.2 i)).card : ℝ) :=
      torusFirstTrees_inputSupport_sum_ge_of_pattern p (a * (T.scale : ℝ)) hp.1
    have hge : 1 ≤ decay *
        ENNReal.ofReal (Real.exp (η * ∑ i, ((support (p.2 i)).card : ℝ))) := by
      dsimp only [decay]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_exp
      nlinarith [mul_le_mul_of_nonneg_left hn hη]
    have hres : coeffMass p ≤ decay * firstTreePatternTupleWeight support reserved k p.2 := by
      rw [torusFirstTrees_tupleSize_reweight, ← mul_assoc]
      exact (hcoeff p).trans (le_mul_of_one_le_left' hge)
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (by simpa only [mass, ite_eq_left hp.2] using hres) _
  · exact bot_le

/-- The actual moving physical torus cumulants with positive exterior
degree and a spatial tree weight have an exponential size tail in each input-cell root. The
moving thin and fat chart estimates supply the norm before applying
the initial size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingTorusExceptionalWeightedMass_le_of_chartRates
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ A.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) {T : RGTorusShape} (hT : T ∈ A.tori)
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (S : LastModeMovingCoordinates T y)
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((fatChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (a c η v s : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c) (hη : 0 ≤ η) (hv : 0 < v)
    (G δ : ℝ≥0∞) (hδ : δ ≠ ⊤) (hsmall : 4 * (G * δ / ENNReal.ofReal v) < 1)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) :
    let Γ := rgPeriodLattice T.basis
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2 * s)
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) x z
    (∀ x, (∑' z, k x z) ≤ G) →
    let H := WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))
    ∀ (W : HexCoord → H) (B : CorrectGramBlackForm → H),
      (∀ f b, witnessMovingCorrectedCovariance T y cut.cutoff.weights (sourceFastSetup S.family S.member)
        f b = ⟪W b, B f⟫_ℂ) →
    let thin P := ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s) (c * Real.exp (2 * s))
      (TorusFirstTreesInputChart.ordinary P)
      (rgTorusLabelledThinCoefficient A β hβ ξ hξ hT Q cut.cutoff.weights y P) (‖W ·‖) (‖B ·‖))
    let fat P := ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s) (c * Real.exp (2 * s)) (fatChart P)
      (rgTorusLabelledFatCoefficient A β hβ ξ hξ hT Q cut.cutoff.weights y P) (‖W ·‖) (‖B ·‖))
    (∀ root : QuotientHexVertex Γ, (∑' P, if root ∈ rgTorusPatternSupport P then
      (thin P + fat P) * TiltedIsing.Impl.rootedTreeExpWeight
        (ENNReal.ofReal (v + η + 6 * s)) (rgTorusPatternSupport P) else 0) ≤ δ) →
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T E)
    let input (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out
      (torusFirstTreesInputPattern p)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT cut.cutoff.weights y p *
        torusFirstTreesInputSourceFactor (fun _ => 0) p)
    let coeffMass (p : I) := ∑ U : Finset (Fin (2 * d)), if U.Nonempty then
      ENNReal.ofReal (‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
          (fun i => input (p.2 i)))‖ *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (U.image out))) else 0
    ∀ x : HexCoord ⧸ Γ,
      (∑' p : I, if torusFirstStepImageTorusLarge T a p ∧ x ∈ witnessFirstStepVacuumCells p then
        coeffMass p / ((p.1 + 1).factorial : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) *
          ((δ / (1 - 4 * (G * δ / ENNReal.ofReal v))) * 2) := by
  intro Γ k hrow H W B hrep thin fat hrate E I input coeffMass
  let w := cut.cutoff.weights
  let raw P := thin P + fat P
  let interaction P := ENNReal.ofReal (Real.exp (6 * s * (rgTorusPatternSupport P).card)) * raw P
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
    refine h.trans (le_trans ?_ (hrate x))
    simpa only [interaction, raw, zero_mul, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one,
      add_zero] using torusFirstTrees_rootMass_sizeReserve_le raw 0 (6 * s) (v + η)
        le_rfl (by positivity) (by positivity) x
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
    congrArg (2 * ·) (torusFirstTrees_stencilEdge_comm Γ (2 * s)
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) x z)
  refine exceptionalMass_at_cell a η hη activity k hk (δ / denominator) hfinite ?_ coeffMass ?_
  · intro root
    rw [← funext hres]
    simpa only [mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero, ENNReal.zero_div] using hroot root
  · intro p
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
      y hy₀ hy₁ hy₂ s 0 c hs le_rfl hc out ∅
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
      (‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C X)‖ *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (U.image out)))
    have hsub : coeffMass p ≤ ∑ U, row U := by
      have hX' : X = fun i => input (p.2 i) := funext hX
      apply Finset.sum_le_sum
      intro U _
      by_cases hU : U.Nonempty <;> simp [row, hU, hX', C]
    have hact : activity = fun t => interaction (torusFirstTreesInputPattern t) := by
      funext t
      cases t with
      | inl P => rfl
      | inr e => exact (Finset.notMem_empty e.val e.property).elim
    refine hsub.trans ?_
    rw [hact]
    have hsign (P : RGTorusPattern T) : ‖torusFirstTreesPatchInputSign P‖ = 1 := by
      simp [torusFirstTreesPatchInputSign]
    have hsignActivity (P₀ : RGTorusPattern T) (ch : TorusFirstTreesInputChart P₀) (μ : ℂ) :
        witnessMovingChartActivity cut y (2 * s) (c * Real.exp (2 * s)) ch (torusFirstTreesPatchInputSign P₀ * μ) (‖W ·‖) (‖B ·‖) =
          witnessMovingChartActivity cut y (2 * s) (c * Real.exp (2 * s)) ch μ (‖W ·‖) (‖B ·‖) := by
      unfold witnessMovingChartActivity witnessMovingChartEnvelope
      rw [mul_div_assoc, norm_mul, hsign, one_mul]
    have hfat (i : Fin (p.1 + 1)) :
        ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s) (c * Real.exp (2 * s)) (charts true i) (z true i)
          (‖W ·‖) (‖B ·‖)) = fat (P i) :=
      congrArg ENNReal.ofReal (hsignActivity (P i) (fatChart (P i))
        (rgTorusLabelledFatCoefficient A β hβ ξ hξ hT Q w y (P i)))
    have hthin (i : Fin (p.1 + 1)) :
        ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s) (c * Real.exp (2 * s)) (charts false i) (z false i)
          (‖W ·‖) (‖B ·‖)) = thin (P i) :=
      congrArg ENNReal.ofReal (hsignActivity (P i) (TorusFirstTreesInputChart.ordinary (P i))
        (rgTorusLabelledThinCoefficient A β hβ ξ hξ hT Q w y (P i)))
    have hactivities :
        (fun i =>
          ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s) (c * Real.exp (2 * s))
            (charts true i) (z true i) (‖W ·‖) (‖B ·‖) *
              Real.exp (2 * s * (3 * (rgTorusPatternSupport (P i)).card))) +
          ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s) (c * Real.exp (2 * s))
            (charts false i) (z false i) (‖W ·‖) (‖B ·‖) *
              Real.exp (2 * s * (3 * (rgTorusPatternSupport (P i)).card)))) =
          interaction ∘ P := by
      funext i
      rw [mul_comm (witnessMovingChartActivity _ _ _ _ _ _ _ _) (Real.exp _),
        mul_comm (witnessMovingChartActivity _ _ _ _ _ _ _ _) (Real.exp _)]
      simp only [ENNReal.ofReal_mul (Real.exp_nonneg _), hfat, hthin, Function.comp_apply]
      have he : 2 * s * (3 * ((rgTorusPatternSupport (P i)).card : ℝ)) =
          6 * s * (rgTorusPatternSupport (P i)).card := by ring
      rw [he, ← mul_add, add_comm (fat (P i))]
    simp only [add_zero, Finset.empty_union] at h
    rw [hactivities] at h
    change (∑ U, row U) ≤ firstTreePatternTupleWeight torusFirstTreesInputSupport
      (interaction ∘ torusFirstTreesInputPattern) k p.2
    unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm at h ⊢
    simpa only [row, X, C, P, k, Function.comp_apply, id_eq,
      torusFirstTrees_inputPattern_support] using h

/-- The actual moving physical torus cumulants with positive exterior
degree have an exponential size tail in each input-cell root. The
moving thin and fat chart estimates supply the norm before applying
the initial size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingTorusExceptionalMass_le_of_chartRates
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
    let coeffMass (p : I) := ∑ U : Finset (Fin (2 * d)), if U.Nonempty then
      ENNReal.ofReal ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
          (fun i => input (p.2 i)))‖ else 0
    ∀ x : HexCoord ⧸ Γ,
      (∑' p : I, if torusFirstStepImageTorusLarge T a p ∧ x ∈ witnessFirstStepVacuumCells p then
        coeffMass p / ((p.1 + 1).factorial : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) *
          ((δ / (1 - 4 * (G * δ / ENNReal.ofReal v))) * 2) := by
  intro Γ k hrow H W B hrep thin fat hrate E I input coeffMass x
  simpa only [mul_zero, zero_mul, add_zero, Real.exp_zero, mul_one] using
    lastMode_movingTorusExceptionalWeightedMass_le_of_chartRates A β hβ ξ hξ hT Q cut y
      hy₀ hy₁ hy₂ S hbare fatChart hdet a c η v 0 le_rfl hc hη hv G δ hδ hsmall out
      (by simpa only [mul_zero] using hrow) W B hrep
      (by simpa only [mul_zero, zero_mul, add_zero, Real.exp_zero, mul_one] using hrate) x

/-- Averaging the cell estimates bounds the full torus mass. Every
tuple contributes at at least one cell, since each original interaction
pattern has nonempty support. -/
theorem lastMode_movingTorusExceptionalMass_normalized_le_of_cellBounds
    (T : RGTorusShape) (a : ℝ) :
    let Γ := rgPeriodLattice T.basis
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    ∀ (term : I → ℝ≥0∞) (bound : ℝ≥0∞),
      (∀ x : HexCoord ⧸ Γ, (∑' p : I,
        if torusFirstStepImageTorusLarge T a p ∧ x ∈ witnessFirstStepVacuumCells p then term p else 0) ≤ bound) →
      (Fintype.card (HexCoord ⧸ Γ) : ℝ≥0∞)⁻¹ *
        (∑' p : I, if torusFirstStepImageTorusLarge T a p then term p else 0) ≤ bound := by
  intro Γ I term bound hcell
  let f (p : I) (x : HexCoord ⧸ Γ) :=
    if torusFirstStepImageTorusLarge T a p ∧ x ∈ witnessFirstStepVacuumCells p then term p else 0
  have hf (p : I) : (if torusFirstStepImageTorusLarge T a p then term p else 0) ≤ ∑ x, f p x := by
    split_ifs with hp
    · have hn : (torusFirstTreesInputSupport (p.2 0)).Nonempty := by
        generalize p.2 0 = u
        cases u with
        | inl P =>
          obtain ⟨e, he⟩ := P.property.1
          exact ⟨e.1.val, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩⟩
        | inr e => exact (Finset.notMem_empty e.val e.property).elim
      obtain ⟨x, hx⟩ := hn
      have hc : x.1 ∈ witnessFirstStepVacuumCells p := Finset.mem_image.mpr
        ⟨x, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩, rfl⟩
      simpa only [f, hp, hc, and_self, ite_true] using
        (Finset.single_le_sum (f := f p) (fun _ _ => bot_le) (Finset.mem_univ x.1))
    · exact bot_le
  have hsum : (∑' p : I, if torusFirstStepImageTorusLarge T a p then term p else 0) ≤
      (Fintype.card (HexCoord ⧸ Γ) : ℝ≥0∞) * bound := by
    calc
      _ ≤ ∑' p, ∑ x, f p x := ENNReal.tsum_le_tsum hf
      _ = ∑ x, ∑' p, f p x := Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
      _ ≤ ∑ _x : HexCoord ⧸ Γ, bound := Finset.sum_le_sum fun x _ => hcell x
      _ = _ := by simp [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hsum bot_le).trans_eq ?_
  rw [← mul_assoc, mul_comm
    ((Fintype.card (HexCoord ⧸ Γ) : ℝ≥0∞)⁻¹) (Fintype.card (HexCoord ⧸ Γ) : ℝ≥0∞),
    ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

end TiltedIsing.Impl.Transfer

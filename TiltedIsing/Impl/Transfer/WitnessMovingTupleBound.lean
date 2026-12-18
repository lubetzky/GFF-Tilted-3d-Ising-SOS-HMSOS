-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingPatchCovariance
public import TiltedIsing.Impl.RG.TorusFirstTreesActualSiteTupleBound
import Mathlib.Tactic

/-! # The selected-chart bound for spatial cumulants at the matched cutoff -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Grassmann Lozenge Dimers MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

/-- The completed positive payload of all occurrence choices in the fat
chart. The determinant and external costs use the actual column. The
Gram norms may be those of the matched shifted finite grid. Pad the fast
cost before adding the external cost, as in the selected-column tree
comparison where a tree endpoint can be removed from a fast product. -/
@[expose] noncomputable def witnessMovingChartEnvelope
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (ζ : FirstParametersProfile) (d a c : ℝ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (coefficient det : ℂ)
    (whiteNorm : HexCoord → ℝ) (blackNorm : CorrectGramBlackForm → ℝ) : ℝ :=
  ‖coefficient / det‖ * firstNodeCompletedEnvelope
    (fun _ => torusFirstTrees_fatWhiteCost Γ
      (τ.compAddMonoidHom Γ.subtype) D.weights ζ d a c)
    (fun i => max 1 (whiteNorm (selectedPatchFourierCoord (-S.white i))))
    (torusFirstTrees_fatBlackCost Γ (τ.compAddMonoidHom Γ.subtype) D.weights ζ d a c S)
    (fun i => max 1 (blackNorm (firstNodePatchForm S D.weights i)))

/-- Regroup the actual physical leg and Gram budgets by input. The
factor from the stretched distance is absorbed by the degree weight. -/
theorem witnessMovingBudgets_product
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (D : TorusFirstStepCutoff) (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (y : Fin 3 → ℂ) (a c : ℝ) (hc : 0 ≤ c)
    (coef det : V → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let d := D.cutoff.d.1
    ∀ (whiteNorm : HexCoord → ℝ) (blackNorm : CorrectGramBlackForm → ℝ),
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let f (x : FirstTreePatchLabel n) :=
      torusFirstTreesPhysicalExternalBudget (T := T) S D y (c / Real.sqrt d) (c * Real.sqrt d) a x +
        if x.2 then max 1 (whiteNorm (torusFirstStepModeCoordinates (-(S x.1.1).white x.1.2)))
        else max 1 (blackNorm (firstNodePatchForm (S x.1.1) D.cutoff.weights x.1.2))
    (∏ i, ‖coef i / det i‖) * (∏ j, f (label j)) =
      ∏ i, witnessMovingChartEnvelope D.cutoff Γ τ D.profile d a
        (c * Real.exp a) (S i) (coef i) (det i) whiteNorm blackNorm := by
  intro Γ τ d whiteNorm blackNorm label f
  let θ := τ.compAddMonoidHom Γ.subtype
  let whiteCost := torusFirstTrees_fatWhiteCost Γ θ D.cutoff.weights D.profile d a (c * Real.exp a)
  let blackCost (i : V) := torusFirstTrees_fatBlackCost Γ θ D.cutoff.weights D.profile d a
    (c * Real.exp a) (S i)
  have hw : 0 ≤ whiteCost := by
    unfold whiteCost torusFirstTrees_fatWhiteCost firstStepTorusWeightedNorm
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hb (i : V) (j : Fin (n i)) : 0 ≤ blackCost i j := by
    unfold blackCost torusFirstTrees_fatBlackCost firstStepTorusWeightedNorm
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) (Real.sqrt_nonneg _)
  have hfw (i : V) (j : Fin (n i)) : f (⟨i,j⟩,true) =
      whiteCost + max 1 (whiteNorm (selectedPatchFourierCoord (-(S i).white j))) := by
    let E := firstStepTorusWeightedNorm Γ a (infraredTwistedPeriodization Γ θ
      (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*d) 0))
    let N := max 1 (whiteNorm (selectedPatchFourierCoord (-(S i).white j)))
    change c * Real.sqrt d * Real.exp a * E + N = c * Real.exp a * Real.sqrt d * E + N
    ring
  have hfb (i : V) (j : Fin (n i)) : f (⟨i,j⟩,false) =
      blackCost i j + max 1 (blackNorm (firstNodePatchForm (S i) D.cutoff.weights j)) := by
    let E := firstStepTorusWeightedNorm Γ a (infraredTwistedPeriodization Γ θ
      (firstBalanceBlackKernel (S i) D.cutoff.weights D.profile.toFun (2*d) j))
    let N := max 1 (blackNorm (firstNodePatchForm (S i) D.cutoff.weights j))
    change c / Real.sqrt d * Real.exp a * E + N = (c * Real.exp a * E) / Real.sqrt d + N
    ring
  change (∏ i, ‖coef i / det i‖) * (∏ j, f (firstTreeInputSlotLabel (firstTreePatchWord n) j)) = _
  rw [firstTreeSlotProduct_labels, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [firstTreePatchWord, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, hfw, hfb, witnessMovingChartEnvelope, firstNodeCompletedEnvelope]
  congr 1
  change (∏ j, (whiteCost + max 1 (whiteNorm (selectedPatchFourierCoord (-(S i).white j))))) *
    (∏ j, (blackCost i j + max 1 (blackNorm (firstNodePatchForm (S i) D.cutoff.weights j)))) =
      (∏ j, max 1 (whiteCost + max 1 (whiteNorm (selectedPatchFourierCoord (-(S i).white j))))) *
      (∏ j, max 1 (blackCost i j + max 1 (blackNorm (firstNodePatchForm (S i) D.cutoff.weights j))))
  have hmax (b k : ℝ) (hb : 0 ≤ b) : max 1 (b + max 1 k) = b + max 1 k :=
    max_eq_right ((le_max_left 1 k).trans (le_add_of_nonneg_left hb))
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => (hmax whiteCost _ hw).symm)
    (Finset.prod_congr rfl fun j _ => (hmax (blackCost i j) _ (hb i j)).symm)

/-- The actual physical quotient cumulant has the selected chart
support-tree majorant. The source marks can
retain every input site, so the same inequality controls the full
footprint for the spatial tail. -/
theorem witnessMovingPhysicalSupportBound_of_bareSymbol
    {r d : ℕ} {n t : Fin (r+1) → ℕ}
    (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z₀).mu = kasteleynSymbol D.cutoff.weights)
    (a b : Fin (r+1) → ℝ) (P : Fin (r+1) → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (hcharts : ∀ v (p : Fin (t v)), ∃ V₀ : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (S v).patch i = some p → (S v).black i ∈ V₀ ∧ (S v).white i ∈ V₀)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (coef : Fin (r+1) → ℂ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let support v := rgTorusPatternSupport (P v)
    let g := witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T
    let C := witnessMovingPhysicalPatchCovariance ST F z₀ y
    let rB := c / Real.sqrt D.cutoff.d.1
    let rW := c * Real.sqrt D.cutoff.d.1
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant C (fun v => coef v • firstTreePatchFullInput e v))‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    let q := 2*s + ε
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
    let H := WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))
    ∀ (W : HexCoord → H) (B : CorrectGramBlackForm → H),
      (∀ form b, witnessMovingCorrectedCovariance T y D.cutoff.weights (sourceFastSetup F z₀)
        form b = ⟪W b, B form⟫_ℂ) →

    let activity (v : Fin (r+1)) :=
      ENNReal.ofReal (witnessMovingChartEnvelope D.cutoff Γm τ D.profile D.cutoff.d.1 q
        (c * Real.exp q) (S v) (coef v) (K v).det (fun b => ‖W b‖) (fun f => ‖B f‖) *
          Real.exp (2*s*(3*(support v).card)))
    let trees := ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge (fun x z => 2*torusFirstTreesStencilEdge Γ (2*s) g x z)
        (support (firstTreeLabelledParent F j)) (support j.succ)
    (∑ U, ENNReal.ofReal (wt U)) ≤ (∏ v, activity v) * trees := by
  intro Γ Γm τ ST K support g C rB rW e label wt q hdet H W B hrep activity trees
  let ext := torusFirstTreesPhysicalExternalBudget (T := T) S D y rB rW q
  let cost (x : FirstTreePatchLabel n) := ext x +
    if x.2 then max 1 ‖W (torusFirstStepModeCoordinates (-(S x.1.1).white x.1.2))‖
    else max 1 ‖B (firstNodePatchForm (S x.1.1) D.cutoff.weights x.1.2)‖
  obtain ⟨hext, hleg, _⟩ :=
    torusFirstTrees_actualExternal_markedBudgets D a b P S hB hW hcharts y hy0 hy1 hy2 rB rW
      (by dsimp [rB]; positivity) (by dsimp [rW]; positivity) out s ε hs hε
  let X := ∏ v, ‖coef v / (K v).det‖
  let Y := ∏ j, cost (label j)
  let Z := Real.exp (2*s*(3*∑ i, ((support i).card : ℝ)))
  have hX : 0 ≤ X := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hY : 0 ≤ Y := by
    apply Finset.prod_nonneg
    intro i _
    dsimp only [cost]
    split <;> exact add_nonneg (hext _) (by positivity)
  have hZ : 0 ≤ Z := (Real.exp_pos _).le
  have hgroup : ENNReal.ofReal X * ENNReal.ofReal (Y * Z) = ∏ v, activity v := by
    rw [← ENNReal.ofReal_mul hX, ← mul_assoc]
    let env (v : Fin (r+1)) := witnessMovingChartEnvelope D.cutoff Γm τ D.profile D.cutoff.d.1 q
      (c * Real.exp q) (S v) (coef v) (K v).det (fun b => ‖W b‖) (fun f => ‖B f‖)
    change ENNReal.ofReal ((X * Y) * Z) = _
    have hXY : X * Y = ∏ v, env v :=
      witnessMovingBudgets_product (T := T) D S y q c hc coef (fun v => (K v).det) (fun b => ‖W b‖) (fun f => ‖B f‖)
    rw [hXY]
    have hZ' : Z = ∏ v, Real.exp (2*s*(3*(support v).card)) := by
      rw [← Real.exp_sum]
      unfold Z
      congr 1
      simp only [Finset.mul_sum]
    rw [hZ', ← Finset.prod_mul_distrib]
    apply ENNReal.ofReal_prod_of_nonneg
    intro v _
    unfold env witnessMovingChartEnvelope firstNodeCompletedEnvelope
    positivity

  obtain ⟨A, E, hAE, hA, hE⟩ :=
    witnessMovingSelectedCovariance_gram_of_bareSymbol T D F z₀ hw
      a b P S hB hW hcharts y hy0 hy1 hy2 W B hrep
  have hy (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · simp [hy0]
    · exact hy1
    · exact hy2
  have hsupport v := torusFirstTrees_physicalPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
  let k := torusFirstTreesStencilEdge Γ (2*s) g
  have h := torusFirstTrees_selectedCumulant_sourceInput_le_of_budgets
    Γ S support (fun v => (hsupport v).1) (fun v => (hsupport v).2) (fun v => (P v).2.2.2)
    K C coef e hdet (fun x => A x.1) (fun x => E x.1) k (torusFirstTrees_stencilEdge_comm Γ _ g)
    out marks hmarks s hs ext hext (fun x z _ _ => hAE x.1 z.1)
    (fun x z hx hz => witnessMovingPhysicalPatch_stencil T D.cutoff.weights F z₀
      a b P S hB hW y hy (2*s) x z hx hz) hleg
  dsimp only at h
  have h' : (∑ U, ENNReal.ofReal (wt U)) ≤ ENNReal.ofReal X * (ENNReal.ofReal (Y * Z) * trees) := by
    simpa only [hA, hE, cost] using h
  rwa [← mul_assoc, hgroup] at h'

/-- The norms of the original torus spatial coefficients have the
positive support-tree majorant of any chosen selected charts. The
conclusion retains all marks in the spatial tree length. -/
theorem witnessMovingSiteTuple_le_of_bareSymbol
    {r d : ℕ} (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z₀).mu = kasteleynSymbol D.cutoff.weights)
    (P : Fin (r+1) → RGTorusPattern T) (ch : ∀ v, TorusFirstTreesInputChart (P v))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (coef : Fin (r+1) → ℂ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (hdet : ∀ v, coef v ≠ 0 → ((ch v).patchMatrix D.cutoff.weights y).det ≠ 0)
    :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let support v := rgTorusPatternSupport (P v)
    let q := 2*s + ε
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T) x z
    let input v := torusFirstTreesPhysicalSiteInput D y (c/Real.sqrt D.cutoff.d.1) (c*Real.sqrt D.cutoff.d.1)
      out (P v) (coef v)
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z₀ y) input)‖ *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    let H := WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))
    ∀ (W : HexCoord → H) (B : CorrectGramBlackForm → H),
      (∀ form b, witnessMovingCorrectedCovariance T y D.cutoff.weights (sourceFastSetup F z₀)
        form b = ⟪W b, B form⟫_ℂ) →
    let activity v := ENNReal.ofReal (witnessMovingChartEnvelope D.cutoff Γm τ D.profile D.cutoff.d.1 q (c * Real.exp q)
      (ch v).selected (coef v) ((ch v).patchMatrix D.cutoff.weights y).det
      (fun b => ‖W b‖) (fun f => ‖B f‖) *
      Real.exp (2*s*(3*(support v).card)))
    let bound := firstTreePatternTupleWeight support activity k id
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound := by
  intro Γ Γm τ support q k input wt H W B hrep activity bound
  let ST v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b (P v)
    (ch v).selected (ch v).black_range (ch v).white_range
  let e := torusFirstTreesPhysicalExternalVector ST D y (c/Real.sqrt D.cutoff.d.1)
    (c*Real.sqrt D.cutoff.d.1) out
  let wt' (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
    (gaussianCovarianceJointCumulant (witnessMovingPhysicalPatchCovariance ST F z₀ y)
      (fun v => coef v • firstTreePatchFullInput e v))‖ *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
  have he : wt = wt' := by
    funext U
    exact congrArg (· * Real.exp (s*torusFirstTreesQuotientTreeLength Γ Prod.fst
      (marks ∪ U.image out))) (witnessMovingSiteCumulant_norm_eq D F z₀ y (c/Real.sqrt D.cutoff.d.1)
        (c*Real.sqrt D.cutoff.d.1) out P ch coef U)
  rw [he]
  have h := witnessMovingPhysicalSupportBound_of_bareSymbol T D F z₀ hw (fun v => (ch v).a)
    (fun v => (ch v).b) P (fun v => (ch v).selected) (fun v => (ch v).black_range)
    (fun v => (ch v).white_range) (fun v => (ch v).patch_chart) y hy0 hy1 hy2 s ε c hs hε hc
    coef out marks hmarks hdet W B hrep
  let trees := ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge k (support (firstTreeLabelledParent F j)) (support j.succ)
  have hb : bound = (∏ v, activity v) * trees := by
    unfold bound firstTreePatternTupleWeight firstTreePatternUnrootedTerm trees
    rw [Finset.mul_sum]
    rfl
  rw [hb]
  exact h

end TiltedIsing.Impl.Transfer
end

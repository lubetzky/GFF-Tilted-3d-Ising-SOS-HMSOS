-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingStencilRow
public import TiltedIsing.Impl.Transfer.WitnessMovingTorusGram
import Mathlib.Tactic

/-! # Moving grid bounds with common planar constants -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Lozenge Dimers MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

/-- A common weighted planar mass controls the actual moving-grid covariance,
uniformly over the shape and unit twist (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem witnessMovingFastQuotient_weightedNorm_le_of_planar (F : DressedDispersionSourceFastFamily)
    (a M : ℝ) (ha : 0 < a)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖dressedSourceFastSpatialMatrixElement F z x‖))
    (hmass : firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement F z) ≤ M)
    (T : RGTorusShape) (y : Fin 3 → ℂ) :
    firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a
      (witnessMovingFastQuotient F z y) ≤ M := by
  let Γ := torusFirstStepModePeriodLattice T
  let τ := torusFirstStepOrientationCharacter y
  let f := dressedSourceFastSpatialMatrixElement F z
  let phase : AddChar Γ ℂ := (τ⁻¹).compAddMonoidHom Γ.subtype
  have hphase (γ : Γ) : ‖phase γ‖ = 1 := torusFirstStepOrientationCharacter_norm y (-γ.val)
  have heq (q : HexCoord ⧸ Γ) :
      ‖witnessMovingFastQuotient F z y q‖ = ‖infraredTwistedPeriodization Γ phase f q‖ := by
    let x := infraredTorusImageEquiv Γ (q,0)
    have hx : (x : HexCoord ⧸ Γ) = q := infraredTorusImageEquiv_quotient Γ q 0
    have h := witnessMovingFastQuotient_eq_localImageSum (T := T) F z y x
    change τ x * witnessMovingFastQuotient F z y (x : HexCoord ⧸ Γ) =
      firstStepTwistedImageSum Γ phase f x at h
    have himage : firstStepTwistedImageSum Γ phase f x =
        infraredTwistedPeriodization Γ phase f q := by
      change (∑' γ : Γ, (τ⁻¹) γ.val * f (x + γ.val)) = _
      rw [← infraredTorusImageCovariance_eq_image_sum Γ τ⁻¹]
      exact infraredTorusImageCovariance_lift Γ τ⁻¹ f q
    rw [hx,himage] at h
    have hτx : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y x
    simpa only [norm_mul, hτx, one_mul] using congrArg norm h
  unfold firstStepTorusWeightedNorm
  simp_rw [heq]
  exact (torusFirstStep_twistedKernel_weightedNorms Γ phase hphase a
    ha.le f hs).trans hmass

private theorem movingCompactGrid_gram (T : RGTorusShape) (y : Fin 3 → ℂ)
    (m : (ℝ × ℝ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ p ∈ momentumSquare, ‖m p‖ ≤ C) :
    ∃ A B : HexCoord → Lp ℂ 2 (witnessMovingGridMeasure T y),
      (∀ x b, witnessMovingGridCovariance T y m x b = ⟪A b, B x⟫_ℂ) ∧
      (∀ b, ‖A b‖ ≤ Real.sqrt C) ∧ (∀ x, ‖B x‖ ≤ Real.sqrt C) := by
  let v := (Fintype.card (WitnessMovingGridIndex T) : ℝ)⁻¹
  have hv : 0 ≤ v := by positivity
  obtain ⟨A, B, hinner, hA, hB⟩ := infraredDiscreteGram_bound
    (Finset.univ : Finset (WitnessMovingGridIndex T))
    (torusFirstStepActualModeMomentum y) v C hv m
    (fun η _ => hm _ (torusFirstStepActualModeMomentum_mem y η))
  have hmass : v * ((Finset.univ : Finset (WitnessMovingGridIndex T)).card : ℝ) = 1 := by
    simp only [v, Finset.card_univ]
    have hpos : 0 < (Fintype.card (WitnessMovingGridIndex T) : ℝ) := by positivity
    field_simp
  simp only [hmass, one_mul] at hA hB
  refine ⟨fun x => A (-torusFirstStepIntegerPoint x),
    fun x => B (-torusFirstStepIntegerPoint x), ?_, ?_, ?_⟩
  · intro x b
    have h := hinner (-torusFirstStepIntegerPoint b) (-torusFirstStepIntegerPoint x)
    have hcoord : -torusFirstStepIntegerPoint b - -torusFirstStepIntegerPoint x =
        torusFirstStepIntegerPoint x - torusFirstStepIntegerPoint b := by
      ext <;> simp [torusFirstStepIntegerPoint] <;> ring
    rw [hcoord] at h
    refine Eq.trans ?_ h
    unfold witnessMovingGridCovariance
    congr 1
    apply Finset.sum_congr rfl
    intro η _
    simp only [correctGramCharacter, momentumPairing, torusFirstStepIntegerPoint,
      Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  · exact fun x => (Real.le_sqrt (norm_nonneg _) hC).mpr (hA _)
  · exact fun x => (Real.le_sqrt (norm_nonneg _) hC).mpr (hB _)

/-- The finite-grid Gram tradeoff uses a common pointwise bound on the multiplier. -/
theorem witnessMovingTorus_correctGram_of_symbol (F : DressedDispersionSourceFastFamily)
    (M : ℝ) (hM : 0 < M)
    (hm : ∀ z p, p ∈ momentumSquare →
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) p‖ ≤ M) :
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (T : RGTorusShape) (y : Fin 3 → ℂ) (w : LiquidHoneycombWeights)
        (u : ℝ), 0 < u →
        ∃ (W : HexCoord → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) ×
            Lp ℂ 2 (witnessMovingGridMeasure T y)))
          (B : CorrectGramBlackForm → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) ×
            Lp ℂ 2 (witnessMovingGridMeasure T y))),
          (∀ form b, witnessMovingCorrectedCovariance T y w (sourceFastSetup F z) form b =
            ⟪W b, B form⟫_ℂ) ∧
          (∀ b, ‖W b‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
          (∀ form, ‖B form‖ ≤ correctGramBlackBound (3 * M) u form) := by
  intro z T y w u hu
  let P := sourceFastSetup F z
  obtain ⟨A, O₀, hinner, hA, hO₀⟩ := movingCompactGrid_gram T y
    (movingFastCovarianceSymbol P) hM.le (hm z)
  obtain ⟨δ, I₀, hinterior, hδ, hI⟩ := movingCompactGrid_gram T y
    (fun p => 1 - (physicalDispersionCutoff P p : ℂ)) zero_le_one
    (fun p _ => firstStepFamilyMoving_interiorBound F z p)
  obtain ⟨W, O, I, hOrd, hInt, hW, hIn, hOrdNorm⟩ :=
    correctGram_directSum_tradeoff δ I₀ A O₀ M hM u hu
      (fun b => by simpa using hδ b) (fun x => by simpa using hI x) hA hO₀
  let B : CorrectGramBlackForm → _ := fun form =>
    match form with
    | .ordinary x => O x
    | .interior x => I x
    | .restricted x s => ∑ r ∈ s,
        (fatPatternSymbolWeight w r : ℂ) • O (fatPatternSymbolNeighbor x r)
    | .combination x c _ => ∑ r, c r • O (x r)
  refine ⟨W, B, ?_, hW, ?_⟩
  · intro form b
    cases form with
    | ordinary x => exact (hinner x b).trans (hOrd x b).symm
    | interior x => exact (hinterior x b).trans (hInt x b).symm
    | restricted x s =>
        simp only [witnessMovingCorrectedCovariance, B, inner_sum, inner_smul_right]
        exact Finset.sum_congr rfl fun r _ => by rw [hOrd, hinner]
    | combination x c hc =>
        simp only [witnessMovingCorrectedCovariance, B, inner_sum, inner_smul_right]
        exact Finset.sum_congr rfl fun r _ => by rw [hOrd, hinner]
  · intro form
    have hpos := div_pos hM hu
    cases form with
    | ordinary x =>
        change ‖O x‖ ≤ 3 * M / u
        exact (hOrdNorm x).trans (by rw [mul_div_assoc]; linarith)
    | interior x => exact hIn x
    | restricted x s =>
        change ‖∑ r ∈ s, (fatPatternSymbolWeight w r : ℂ) • O (fatPatternSymbolNeighbor x r)‖
          ≤ 3 * M / u
        calc
          _ ≤ ∑ r ∈ s, ‖(fatPatternSymbolWeight w r : ℂ) • O (fatPatternSymbolNeighbor x r)‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _r ∈ s, M / u := by
            apply Finset.sum_le_sum
            intro r _
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (fatPatternSymbolWeight_bounds w r).1]
            exact (mul_le_mul_of_nonneg_right (fatPatternSymbolWeight_bounds w r).2
              (norm_nonneg _)).trans (by simpa using hOrdNorm (fatPatternSymbolNeighbor x r))
          _ ≤ 3 * M / u := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
            have hs : s.card ≤ 3 := by simpa using s.card_le_univ
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hpos.le
    | combination x c hc =>
        change ‖∑ r, c r • O (x r)‖ ≤ 3 * M / u
        calc
          _ ≤ ∑ r, ‖c r • O (x r)‖ := norm_sum_le _ _
          _ ≤ ∑ _r : Fin 3, M / u := by
            apply Finset.sum_le_sum
            intro r _
            rw [norm_smul]
            exact (mul_le_mul_of_nonneg_right (hc r) (norm_nonneg _)).trans
              (by simpa using hOrdNorm (x r))
          _ = _ := by simp; ring

/-- The physical contraction stencil uses the same weighted bound on the mode quotient. -/
theorem witnessMovingStencilRow_le_of_weightedNorm (F : DressedDispersionSourceFastFamily)
    (a M : ℝ) (_ha : 0 < a) (_hM : 0 < M)
    (hweighted : ∀ z (T : RGTorusShape) y,
      firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a
        (witnessMovingFastQuotient F z y) ≤ M) :
      ∀ (s : ℝ), 0 ≤ s → 2 * s ≤ a →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (T : RGTorusShape) (y : Fin 3 → ℂ) (x : QuotientHexVertex (rgPeriodLattice T.basis)),
        (∑' q, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
          (witnessMovingFastQuotient F z y ∘ torusFirstStepModeQuotientEquiv T) x q) ≤
          ENNReal.ofReal (24 * Real.exp (a * Real.sqrt 2) * M) := by
  intro s hs hsa z T y x
  let Γ := rgPeriodLattice T.basis
  let g := witnessMovingFastQuotient F z y ∘ torusFirstStepModeQuotientEquiv T
  let e := torusFirstStepModeQuotientEquiv T
  let Γ' := torusFirstStepModePeriodLattice T
  let k := witnessMovingFastQuotient (T := T) F z y
  have hnorm : firstStepTorusWeightedNorm Γ a g =
      firstStepTorusWeightedNorm Γ' a k := by
    unfold firstStepTorusWeightedNorm
    rw [← e.toEquiv.sum_comp
      (fun q => Real.exp (a * Real.sqrt (infraredTorusDistance Γ' q)) * ‖k q‖)]
    apply Finset.sum_congr rfl
    intro q _
    change Real.exp (a * Real.sqrt (infraredTorusDistance Γ q)) * ‖k (e q)‖ =
      Real.exp (a * Real.sqrt (infraredTorusDistance Γ' (e q))) * ‖k (e q)‖
    rw [torusFirstStep_modeDistance_eq T q]
  have hM' : firstStepTorusWeightedNorm Γ a g ≤ M :=
    hnorm.trans_le (hweighted z T y)
  have hM'' : firstStepTorusWeightedNorm Γ (2 * s) g ≤ M := by
    apply le_trans _ hM'
    unfold firstStepTorusWeightedNorm
    apply Finset.sum_le_sum
    intro q _
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsa (Real.sqrt_nonneg _))) (norm_nonneg _)
  rw [ENNReal.tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (torusFirstTrees_stencilEdge_row_le Γ (2 * s) (by positivity) g x) bot_le).trans
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_ofNat (n := 12),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ firstStepTorusWeightedNorm Γ (2 * s) g := by
    unfold firstStepTorusWeightedNorm
    exact Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ = 24 * (Real.exp (2 * s * Real.sqrt 2) * firstStepTorusWeightedNorm Γ (2 * s) g) := by ring
    _ ≤ 24 * (Real.exp (a * Real.sqrt 2) * M) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsa (Real.sqrt_nonneg _)))
        hM'' hn (Real.exp_nonneg _)
    _ = _ := by ring

end TiltedIsing.Impl.Transfer
end

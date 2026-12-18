-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingTorusFourier
public import TiltedIsing.Impl.RG.TorusFirstTreesFatGridGram
import Mathlib.Tactic

/-! # Finite-grid corrected Gram vectors at the matched witness cutoff -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Classical Dimers Lozenge MeasureTheory RG
open scoped BigOperators InnerProductSpace

/-- The character indices of the actual moving first-step Berezin grid. -/
abbrev WitnessMovingGridIndex (T : RGTorusShape) :=
  AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ

/-- The normalized counting measure on the signed momenta of the matched split. -/
noncomputable def witnessMovingGridMeasure (T : RGTorusShape) (y : Fin 3 → ℂ) :
    Measure (ℝ × ℝ) :=
  infraredDiscreteMomentumMeasure (Finset.univ : Finset (WitnessMovingGridIndex T))
    (torusFirstStepActualModeMomentum y) (Fintype.card (WitnessMovingGridIndex T) : ℝ)⁻¹

/-- The twisted plane-wave covariance of a multiplier on the matched Berezin grid. -/
noncomputable def witnessMovingGridCovariance (T : RGTorusShape) (y : Fin 3 → ℂ)
    (m : (ℝ × ℝ) → ℂ) (x b : HexCoord) : ℂ :=
  (((Fintype.card (WitnessMovingGridIndex T) : ℝ)⁻¹ : ℝ) : ℂ) *
    ∑ η : WitnessMovingGridIndex T,
      let p := torusFirstStepActualModeMomentum y η
      m p * correctGramCharacter (x - b) p

private theorem witnessMovingGrid_gram (T : RGTorusShape) (y : Fin 3 → ℂ)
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

/-- In local lift coordinates the ordinary Gram covariance is the actual sampled
fast kernel with its physical character phase. -/
theorem witnessMovingGridCovariance_eq_fastQuotient (T : RGTorusShape) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (x b : HexCoord) :
    witnessMovingGridCovariance T y (movingFastCovarianceSymbol (sourceFastSetup F z)) x b =
      torusFirstStepOrientationCharacter y (x - b) *
        witnessMovingFastQuotient (T := T) F z y
          ((x - b : HexCoord) : HexCoord ⧸ torusFirstStepModePeriodLattice T) := by
  let I := torusFirstStepCharacterModeIndex T
  let m := movingFastCovarianceSymbol (sourceFastSetup F z)
  let Γ := torusFirstStepModePeriodLattice T
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hcard : Fintype.card (WitnessMovingGridIndex T) = n := (Fintype.card_congr I).trans (Fintype.card_fin n)
  unfold witnessMovingGridCovariance witnessMovingFastQuotient
  rw [hcard, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [mul_left_comm (torusFirstStepOrientationCharacter y (x - b)),
    ← I.sum_comp (fun i =>
      m (torusFirstStepActualModeMomentum y (I.symm i)) *
        I.symm i (-((x - b : HexCoord) : HexCoord ⧸ Γ)))]
  change (n : ℂ)⁻¹ * _ = (n : ℂ)⁻¹ * (_ * _)
  rw [Finset.mul_sum (a := torusFirstStepOrientationCharacter y (x - b))]
  congr 1
  apply Finset.sum_congr rfl
  intro η _
  rw [Equiv.symm_apply_apply]
  change m _ * correctGramCharacter (x - b) _ = _
  rw [show correctGramCharacter (x - b) (torusFirstStepActualModeMomentum y η) =
      Complex.exp (Complex.I *
        (momentumPairing (torusFirstStepActualModeMomentum y η) ((x - b).1, (x - b).2) : ℂ)) by rfl,
    torusFirstStep_actualMode_planeWave]
  ring

/-- The physical white–black pair uses the reflected mode coordinates and
one unit phase at each lift. This is the covariance entry for the patch
comparison at the matched split. -/
theorem witnessMovingGridCovariance_eq_physicalPair
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (b w : HexCoord) :
    let R := torusFirstStepModeCoordinates
    let τ := torusFirstStepOrientationCharacter y
    witnessMovingGridCovariance T y (movingFastCovarianceSymbol (sourceFastSetup F z))
        (R (-b)) (R (-w)) =
      (τ (R w) * (τ (R b))⁻¹) *
        witnessMovingFastQuotient F z y
          (torusFirstStepModeQuotientEquiv T
            ((w - b : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) := by
  intro R τ
  have he : R (-b) - R (-w) = R (w - b) := by
    rw [map_sub, map_neg, map_neg, neg_sub_neg]
  have hphase : τ (R (w - b)) = τ (R w) * (τ (R b))⁻¹ := by
    rw [map_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  rw [witnessMovingGridCovariance_eq_fastQuotient, he, show
      torusFirstStepOrientationCharacter y (R (w - b)) = τ (R w) * (τ (R b))⁻¹ from hphase,
    torusFirstStepModeQuotientEquiv_mk]

/-- Corrected covariance at the matched split, using the original Kasteleyn
weights in the two partial stencils and the matched interior multiplier. -/
noncomputable def witnessMovingCorrectedCovariance
    (T : RGTorusShape) (y : Fin 3 → ℂ) (w : LiquidHoneycombWeights)
    (P : PhysicalDispersionSetup) (form : CorrectGramBlackForm) (b : HexCoord) : ℂ :=
  let fast := witnessMovingGridCovariance T y (movingFastCovarianceSymbol P)
  match form with
  | .ordinary x => fast x b
  | .interior x =>
      witnessMovingGridCovariance T y (fun p => 1 - (physicalDispersionCutoff P p : ℂ)) x b
  | .restricted x s => ∑ r ∈ s, (fatPatternSymbolWeight w r : ℂ) *
      fast (fatPatternSymbolNeighbor x r) b
  | .combination x c _ => ∑ r, c r * fast (x r) b

/-- The full black stencil uses the original symbol and gives the interior
multiplier, including modes at bare zeros (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem witnessMovingGrid_fullStencil_eq_interior_of_bareSymbol
    (T : RGTorusShape) (y : Fin 3 → ℂ) (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z).mu = kasteleynSymbol w) (x b : HexCoord) :
    (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      witnessMovingCorrectedCovariance T y w (sourceFastSetup F z)
        (.ordinary (fatPatternSymbolNeighbor x r)) b) =
      witnessMovingCorrectedCovariance T y w (sourceFastSetup F z) (.interior x) b := by
  let P := sourceFastSetup F z
  let m := movingFastCovarianceSymbol P
  let shift : Fin 3 → HexCoord := ![(0, 0), (1, 0), (0, 1)]
  let p := torusFirstStepActualModeMomentum y (T := T)
  let V : ℂ := (((Fintype.card (WitnessMovingGridIndex T) : ℝ)⁻¹ : ℝ) : ℂ)
  have hdiff (r : Fin 3) :
      fatPatternSymbolNeighbor x r - b = (x - b) + shift r := by
    fin_cases r <;> simp [fatPatternSymbolNeighbor, shift] <;> abel
  let term (r : Fin 3) (η : WitnessMovingGridIndex T) :=
    (fatPatternSymbolWeight w r : ℂ) *
      (m (p η) * (correctGramCharacter (x - b) (p η) * correctGramCharacter (shift r) (p η)))
  have hrow (r : Fin 3) :
      (fatPatternSymbolWeight w r : ℂ) *
        witnessMovingCorrectedCovariance T y w P (.ordinary (fatPatternSymbolNeighbor x r)) b =
      V * ∑ η, term r η := by
    change (fatPatternSymbolWeight w r : ℂ) *
      (V * ∑ η, m (p η) * correctGramCharacter (fatPatternSymbolNeighbor x r - b) (p η)) = _
    simp_rw [hdiff, selectedPatchCharacter_add]
    rw [mul_left_comm, Finset.mul_sum]
  change (∑ r : Fin 3, _ * witnessMovingCorrectedCovariance T y w P
    (.ordinary (fatPatternSymbolNeighbor x r)) b) =
    V * ∑ η, (1 - (physicalDispersionCutoff P (p η) : ℂ)) * correctGramCharacter (x - b) (p η)
  simp_rw [hrow]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro η _
  have hm := movingFirstIntegration_fastCovariance_fullMultiplierIdentity F z (p η)
  change P.mu (p η) * m (p η) = _ at hm
  rw [show P.mu = kasteleynSymbol w from hw] at hm
  calc
    _ = (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) * correctGramCharacter (shift r) (p η)) *
        m (p η) * correctGramCharacter (x - b) (p η) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      unfold term
      ring
    _ = _ := by rw [selectedPatchCharacter_symbol w (p η), hm]

/-- The direct-sum Gram vectors on the actual matched grid. The constant is
chosen before the moving member, torus, character and Gram tradeoff. -/
theorem witnessMovingTorus_correctGram (F : DressedDispersionSourceFastFamily) :
    ∃ C : ℝ, 0 < C ∧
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
          (∀ form, ‖B form‖ ≤ correctGramBlackBound C u form) := by
  obtain ⟨Cfast, hCfast, hfast⟩ := F.movingFastCovariance_uniformBound
  let C₀ := Cfast + 1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro z T y w u hu
  let P := sourceFastSetup F z
  obtain ⟨A, O₀, hinner, hA, hO₀⟩ := witnessMovingGrid_gram T y
    (movingFastCovarianceSymbol P) hC₀.le (fun p hp =>
      (hfast z p (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hp)).trans
        (by dsimp [C₀]; linarith))
  obtain ⟨δ, I₀, hinterior, hδ, hI⟩ := witnessMovingGrid_gram T y
    (fun p => 1 - (physicalDispersionCutoff P p : ℂ)) zero_le_one
    (fun p _ => firstStepFamilyMoving_interiorBound F z p)
  obtain ⟨W, O, I, hOrd, hInt, hW, hIn, hOrdNorm⟩ :=
    correctGram_directSum_tradeoff δ I₀ A O₀ C₀ hC₀ u hu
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
    have hpos := div_pos hC₀ hu
    cases form with
    | ordinary x =>
        change ‖O x‖ ≤ 3 * C₀ / u
        exact (hOrdNorm x).trans (by rw [mul_div_assoc]; linarith)
    | interior x => exact hIn x
    | restricted x s =>
        change ‖∑ r ∈ s, (fatPatternSymbolWeight w r : ℂ) • O (fatPatternSymbolNeighbor x r)‖
          ≤ 3 * C₀ / u
        calc
          _ ≤ ∑ r ∈ s, ‖(fatPatternSymbolWeight w r : ℂ) • O (fatPatternSymbolNeighbor x r)‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _r ∈ s, C₀ / u := by
            apply Finset.sum_le_sum
            intro r _
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (fatPatternSymbolWeight_bounds w r).1]
            exact (mul_le_mul_of_nonneg_right (fatPatternSymbolWeight_bounds w r).2
              (norm_nonneg _)).trans (by simpa using hOrdNorm (fatPatternSymbolNeighbor x r))
          _ ≤ 3 * C₀ / u := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
            have hs : s.card ≤ 3 := by simpa using s.card_le_univ
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hpos.le
    | combination x c hc =>
        change ‖∑ r, c r • O (x r)‖ ≤ 3 * C₀ / u
        calc
          _ ≤ ∑ r, ‖c r • O (x r)‖ := norm_sum_le _ _
          _ ≤ ∑ _r : Fin 3, C₀ / u := by
            apply Finset.sum_le_sum
            intro r _
            rw [norm_smul]
            exact (mul_le_mul_of_nonneg_right (hc r) (norm_nonneg _)).trans
              (by simpa using hOrdNorm (x r))
          _ = _ := by simp; ring

end TiltedIsing.Impl.Transfer

end

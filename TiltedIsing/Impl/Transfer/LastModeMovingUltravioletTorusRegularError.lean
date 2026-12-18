-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularTuples
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusExceptionalRate
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusWeightedCompact

/-! # The exceptional error in the actual moving torus logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_movingTorusRegularError_of_exceptionalMass

    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} (hT : T ∈ D.tori)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (cut : TorusFirstStepCutoff) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (B b η s : ℝ) :
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let X (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern p)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p *
          torusFirstTreesInputSourceFactor (fun _ => 0) p)
    let coeffMass (i : I) := ∑ U : Finset (Fin (2 * d)), if U.Nonempty then
      ENNReal.ofReal (‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
          (fun j => X (i.2 j)))‖ * Real.exp ((s / 2) *
          Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
            (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))) else 0
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞)⁻¹ *
      (∑' i : I, if torusFirstStepImageTorusLarge T a i then
        coeffMass i / ((i.1 + 1).factorial : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ))))) →
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y c out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    let weight (U : Finset (Fin (2 * d))) := Real.exp ((s / 2) *
      Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y c out →
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞)⁻¹ *
      (∑ U : Finset (Fin (2 * d)), if 2 ≤ U.card then ENNReal.ofReal (weight U *
        ‖(monomialBasis d).coord U (∑' k, log k) - regular U‖) else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
  intro a I₀ X₀ coeffMass hbound log G X regular weight hlog htuple
  let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
  let large := torusFirstStepImageTorusLarge T a
  let coeff (i : I) (U : Finset (Fin (2 * d))) :=
    (monomialBasis d).coord U
      (gaussianCovarianceJointCumulant G (fun j => X (torusFirstTreesInputPattern (i.2 j))))
  let exceptional U := ∑' i : I, if large i then coeff i U / ((i.1 + 1).factorial : ℂ) else 0
  have hsplit (U : Finset (Fin (2 * d))) :
      ‖(monomialBasis d).coord U (∑' k, log k) - regular U‖ = ‖exceptional U‖ := by
    rw [show (monomialBasis d).coord U (∑' k, log k) = regular U + exceptional U by
      simpa only [regular, exceptional, coeff, X, log, G, large, a, torusFirstTreesInputPattern] using
        S.ultravioletCoordinate_eq_regular_add_exceptional_of_summable β ξ hT cut c out hlog htuple U,
      add_sub_cancel_left]
  let mass (i : I) (U : Finset (Fin (2 * d))) :=
    if large i then
      (if U.Nonempty then ENNReal.ofReal (‖coeff i U‖ * weight U) else 0) /
        ((i.1 + 1).factorial : ℝ≥0∞)
    else 0
  have hpoint (U : Finset (Fin (2 * d))) :
      (if 2 ≤ U.card then ENNReal.ofReal (weight U * ‖exceptional U‖) else 0) ≤ ∑' i, mass i U := by
    by_cases hU : 2 ≤ U.card
    · have hn : U.Nonempty := Finset.card_pos.mp (by omega)
      rw [ite_eq_left hU, ENNReal.ofReal_mul (Real.exp_nonneg _), ofReal_norm]
      refine (mul_le_mul_of_nonneg_left enorm_tsum_le_tsum_enorm bot_le).trans_eq ?_
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro i
      by_cases hi : large i
      · dsimp only [mass]
        rw [ite_eq_left hi, ite_eq_left hn]
        simp only [ite_eq_left hi, ← ofReal_norm, norm_div, Complex.norm_natCast]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        change ENNReal.ofReal (weight U * (‖coeff i U‖ / ((i.1 + 1).factorial : ℝ))) = _
        rw [← mul_div_assoc, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
          mul_comm (weight U)]
      · simp [mass, hi]
    · rw [ite_eq_right hU]
      exact bot_le
  simp only [hsplit]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun U _ => hpoint U)) bot_le).trans ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine le_trans (le_of_eq ?_) hbound
  congr 1
  apply tsum_congr
  intro i
  by_cases hi : large i
  · have he : torusFirstStepImageTorusLarge T a i := hi
    simp only [mass, ite_eq_left hi, ite_eq_left he, div_eq_mul_inv, ← Finset.sum_mul]
    apply congrArg (fun z : ℝ≥0∞ => z * ((i.1 + 1).factorial : ℝ≥0∞)⁻¹)
    apply Finset.sum_congr rfl
    intro U _
    by_cases hU : U.Nonempty
    · simp only [ite_eq_left hU]
      apply congrArg ENNReal.ofReal
      apply congrArg (fun t : ℂ => ‖t‖ * weight U)
      unfold coeff
      apply congrArg ((monomialBasis d).coord U)
      apply congrArg (gaussianCovarianceJointCumulant G)
      funext j
      generalize i.2 j = t
      cases t with
      | inl P =>
        dsimp only [X₀]
        rw [torusFirstTreesPhysicalSiteInput_eq_smul]
        simp only [torusFirstTreesInputPattern, X, witnessPatternInput, witnessOrdinaryCoef,
          torusFirstTreesInputBaseScalar,
          torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, Complex.exp_zero,
          Finset.prod_const_one, mul_one, div_eq_mul_inv]
      | inr e => exact (Finset.notMem_empty e.val e.property).elim
    · rw [ite_eq_right hU, ite_eq_right hU]
  · simp [mass, hi, large]

set_option backward.isDefEq.respectTransparency false in
/-- The positive-degree coordinates of the connected moving logarithm
are approximated by their regular torus tuple series with the same
volume-normalized diameter-weighted error as the exceptional tuple
bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingTorusRegularError_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ dmax > 0, witnessMovingFatCutoffCap (freeDimerPressure w) c ≤ dmax ∧
    ∀ (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = w → cut.profile = firstParametersProfile →
      cut.cutoff.d.1 ≤ dmax → ∀ (F : DressedDispersionSourceFastFamily),
    ∃ (B b η s : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < s ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (S : LastModeMovingCoordinates T y), S.family = F →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT w y P • witnessPatternInput cut y c out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    let weight (U : Finset (Fin (2 * d))) := Real.exp ((s / 2) *
      Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y c out →
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞)⁻¹ *
      (∑ U : Finset (Fin (2 * d)), if 2 ≤ U.card then ENNReal.ofReal (weight U *
        ‖(monomialBasis d).coord U (∑' k, log k) - regular U‖) else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
  obtain ⟨dmax, hdmax, hcap, hbound⟩ :=
    lastMode_movingTorusExceptionalWeightedMass_of_externalInputs D hexistence hparity w c hc
  refine ⟨dmax, hdmax, hcap, ?_⟩
  intro cut hw hprofile hcut F
  obtain ⟨B, b, η, s, hB, hb, hη, hs, hbound⟩ := hbound cut hw hprofile hcut F
  refine ⟨B, b, η, s, hB, hb, hη, hs, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ
  obtain ⟨N, hbound⟩ := hbound hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hN y hy₀ hy₁ hy₂ S hSF hbare d out a log G X regular weight hlog htuple
  have hmass := hbound ξ hξ T hT hN y hy₀ hy₁ hy₂ S hSF hbare a out
  rw [← hw] at hmass
  dsimp only [regular, X]
  rw [← hw]
  exact lastMode_movingTorusRegularError_of_exceptionalMass hT S cut c out B b η s hmass hlog htuple

set_option backward.isDefEq.respectTransparency false in
/-- The exceptional ultraviolet log error has one temperature
threshold and torus-size cutoff over all indexed physical cutoff witnesses. -/
theorem lastMode_movingTorusRegularError_uniform_of_cutoffInterval
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} (K : Set NormalizedLiquidWeight) (weightOf : ι → K)
    (family : ι → DressedDispersionSourceFastFamily)
    (cutOf : ι → TorusFirstStepCutoff) (lo hi c : ℝ) (hlo : 0 < lo) (hc : 0 ≤ c)
    (hcut : ∀ w, (cutOf w).cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ lo ≤ (cutOf w).cutoff.d.val ∧
      (cutOf w).cutoff.d.val ≤ hi)
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (hmargin : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt hi ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass) :
    ∃ (B b η s : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < s ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : ι) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      let cut := cutOf w
      ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y c out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    let weight (U : Finset (Fin (2 * d))) := Real.exp ((s / 2) *
      Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y c out →
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞)⁻¹ *
      (∑ U : Finset (Fin (2 * d)), if 2 ≤ U.card then ENNReal.ofReal (weight U *
        ‖(monomialBasis d).coord U (∑' k, log k) - regular U‖) else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
  obtain ⟨B, rate, η, s, hB, hrate, hη, hs, hbound⟩ :=
    lastMode_movingTorusExceptionalWeightedMass_uniform_of_cutoffInterval D hexistence hparity
      K weightOf family cutOf lo hi c hlo hc hcut p M b hp hM hb hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
  refine ⟨B, rate, η, s, hB, hrate, hη, hs, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ
  obtain ⟨N, hbound⟩ := hbound hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hN w y hy₀ hy₁ hy₂ cut S hSF hbare d' out a log G X regular weight hlog htuple
  have hmass := hbound ξ hξ T hT hN w y hy₀ hy₁ hy₂ S hSF hbare a out
  rw [← (hcut w).1] at hmass
  exact lastMode_movingTorusRegularError_of_exceptionalMass hT S cut c out B rate η s hmass hlog htuple

/-- The exceptional ultraviolet log error has one temperature
threshold and torus-size cutoff across the chosen weight family. -/
theorem lastMode_movingTorusRegularError_uniform_of_compactCharts
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (d c : ℝ) (hd : 0 < d) (hc : 0 ≤ c)
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = d)
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (hmargin : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt d ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass) :
    ∃ (B b η s : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < s ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : K) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      let cut := cutOf w
      ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y c out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    let weight (U : Finset (Fin (2 * d))) := Real.exp ((s / 2) *
      Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y c out →
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞)⁻¹ *
      (∑ U : Finset (Fin (2 * d)), if 2 ≤ U.card then ENNReal.ofReal (weight U *
        ‖(monomialBasis d).coord U (∑' k, log k) - regular U‖) else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
  exact lastMode_movingTorusRegularError_uniform_of_cutoffInterval D hexistence hparity K id
    family cutOf d d c hd hc
    (fun w => ⟨(hcut w).1, (hcut w).2.1, (hcut w).2.2.ge, (hcut w).2.2.le⟩)
    p M b hp hM hb hpress hexterior hmargin
    Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow

end TiltedIsing.Impl.Transfer

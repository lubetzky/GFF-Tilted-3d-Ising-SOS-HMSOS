-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import TiltedIsing.Impl.Transfer.WitnessMovingInsertionLastMode
import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalInputSign

/-! # The sourced ultraviolet input in the moving spatial frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

/-- The signed spatial input of the moving first integration at finite source.
The free labels are precisely the projected source edges. Interacting labels
retain the exponential of the sum of the projected sources on their pattern
(Theorem 5.15 [`thm:torus-first-step`]; §5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] noncomputable def lastModeSampledSourceSpatialInput
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) {n : ℕ}
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) :
    GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) n :=
  ∑ p : TorusFirstTreesInput T F,
    torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.val)
      (c * Real.sqrt cut.cutoff.d.val) out (torusFirstTreesInputPattern p)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        (torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p *
          torusFirstTreesInputSourceFactor A p))

set_option backward.isDefEq.respectTransparency false in
/-- The rooted spatial source input reduces at zero to the interaction of
the framed normalization, even if the projected source set is nonempty. -/
theorem lastModeSampledSourceSpatialInput_zero
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) {n : ℕ}
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (F : Finset (RGTorusEdgeOrbit T)) :
    lastModeSampledSourceSpatialInput D β ξ hT cut y c out F 0 =
      witnessSpatialInteraction D β ξ hT cut y c out := by
  simp [lastModeSampledSourceSpatialInput, witnessSpatialInteraction, TorusFirstTreesInput,
    Fintype.sum_sum_type, torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar,
    torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, torusFirstTreesPhysicalSiteInput]

set_option backward.isDefEq.respectTransparency false in
/-- The signed source input in the matched spatial frame agrees with the
literal first-step insertion after the fast and slow field substitutions.
The identity retains the orientation of each free edge and includes the
source factors on the interacting patterns (Theorem 5.15 [`thm:torus-first-step`]). -/
theorem lastModeSampledSourceSpatialInput_map_of_plateau
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {n k : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hplateau : ∀ j, torusFirstStepActualExternalSymbol cut y 0
      ((torusFirstStepCharacterModeIndex T).symm (slow j)) = 1)
    (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (hA : ∀ e ∉ F, A e = 0) :
    ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y (c / Real.sqrt cut.cutoff.d.val)
        (c * Real.sqrt cut.cutoff.d.val) slow out)
        (lastModeSampledSourceSpatialInput D β ξ hT cut y c out F A) =
      ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y slow)
        (torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y A) := by
  let rB := c / Real.sqrt cut.cutoff.d.val
  let rW := c * Real.sqrt cut.cutoff.d.val
  let J := witnessSpatialFastSlowEmbeddingMap y rB rW slow out
  let H := witnessSiteFastSlowEmbeddingMap T y slow
  let base := torusFirstTreesInputBaseScalar (F := F) D β ξ hT cut.cutoff.weights y
  let bare (P : RGTorusPattern T) :=
    (P.val.toList.map fun e => pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
      ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)).prod
  have hd := (Real.sqrt_pos.mpr cut.cutoff.d.property).ne'
  have hb i := (witnessSpatial_siteVector_map_toEmbedding_of_plateau cut y rB rW
    (div_ne_zero hc hd) (mul_ne_zero hc hd) out slow hplateau i).1
  have hw i := (witnessSpatial_siteVector_map_toEmbedding_of_plateau cut y rB rW
    (div_ne_zero hc hd) (mul_ne_zero hc hd) out slow hplateau i).2
  have hterm (p : TorusFirstTreesInput T F) :
      ExteriorAlgebra.map J (torusFirstTreesPhysicalSiteInput cut y rB rW out
        (torusFirstTreesInputPattern p)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          (base p * torusFirstTreesInputSourceFactor A p))) =
      ExteriorAlgebra.map H
        ((base p * torusFirstTreesInputSourceFactor A p) • bare (torusFirstTreesInputPattern p)) := by
    rw [torusFirstTrees_signedSiteInput_map cut y rB rW out (torusFirstTreesInputPattern p)
      (base p * torusFirstTreesInputSourceFactor A p) J (H ∘ blackVector) (H ∘ whiteVector) hb hw]
    unfold bare
    rw [map_smul, map_list_prod]
    simp only [List.map_map, Function.comp_def, map_mul, pair, psiB, psiW, ExteriorAlgebra.map_apply_ι]
    rfl
  change ExteriorAlgebra.map J (lastModeSampledSourceSpatialInput D β ξ hT cut y c out F A) =
    ExteriorAlgebra.map H _
  unfold lastModeSampledSourceSpatialInput
  rw [map_sum]
  change (∑ p, ExteriorAlgebra.map J (torusFirstTreesPhysicalSiteInput cut y rB rW out
    (torusFirstTreesInputPattern p) (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      (base p * torusFirstTreesInputSourceFactor A p)))) = _
  simp_rw [hterm]
  rw [← map_sum]
  apply congrArg (ExteriorAlgebra.map H)
  rw [Fintype.sum_sum_type]
  have hPat : (∑ P : RGTorusPattern T,
      (base (.inl P) * torusFirstTreesInputSourceFactor (F := F) A (.inl P)) • bare P) =
      rgBerezinPatternPotential D β ξ T hT cut.cutoff.weights y A := by
    unfold rgBerezinPatternPotential
    apply Finset.sum_congr rfl
    intro P _
    rw [rgBerezinEdgeTermList_factor]
    simp only [base, torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor,
      rgTorusLabelledCoefficient, rgTorusPatternSourceMultiplier, smul_smul, bare]
    rw [Finset.prod_map_toList, Finset.prod_mul_distrib, mul_assoc]
  have hFree : (∑ e : F,
      (base (.inr e) * torusFirstTreesInputSourceFactor A (.inr e)) •
        bare (torusFirstTreesFreeSourcePattern e.val)) =
      rgBerezinFreeSource T cut.cutoff.weights y A -
        rgBerezinFreeSource T cut.cutoff.weights y (fun _ => 0) := by
    rw [rgBerezinFreeSource_sub_zero]
    let term (e : RGTorusEdgeOrbit T) :=
      (rgBerezinEdgeCoefficient T cut.cutoff.weights y e * (Complex.exp (A e) - 1)) •
        pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
          ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)
    have hrestrict : ∑ e ∈ F, term e = ∑ e, term e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      simp [term, hA e he]
    change _ = ∑ e, term e
    rw [← hrestrict, ← Finset.sum_attach F]
    apply Finset.sum_congr rfl
    intro e _
    simp [base, torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor, bare,
      torusFirstTreesFreeSourcePattern, term]
  simp only [torusFirstTreesInputPattern]
  rw [hPat, hFree, torusFirstStepRGInsertion]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- The actual sourced moving first polynomial is the image of the signed
spatial Gaussian expectation. The covariance and retained map are those of
the same stop at every source value (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.firstPolynomial_eq_sourceSpatial_of_plateau
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (E : Finset FirstSourceEdge) (A : CoefficientRgFiniteSource E)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {n : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k = 1) :
    let slow := witnessMovingRetainedEmbedding T y (sourceFastSetup S.family S.member)
    let F := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let V := lastModeSampledSourceSpatialInput D β ξ hT cut y c out F
      (torusFirstStepProjectSources T E A)
    S.firstPolynomial D β ξ hT cut.cutoff.weights E A =
      ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y (c / Real.sqrt cut.cutoff.d.val)
        (c * Real.sqrt cut.cutoff.d.val) slow out)
        (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y)
          (NormedSpace.exp V)) := by
  intro slow F V
  unfold LastModeMovingCoordinates.firstPolynomial
  apply witnessMovingIntegration_eq_map_of_spatial
  let J := ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y (c / Real.sqrt cut.cutoff.d.val)
    (c * Real.sqrt cut.cutoff.d.val) slow out)
  let H := ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y slow)
  let Aₜ := torusFirstStepProjectSources T E A
  let U := torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y Aₜ
  have hsupport (e : RGTorusEdgeOrbit T) (he : e ∉ F) : Aₜ e = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right fun hj => he (Finset.mem_image.mpr ⟨j.val, j.property, hj⟩)
  have hp := witnessMovingRetained_externalPlateau_of_periodicPlateau T cut y
    (sourceFastSetup S.family S.member) hplateau
  have hV : J V = H U :=
    lastModeSampledSourceSpatialInput_map_of_plateau D β ξ hT cut y c hc out slow hp F Aₜ hsupport
  have hJ := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) J
    J.toLinearMap.continuous_of_finiteDimensional V (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top V 0)
  have hH := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) H
    H.toLinearMap.continuous_of_finiteDimensional U (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top U 0)
  change J (NormedSpace.exp V) = H (IsNilpotent.exp U)
  rw [hJ, hV, ← hH, lastMode_exp_eq_nilpotent U
    (torusFirstStep_rgInsertion_isNilpotent D β ξ hT cut.cutoff.weights y Aₜ)]

/-- The four-field polynomial on the same moving coordinates computes the
physical sourced partition function, including twists with vanishing
selected eigenvalues (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.polynomial_berezin_eq_of_bareSymbol
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} (hβ : β ∈ D.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ D.parameterRange) {T : RGTorusShape} {hT : T ∈ D.tori}
    {y : Fin 3 → ℂ} (hy : IsUnitTwist y) {w : LiquidHoneycombWeights}
    (S : LastModeMovingCoordinates T y) (E : Finset FirstSourceEdge) (A : CoefficientRgFiniteSource E)
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol w) :
    berezin 2 (S.polynomial D β ξ hT w E A) =
      rgBerezin D β hβ ξ hξ T hT w y hy.1 (torusFirstStepProjectSources T E A) := by
  unfold LastModeMovingCoordinates.polynomial LastModeMovingCoordinates.firstPolynomial
  rw [lastModeMovingStoppedPolynomial_berezin, torusFirstStep_rgBerezin_actual_freeInteraction_factorization]
  exact (witnessMovingFirstIntegration_berezin_of_bareSymbol T y hy.1 hy.2.1 hy.2.2
    w S.family S.member hbare _).symm

end TiltedIsing.Impl.Transfer

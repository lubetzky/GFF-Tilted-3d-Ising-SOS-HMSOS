-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceSpatial
public import TiltedIsing.Impl.Transfer.LastModeMovingFullSpatialGrid
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSuccessorWords
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSameGridReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatingChart
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedGridWords
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalDualReadout
import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminalNormalization
import TiltedIsing.Impl.Transfer.WitnessEqualDegree
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import all TiltedIsing.Impl.Transfer.LastModeMovingFullGridLog
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # Compensated sourced ultraviolet polynomial on the physical shifted grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The compensated sourced first polynomial is the restriction of the full
shifted-grid ultraviolet exponential in the selected stopping order. The
spatial logarithm includes the physical free-source and interacting labels
and the compensation acts on the same retained modes at every source
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.orderedSourceFirstPolynomial_eq_gridLog_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge)
    (A : CoefficientRgFiniteSource F)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {n d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) :
    let P := sourceFastSetup S.family S.member
    let marks := F.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let V := lastModeSampledSourceSpatialInput D β ξ hT cut y c out marks
      (torusFirstStepProjectSources T F A)
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional C) V
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (firstSourceOrdinaryLogCoefficient moment j)‖)) →
    let h := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
    let e := lastModeMovingFieldChange T perm S.scale S.scale_ne
    let E := (S.terminalGridEmbedding ω (Function.Embedding.refl _)).trans grid.symm.toEmbedding
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid p
    let a (i : Fin d) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let W := ∑' j, firstSourceOrdinaryLogCoefficient moment j
    let C₀ := grassmannScalarPart n W
    let jet j := witnessMovingCompensatingJet P (S.momentum j)
    ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
      (S.firstPolynomial D β ξ hT cut.cutoff.weights F A * bilinearExp _ (movingSlowJetKernel jet))) =
      Complex.exp C₀ • ExteriorAlgebra.map (S.scale • lastModeGridRestriction E)
        (NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
          bilinearForm d (Matrix.diagonal a))) := by
  intro P marks V C moment hsum h perm e E φ a W C₀ jet
  let proj := ExteriorAlgebra.map (S.scale • lastModeGridRestriction E)
  let L := proj.comp (ExteriorAlgebra.map φ)
  let B := bilinearForm d (Matrix.diagonal a)
  let B' := bilinearForm (S.discarded + 2) (Matrix.diagonal fun i => S.scale ^ 2 * a (E i))
  have hmap {m k : ℕ} (G : Algebra m →ₐ[ℂ] Algebra k) (v : Algebra m) :
      G (NormedSpace.exp v) = NormedSpace.exp (G v) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) G G.toLinearMap.continuous_of_finiteDimensional v
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top v 0)
  have hfirst := S.firstPolynomial_eq_sourceSpatial_of_plateau (β := β) (ξ := ξ) (hT := hT)
    F A cut c hc out hplateau
  change S.firstPolynomial D β ξ hT cut.cutoff.weights F A =
    ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) (witnessMovingRetainedEmbedding T y P) out)
      (externalCovarianceFunctional C (NormedSpace.exp V)) at hfirst
  have hW := (firstSourceGaussian_exp_log_of_coordinates C V hsum).symm
  change externalCovarianceFunctional C (NormedSpace.exp V) = NormedSpace.exp W at hW
  rw [hW] at hfirst
  rw [map_mul, map_mul, hfirst,
    S.orderedSpatialOutput_eq_grid (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
      out grid p ω]
  change L (NormedSpace.exp W) * ExteriorAlgebra.map e.toLinearMap
    (lastModeCarrierCast h (bilinearExp _ (movingSlowJetKernel jet))) =
    Complex.exp C₀ • proj (NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) + B))
  have hjet : ExteriorAlgebra.map e.toLinearMap
      (lastModeCarrierCast h (bilinearExp _ (movingSlowJetKernel jet))) =
      bilinearExp _ (Matrix.diagonal fun i => S.scale ^ 2 * a (E i)) := by
    let b := lastModeFourierNormalization T
    have hb : b ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    have hscale : (b * S.scale) * (S.scale / b) = S.scale ^ 2 := by field_simp
    change ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
      (bilinearExp _ (Matrix.diagonal jet))) = _
    rw [lastMode_cast_diagonalExp, lastMode_map_diagonalExp e perm _ _
      (lastModeMovingFieldChange_spec T perm S.scale S.scale_ne), hscale]
    congr 2
    funext i
    have hi : (Fintype.equivFin _).symm ((finCongr h).symm (perm.symm i)) = S.order i := by
      simp [perm]
    change S.scale ^ 2 * witnessMovingCompensatingJet P
      (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm
        ((Fintype.equivFin _).symm ((finCongr h).symm (perm.symm i))).val)) = _
    rw [hi]
    have he : ((torusFirstStepCharacterModeIndex T).symm (S.order i).val) = (grid (E i)).2⁻¹ := by
      change _ = (grid (grid.symm _)).2⁻¹
      rw [grid.apply_symm_apply]
      refine Fin.addCases (fun j => ?_) (fun ν => ?_) i
      · rw [S.terminalGridEmbedding_castAdd]
        simp [LastModeMovingCoordinates.discardedGridEmbedding]
      · rw [S.terminalGridEmbedding_natAdd, inv_inv]
    rw [he]
  let U := L (W - C₀ • 1)
  have hLW : L W = C₀ • 1 + U := by
    simp only [U, map_sub, map_smul, map_one]
    abel
  have hscalar : NormedSpace.exp (C₀ • (1 : Algebra (S.discarded + 2))) =
      algebraMap ℂ (Algebra (S.discarded + 2)) (Complex.exp C₀) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm, Complex.exp_eq_exp_ℂ]
  have hcomm : Commute (C₀ • (1 : Algebra (S.discarded + 2))) U := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  have hprojB : proj B = B' := lastMode_scaledGridRestriction_diagonal E S.scale a
  let +nondep : NormedAlgebra ℚ (Algebra (S.discarded + 2)) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [hjet, hmap L, hmap proj, hLW, map_add, hprojB,
    NormedSpace.exp_add_of_commute hcomm, hscalar, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, smul_mul_assoc]
  change Complex.exp C₀ • (NormedSpace.exp U * bilinearExp _ _) =
    Complex.exp C₀ • NormedSpace.exp (U + B')
  rw [NormedSpace.exp_add_of_commute (bilinearForm_commute _ U).symm,
    bipartiteBilinearExp_eq_nilpotent_exp,
    lastMode_exp_eq_nilpotent B' ⟨_, bilinearForm_pow_eq_zero _⟩]

set_option backward.isDefEq.respectTransparency false in
/-- The spatial sourced first integration preserves colour balance because
every physical pattern, including the single-edge free insertion, is
colour balanced, and every fast contraction removes one of each colour
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMovingCoordinates.sampledSourceSpatialLog_colourBalanced
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ) :
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let V := lastModeSampledSourceSpatialInput D β ξ hT cut y c out marks A
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional C) V
    SpatialKernelColourBalanced out (firstSourceOrdinaryLogCoefficient moment r) := by
  intro C V moment
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let Φ := ExteriorAlgebra.map (torusTotalColourMap n out 2)
  let Ψ := ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out 2))
  have hV : Φ V = V := by
    dsimp only [Φ, V]
    unfold lastModeSampledSourceSpatialInput
    rw [map_sum]
    exact Finset.sum_congr rfl fun u _ =>
      torusPhysicalSiteInput_colourInvariant cut y _ _ out 2 two_ne_zero _ _
  have hmoment : PowerSeries.map Ψ.toRingHom moment = moment := by
    change PowerSeries.map Ψ.toRingHom
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) V) = _
    rw [firstSourceExternalMomentSeries_map]
    unfold moment firstSourceExternalMomentSeries
    congr 1
    funext k
    change ((k.factorial : ℂ)⁻¹) • Ψ (externalCovarianceFunctional C (V ^ k)) = _
    rw [← torusExternalCovarianceFunctional_colourMap C out 2 two_ne_zero,
      show ExteriorAlgebra.map (torusTotalColourMap n out 2) (V ^ k) = V ^ k by
        change Φ (V ^ k) = _
        rw [map_pow, hV]]
  apply spatialKernelColourBalanced_of_fixed out
  change Ψ (firstSourceOrdinaryLogCoefficient moment r) = _
  rw [firstSourceOrdinaryLogCoefficient_map, hmoment]

set_option backward.isDefEq.respectTransparency false in
/-- In the stopping order used by the sampled prefix, the physical
source polynomial has the signed shifted-grid ultraviolet action.
The dual commutes with the frame restriction and preserves the
diagonal compensation (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.orderedSourceFirstPolynomial_eq_signedGridLog_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge)
    (A : CoefficientRgFiniteSource F)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {n d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) :
    let P := sourceFastSetup S.family S.member
    let marks := F.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let V := lastModeSampledSourceSpatialInput D β ξ hT cut y c out marks
      (torusFirstStepProjectSources T F A)
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional C) V
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (firstSourceOrdinaryLogCoefficient moment j)‖)) →
    let h := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
    let e := lastModeMovingFieldChange T perm S.scale S.scale_ne
    let E := (S.terminalGridEmbedding ω (Function.Embedding.refl _)).trans grid.symm.toEmbedding
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid p
    let a (i : Fin d) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let W := ∑' j, firstSourceOrdinaryLogCoefficient moment j
    let C₀ := grassmannScalarPart n W
    let jet j := witnessMovingCompensatingJet P (S.momentum j)
    ExteriorAlgebra.map ((firstBulkDualGeneratorMap _).comp e.toLinearMap)
      (lastModeCarrierCast h
        (S.firstPolynomial D β ξ hT cut.cutoff.weights F A *
          bilinearExp _ (movingSlowJetKernel jet))) =
      Complex.exp C₀ • ExteriorAlgebra.map (S.scale • lastModeGridRestriction E)
        (NormedSpace.exp (ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ) (W - C₀ • 1) +
          bilinearForm d (Matrix.diagonal a))) := by
  intro P marks V C moment hsum h perm e E φ a W C₀ jet
  have hread := S.orderedSourceFirstPolynomial_eq_gridLog_of_summable
    (β := β) (ξ := ξ) (hT := hT) F A cut c hc out grid p ω hplateau hsum
  rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hread, map_smul,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← scaledRestriction_comp_dual, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    lastMode_sampledDualSeed_eq]

set_option backward.isDefEq.respectTransparency false in
/-- The signed positive action of the physical sourced ultraviolet logarithm
is a sum of complete words on the same shifted grid. Each leg keeps its
absolute quotient position. The spatial coefficients are added over
activity orders before any norm is taken (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMovingCoordinates.sampledSourceUVSignedGridWords_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge)
    (A : CoefficientRgFiniteSource F) (cut : TorusFirstStepCutoff) (c : ℝ)
    {n d : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) :
    let marks := F.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let V := lastModeSampledSourceSpatialInput D β ξ hT cut y c out marks
      (torusFirstStepProjectSources T F A)
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let log := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) V)
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U (log j)‖)) →
    let W := ∑' j, log j
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid p
    let b j := !(out j).2
    let x j := torusFirstStepModeQuotientEquiv T (out j).1
    let coeff (U : Finset (Fin (2 * n))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((c : ℂ)⁻¹ ^ U.card * ∑' j, (monomialBasis n).coord U (log j))
    ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ) (W - grassmannScalarPart n W • 1) =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * n)))).erase ∅,
        let j := U.orderEmbOfFin rfl
        coeff U • ∑ w : Fin U.card → Fin 2, ExteriorAlgebra.ιMulti ℂ U.card
          (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (if b (j i) then jetBlackLabel (w i) else jetWhiteLabel (w i))
            JetMultiIndex.zero (x (j i))) := by
  intro marks V C log hsum W Γ τ φ b x coeff
  have hs := (firstSourceExternal_norm_summable_of_coordinates log hsum).of_norm
  have hcoord (U : Finset (Fin (2 * n))) :
      (monomialBasis n).coord U W = ∑' j, (monomialBasis n).coord U (log j) :=
    ((monomialBasis n).coord U).toContinuousLinearMap.map_tsum hs
  have hbalance : SpatialKernelColourBalanced out W := by
    intro U hn
    by_contra hU
    have hz j : (monomialBasis n).coord U (log j) = 0 := by
      by_contra hz
      exact hU (S.sampledSourceSpatialLog_colourBalanced β ξ hT cut c out marks
        (torusFirstStepProjectSources T F A) j U hz)
    exact hn (by simp only [hcoord, hz, tsum_zero])
  simpa only [hcoord] using hmsosSampledUVSignedGrid_of_siteOrder y cut c out grid p W hbalance

/-- The signed positive coefficient on the physical quotient word. Each
summand has its original ordered vertices and one choice of flavour for
every leg. Contributions to the same word are added with their signs
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVAbsoluteWordCoefficient
    {T : RGTorusShape} (y : Fin 3 → ℂ) (c : ℝ) {n d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (W : Algebra n) :
    HmsosSampledShellAbsoluteWord (torusFirstStepModePeriodLattice T) d → ℂ :=
  let Γ := torusFirstStepModePeriodLattice T
  let I := Σ U : {U : Finset (Fin (2 * n)) // U.Nonempty ∧ Even U.card},
    Fin U.val.card → Fin 2
  let f (i : I) := i.1.val.card
  let word (i : I) (k : Fin (f i)) : JetLeg × (HexCoord ⧸ Γ) :=
    let j := i.1.val.orderEmbOfFin rfl k
    ((if !(out j).2 then jetBlackLabel (i.2 k) else jetWhiteLabel (i.2 k), JetMultiIndex.zero),
      torusFirstStepModeQuotientEquiv T (out j).1)
  let coeff (i : I) :=
    (∏ j ∈ i.1.val, if !(out j).2 then 1 else -torusFirstStepModeGauge y) *
      ((c : ℂ)⁻¹ ^ (f i) * (monomialBasis n).coord i.1.val W)
  fun q =>
    ∑ i with (∃ h : f i = 2 * (q.1.val + 1), word i ∘ Fin.cast h.symm = q.2), coeff i

set_option backward.isDefEq.respectTransparency false in
/-- Put the signed ultraviolet coefficients into the incoming absolute
word index. The sum is by the complete ordered site word, with the
physical quotient position at every leg (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSignedGrid_eq_absoluteWords
    {T : RGTorusShape} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff) (c : ℝ)
    {n d : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (W : Algebra n) (hbal : SpatialKernelColourBalanced out W) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid p
    let wave (l : JetLeg × (HexCoord ⧸ Γ)) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let K := hmsosSampledUVAbsoluteWordCoefficient y c out W (d := d)
    ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ) (W - grassmannScalarPart n W • 1) =
      hmsosSampledShell_absoluteWordPolynomial Γ wave K := by
  classical
  intro Γ τ φ wave K
  let I := Σ U : {U : Finset (Fin (2 * n)) // U.Nonempty ∧ Even U.card},
    Fin U.val.card → Fin 2
  let f (i : I) := i.1.val.card
  let word (i : I) (k : Fin (f i)) : JetLeg × (HexCoord ⧸ Γ) :=
    let j := i.1.val.orderEmbOfFin rfl k
    ((if !(out j).2 then jetBlackLabel (i.2 k) else jetWhiteLabel (i.2 k), JetMultiIndex.zero),
      torusFirstStepModeQuotientEquiv T (out j).1)
  let coeff (i : I) :=
    (∏ j ∈ i.1.val, if !(out j).2 then 1 else -torusFirstStepModeGauge y) *
      ((c : ℂ)⁻¹ ^ (f i) * (monomialBasis n).coord i.1.val W)
  let L := ∑ i : I, coeff i • ExteriorAlgebra.ιMulti ℂ (f i) (wave ∘ word i)
  have hL : ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
      (W - grassmannScalarPart n W • 1) = L := by
    let term (U : Finset (Fin (2 * n))) :=
      let j := U.orderEmbOfFin rfl
      ((∏ l ∈ U, if !(out l).2 then 1 else -torusFirstStepModeGauge y) *
        ((c : ℂ)⁻¹ ^ U.card * (monomialBasis n).coord U W)) •
      ∑ w : Fin U.card → Fin 2, ExteriorAlgebra.ιMulti ℂ U.card
        (fun k => wave ((if !(out (j k)).2 then jetBlackLabel (w k) else jetWhiteLabel (w k),
          JetMultiIndex.zero), torusFirstStepModeQuotientEquiv T (out (j k)).1))
    have hread : ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
        (W - grassmannScalarPart n W • 1) =
        ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * n)))).erase ∅, term U :=
      hmsosSampledUVSignedGrid_of_siteOrder y cut c out grid p W hbal
    have hEven (U : Finset (Fin (2 * n))) (hU : ¬ Even U.card) :
        (monomialBasis n).coord U W = 0 := by
      by_contra hz
      have hb := hbal U hz
      have hs := Finset.card_filter_add_card_filter_not (s := U) (fun j => (out j).2 = true)
      simp only [Bool.not_eq_true] at hs
      exact hU ⟨(U.filter fun j => (out j).2 = true).card, by omega⟩
    rw [hread]
    dsimp only [L, I]
    rw [Fintype.sum_sigma]
    simp only [f, coeff, word, ← Finset.smul_sum]
    change ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * n)))).erase ∅, term U =
      ∑ U : {U : Finset (Fin (2 * n)) // U.Nonempty ∧ Even U.card}, term U.val
    rw [← Finset.sum_subtype (p := fun U : Finset (Fin (2 * n)) => U.Nonempty ∧ Even U.card)
      ((Finset.univ.erase ∅).filter fun U : Finset (Fin (2 * n)) => Even U.card)
      (fun U => by simp [Finset.nonempty_iff_ne_empty]) term, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : Even U.card
    · rw [ite_eq_left hU]
    · simp only [ite_eq_right hU, term, hEven U hU, mul_zero, zero_smul]
  have hzero : grassmannScalarPart d L = 0 := by
    rw [← hL, grassmannScalarPart_exteriorMap, map_sub, map_smul]
    have h1 : grassmannScalarPart n 1 = 1 := by
      rw [grassmannScalarPart_eq_augmentation]
      exact map_one (ExteriorAlgebra.algebraMapInv : Algebra n →ₐ[ℂ] ℂ)
    simp [h1]
  rw [hL]
  have hrows : L - grassmannScalarPart d L • 1 = hmsosSampledShell_absoluteWordPolynomial Γ wave K :=
    hmsosSampledShell_outgoingWords_of_signedWedges Γ f (fun i => i.1.property.2) word coeff wave
  simpa only [hzero, zero_smul, sub_zero] using hrows

set_option backward.isDefEq.respectTransparency false in
/-- On the active modes of the selected member the compensated incoming
action is the ordinary zero-source chart plus a signed absolute-word
increment. Both pieces are read on the same numbered grid. The
increment uses every physical source label before grouping its
coefficients by the complete word (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMovingCoordinates.sampledSourceIncoming_eq_chart_and_absoluteWords_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    (D : AdaptedInfraredCutoffData)
    (hcenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates
      (sourceFastSetup S.family S.member) ν)
    (hcutoff : ∀ q, adaptedInfraredCutoff D 0 q =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member) q)
    {n d : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (κ ρ : ℝ) (hρ : 0 < ρ)
    (E : Finset FirstSourceEdge) (A : CoefficientRgFiniteSource E) :
    let P := sourceFastSetup S.family S.member
    let p := D.shell.p
    let s := infraredScale D.shell 0
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let l (B : CoefficientRgFiniteSource E) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries
        (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y))
        (lastModeSampledSourceSpatialInput F β ξ hT cut y c out marks
          (torusFirstStepProjectSources T E B)))
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U (l A j)‖)) →
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U (l 0 j)‖)) →
    let W B := ∑' j, l B j
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid p
    let active := Finset.univ.filter (fun i =>
      adaptedInfraredCutoff D 0 (finiteVolumeBBFGridMomentum Γ τ (grid i)) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let U := S.ultravioletSignedSameGridChart β ξ hT cut c out p κ ρ s hρ hs +
      lastMode_compensatingChart Γ τ κ ρ s P
    let a i := witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let V B := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
      (W B - grassmannScalarPart n (W B) • 1) + bilinearForm d (Matrix.diagonal a)
    let wave (l : JetLeg × (HexCoord ⧸ Γ)) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let K := hmsosSampledUVAbsoluteWordCoefficient y c out (W A - W 0) (d := d)
    WitnessGridChartBalanced U ∧
      project (V A) = project (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
        hmsosSampledShell_absoluteWordPolynomial Γ wave K) := by
  intro P p s hs Γ τ marks l hA hzero W φ active project U a V wave K
  have hzproj : torusFirstStepProjectSources T E 0 = 0 := by
    funext e
    unfold torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro j _
    split_ifs <;> rfl
  have hl₀ : l 0 = S.ultravioletSiteLog β ξ hT cut c out := by
    funext j
    simp [l, hzproj, lastModeSampledSourceSpatialInput_zero,
      LastModeMovingCoordinates.ultravioletSiteLog]
  have hτ : ∀ v z, ‖τ v z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one p _ (fun z => by
      rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one])
  have hbase := S.ultravioletSignedSameGridSeed_of_chart_and_summable hβ hξ D hcenter hcutoff hT
    cut c out grid κ ρ hρ (by simpa only [← hl₀] using hzero) hτ
  rw [← hl₀] at hbase
  have hU : WitnessGridChartBalanced U := hbase.2.2.1
  have hV : project (V 0) = project (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) :=
    hbase.2.2.2
  have hbal : SpatialKernelColourBalanced out (W A - W 0) := by
    intro J hj
    by_contra hJ
    have hcoord (B : CoefficientRgFiniteSource E)
        (hB : ∀ L, Summable (fun j => ‖(monomialBasis n).coord L (l B j)‖)) :
        (monomialBasis n).coord J (W B) = 0 := by
      have hsB := (firstSourceExternal_norm_summable_of_coordinates (l B) hB).of_norm
      have hz j : (monomialBasis n).coord J (l B j) = 0 := by
        by_contra hn
        exact hJ (S.sampledSourceSpatialLog_colourBalanced β ξ hT cut c out marks
          (torusFirstStepProjectSources T E B) j J hn)
      change ((monomialBasis n).coord J).toContinuousLinearMap (∑' j, l B j) = 0
      rw [ContinuousLinearMap.map_tsum _ hsB]
      change (∑' j, (monomialBasis n).coord J (l B j)) = 0
      simp only [hz, tsum_zero]
    exact hj (by rw [map_sub, hcoord A hA, hcoord 0 hzero, sub_zero])
  have hK : ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
      (W A - W 0 - grassmannScalarPart n (W A - W 0) • 1) =
      hmsosSampledShell_absoluteWordPolynomial Γ wave K :=
    hmsosSampledUVSignedGrid_eq_absoluteWords y cut c out grid p (W A - W 0) hbal
  have hsplit : V A = V 0 + hmsosSampledShell_absoluteWordPolynomial Γ wave K := by
    rw [← hK]
    simp only [V, map_sub, sub_smul, map_smul, map_one]
    abel
  refine ⟨hU, ?_⟩
  rw [hsplit, map_add project (V 0), hV]
  exact (map_add project _ _).symm

end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingInitialGrid
public import TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialIntegration
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.TorusFirstStepActualFastLog
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import TiltedIsing.Impl.Grassmann.Even

/-! # The ultraviolet logarithm of the moving first polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Dimers Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_exp_eq_nilpotent {d : ℕ} (X : Algebra d) (hX : IsNilpotent X) :
    NormedSpace.exp X = IsNilpotent.exp X := by
  obtain ⟨k, hk⟩ := hX
  rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hk]
  refine tsum_eq_sum (s := Finset.range k) (fun i hi => ?_)
  have hki : k ≤ i := by simpa using hi
  rw [pow_eq_zero_of_le hki hk, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- At zero source the actual moving first convolution is the exterior image
of the spatial Gaussian partition function, evaluated with the moving fast
covariance. The representative uses the first-step plateau only to insert
the original slow fields (§5.4.3 [`sec:physical-matching`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.firstPolynomial_atZero_eq_spatial
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) :
    let slow := witnessMovingRetainedEmbedding T y (sourceFastSetup S.family S.member)
    let rB := c / Real.sqrt cut.cutoff.d.1
    let rW := c * Real.sqrt cut.cutoff.d.1
    S.firstPolynomial D β ξ hT cut.cutoff.weights F 0 =
      ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y rB rW slow out)
        (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y)
          (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) := by
  intro slow rB rW
  have hsource : torusFirstStepProjectSources T F 0 = fun _ => 0 := by
    funext e
    unfold torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro i _
    split <;> rfl
  unfold LastModeMovingCoordinates.firstPolynomial
  rw [hsource]
  apply witnessMovingIntegration_eq_map_of_spatial
  let J := ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y rB rW slow out)
  let H := ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y slow)
  let Z := witnessSpatialInteraction D β ξ hT cut y c out
  let U := torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y (fun _ => 0)
  have hp := witnessMovingRetained_externalPlateau_of_periodicPlateau T cut y
    (sourceFastSetup S.family S.member) hplateau
  have hJ := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) J
    J.toLinearMap.continuous_of_finiteDimensional Z (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using
        (edist_lt_top Z 0))
  have hH := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) H
    H.toLinearMap.continuous_of_finiteDimensional U (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using
        (edist_lt_top U 0))
  change J (NormedSpace.exp Z) = H (IsNilpotent.exp U)
  rw [hJ, show J Z = H U from witnessSpatialInteraction_map_toEmbedding_of_plateau
    D β ξ hT cut y c hc out slow hp, ← hH,
    lastMode_exp_eq_nilpotent U (torusFirstStep_rgInsertion_isNilpotent D β ξ hT _ y _)]

private theorem lastMode_unscale_compensatingJet {n : ℕ} (t : ℂ) (ht : t ≠ 0)
    (a : Fin n → ℂ) :
    ExteriorAlgebra.map ((t⁻¹ : ℂ) • LinearMap.id)
      (bilinearForm n (movingSlowJetKernel (fun i => t ^ 2 * a i))) =
      bilinearForm n (movingSlowJetKernel a) := by
  classical
  have hdiag (b : Fin n → ℂ) :
      bilinearForm n (movingSlowJetKernel b) = ∑ i, b i • pair i i := by
    simp [bilinearForm, movingSlowJetKernel, Matrix.diagonal_apply, ite_smul]
  rw [hdiag, hdiag, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ExteriorAlgebra.map ((t⁻¹ : ℂ) • LinearMap.id)
    ((t ^ 2 * a i) • (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) =
      a i • (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))
  simp only [map_smul, map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.smul_apply,
    LinearMap.id_apply, smul_mul_smul, smul_smul]
  congr 1
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The actual discarded initial polynomial separates into the ultraviolet
vacuum scalar and the compensated image of the connected spatial Taylor
series. The logarithm uses the moving fast covariance. The only analytic
input here is absolute convergence of its coordinates (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedInitial_atZero_eq_spatialLog_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) :
    let P := sourceFastSetup S.family S.member
    let slow := witnessMovingRetainedEmbedding T y P
    let h := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
    let e := lastModeMovingFieldChange T perm S.scale S.scale_ne
    let L := witnessSpatialOutputToEmbedding y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) slow out
    let R := ((S.scale⁻¹ : ℂ) • LinearMap.id (M := GeneratorSpace S.discarded)).comp
      (firstTreeOutputRestriction (Fin.castAdd 2))
    let Z := witnessSpatialInteraction D β ξ hT cut y c out
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) Z
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U
      (firstSourceOrdinaryLogCoefficient f j)‖)) →
    let W := ∑' j, firstSourceOrdinaryLogCoefficient f j
    let C₀ := grassmannScalarPart d W
    let V := ExteriorAlgebra.map (R.comp e.toLinearMap)
      (lastModeCarrierCast h (ExteriorAlgebra.map L (W - C₀ • 1)))
    S.discardedInitial D β ξ hT cut.cutoff.weights F 0 =
      Complex.exp C₀ • NormedSpace.exp (V + bilinearForm S.discarded
        (movingSlowJetKernel fun i => witnessMovingCompensatingJet P (S.discardedMomentum i))) := by
  intro P slow h perm e L R Z C f hs W C₀ V
  let J := bilinearForm S.discarded (movingSlowJetKernel fun i =>
    S.scale ^ 2 * witnessMovingCompensatingJet P (S.discardedMomentum i))
  have hW := (firstSourceGaussian_exp_log_of_coordinates C Z hs).symm
  change externalCovarianceFunctional C (NormedSpace.exp Z) = NormedSpace.exp W at hW
  have hsZ : parityMap _ Z = Z := by
    unfold Z witnessSpatialInteraction
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => torusFirstTreesPhysicalSiteInput_parity _ _ _ _ _ _ _
  have hWpar : parityMap _ W = W := by
    let π := (parityMap (GeneratorSpace d)).toLinearMap.toContinuousLinearMap
    have hsum := (firstSourceExternal_norm_summable_of_coordinates _ hs).of_norm.hasSum
    have ht (j : ℕ) : π (firstSourceOrdinaryLogCoefficient f j) =
        firstSourceOrdinaryLogCoefficient f j :=
      firstSourceOrdinaryLogCoefficient_momentSeries_fixed _ _ _ (fun m => by
        rw [← grassmannEven_iff_parityMap]
        apply externalCovarianceFunctional_even
        rw [map_pow, hsZ]) j
    have hmap := hsum.map π π.continuous
    have hfixed : HasSum (firstSourceOrdinaryLogCoefficient f) (π W) := by
      convert hmap using 1
      funext j
      exact (ht j).symm
    exact hfixed.unique hsum
  let Y := W - C₀ • (1 : Algebra d)
  have hYev : GrassmannEven Y := by
    rw [grassmannEven_iff_parityMap]
    simp only [Y, map_sub, map_smul, map_one, hWpar]
  have hYsc : grassmannScalarPart d Y = 0 := by
    rw [grassmannScalarPart_eq_augmentation]
    change (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ) Y = 0
    simp [Y, C₀, grassmannScalarPart_eq_augmentation]
  have hY := grassmannEven_zeroScalar_isNilpotent Y hYev hYsc
  have hsplit : W = C₀ • (1 : Algebra d) + Y := by dsimp [Y]; abel
  have hscalarExp : NormedSpace.exp (C₀ • 1 : Algebra d) =
      algebraMap ℂ (Algebra d) (Complex.exp C₀) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Complex.exp_eq_exp_ℂ]
  let +nondep : NormedAlgebra ℚ (Algebra d) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [hsplit, NormedSpace.exp_add_of_commute (show Commute (C₀ • (1 : Algebra d)) Y by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _), hscalarExp, lastMode_exp_eq_nilpotent Y hY,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hW
  have hfirst := S.firstPolynomial_atZero_eq_spatial (β := β) (ξ := ξ) (hT := hT) F cut c hc out hplateau
  change _ = ExteriorAlgebra.map L (externalCovarianceFunctional C (NormedSpace.exp Z)) at hfirst
  let U := (ExteriorAlgebra.map (R.comp e.toLinearMap)).comp
    ((lastModeCarrierCast h).comp (ExteriorAlgebra.map L))
  have hU : U Y = V := rfl
  let G : GeneratorSpace S.discarded →ₗ[ℂ] GeneratorSpace S.discarded :=
    (S.scale⁻¹ : ℂ) • LinearMap.id
  have hJ : IsNilpotent J := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hcomm : Commute V (ExteriorAlgebra.map G J) := by
    apply Commute.symm
    apply GrassmannEven.commute _ V
    rw [grassmannEven_iff_parityMap, parityMap_exteriorMap,
      (grassmannEven_iff_parityMap _).mp (bilinearForm_even _)]
  have hform :
      S.discardedInitial D β ξ hT cut.cutoff.weights F 0 =
        U (externalCovarianceFunctional C (NormedSpace.exp Z)) *
          ExteriorAlgebra.map G (IsNilpotent.exp J) := by
    unfold LastModeMovingCoordinates.discardedInitial LastModeMovingCoordinates.discardedInteraction
    rw [hfirst, map_mul, bipartiteBilinearExp_eq_nilpotent_exp]
    simp only [U, R, G, AlgHom.comp_apply]
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc]
  rw [← lastMode_unscale_compensatingJet S.scale S.scale_ne,
    lastMode_exp_eq_nilpotent _ (hcomm.isNilpotent_add (hU ▸ hY.map U)
      (hJ.map (ExteriorAlgebra.map G))),
    hform, hW, map_smul, IsNilpotent.map_exp hY, hU, smul_mul_assoc,
    IsNilpotent.map_exp hJ, IsNilpotent.exp_add_of_commute hcomm (hU ▸ hY.map U)
      (hJ.map (ExteriorAlgebra.map G))]

set_option backward.isDefEq.respectTransparency false in
/-- The actual discarded first polynomial has an explicit shifted-grid
initial condition. Its scalar is the vacuum coefficient of the connected
spatial logarithm, and its exterior exponent is the image of the
positive-degree logarithm plus the compensating jet
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedInitial_atZero_eq_gridLog_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {d m : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) :
    let P := sourceFastSetup S.family S.member
    let Z := witnessSpatialInteraction D β ξ hT cut y c out
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) Z
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U
      (firstSourceOrdinaryLogCoefficient f j)‖)) →
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let J := lastModeSpatialGridMap y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out grid p
    let a (i : Fin m) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let W := ∑' j, firstSourceOrdinaryLogCoefficient f j
    let C₀ := grassmannScalarPart d W
    let V := ExteriorAlgebra.map J (W - C₀ • 1)
    S.discardedInitial D β ξ hT cut.cutoff.weights F 0 =
      Complex.exp C₀ • ExteriorAlgebra.map (lastModeGridRestriction e)
        (NormedSpace.exp (V + bilinearForm m (Matrix.diagonal a))) := by
  intro P Z C f hs e J a W C₀ V
  let proj := ExteriorAlgebra.map (lastModeGridRestriction e)
  let Y := V + bilinearForm m (Matrix.diagonal a)
  have h := S.discardedInitial_atZero_eq_spatialLog_of_summable
    (β := β) (ξ := ξ) (hT := hT) F cut c hc out hplateau hs
  have he := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) proj
    proj.toLinearMap.continuous_of_finiteDimensional Y (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top Y 0)
  change _ = Complex.exp C₀ • proj (NormedSpace.exp Y)
  rw [he, show Y = V + bilinearForm m (Matrix.diagonal a) from rfl, map_add]
  rw [show proj (bilinearForm m (Matrix.diagonal a)) =
      bilinearForm S.discarded (movingSlowJetKernel fun i =>
        witnessMovingCompensatingJet P (S.discardedMomentum i)) from
    S.discardedGridRestriction_compensatingJet ω grid]
  have hV := S.discardedSpatialOutput_eq
    (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out (W - C₀ • 1)
  have hmap := S.discardedGridRestriction_spatialGridMap
    (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out grid p ω
  have hVproj : proj V = ExteriorAlgebra.map ((lastModeGridRestriction e).comp J)
      (W - C₀ • 1) := by
    dsimp only [proj, V]
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  dsimp only at hmap hV
  change (lastModeGridRestriction e).comp J = _ at hmap
  rw [hVproj, hmap, ← hV]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The zero-source discarded moment starts from the actual ultraviolet
logarithm on the shifted grid. The matched shell factors and the masked
terminal contraction act on that prescribed polynomial. The terminal
scalar allows the uncut local linear correction at each shell
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedMoment_eq_gridHistory_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
        (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge)
        (cut : TorusFirstStepCutoff) (c₀ : ℝ) (_hc₀ : c₀ ≠ 0) {n : ℕ}
        (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
      cut.cutoff.weights = w →
      (∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
        firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) →
      let P := sourceFastSetup S.family S.member
      let U := witnessSpatialInteraction D β ξ hT cut y c₀ out
      let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
      let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional G) U
      (∀ A, Summable (fun j => ‖(monomialBasis n).coord A
        (firstSourceOrdinaryLogCoefficient moment j)‖)) →
      sourceFastSetup S.family S.member = M.physical →
      M.infrared.shell.chi = M.physical.chi →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ ν, rgFourierProjection (M.infrared.shell.p ν + S.q ν) = S.mode ν) →
      (∀ ν, ‖S.q ν‖ < Real.pi) →
      (∀ j ≤ S.J, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      (∀ j < S.J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
      ∃ ω : Fin S.discarded → Fin 2,
      (∀ i, 0 < adaptedInfraredCutoff M.infrared 0
        (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i)))) ∧
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let e := grid.symm ∘ S.discardedGridEmbedding ω
      let Z := M.bulk.referenceNormalization
      let z j := Z (j + 1) / Z j - 1
      let cutoff j q := (adaptedInfraredCutoff M.infrared j q : ℂ)
      let L ν := linearDispersion M.infrared.shell ν
      let R ν q := localDispersion M.infrared.shell ν q - L ν q
      let displacement i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let logSum := ∑ j ∈ Finset.range S.J, ∑ i,
        lastModeGridQuadraticLog M.infrared (Z j) (z j) j (ω i) (displacement i)
      let g j ν q := M.torusHistory.fieldScale j ^ 2 *
        criticalAbsorbedShell M.infrared j (Z j) (z j) false ν q
      let c j ν q := -(z j : ℂ) * L ν q
      let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
      let A j := bilinearForm d (finiteVolumeBBFGridCovariance Γ τ grid (c j))
      let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
        M.torusHistory.fieldScale j • LinearMap.id
      let terminal ν q := (Z S.J : ℂ) * (cutoff S.J q / ((Z S.J : ℂ) * L ν q + R ν q))
      let terminalCov := Matrix.diagonal fun a : Fin d =>
        if a ∈ Finset.univ.image e then terminal (grid a).1 (finiteVolumeBBFGridMomentum Γ τ (grid a))
        else 0
      let W := ∑' j, firstSourceOrdinaryLogCoefficient moment j
      let C₀ := grassmannScalarPart n W
      let J := lastModeSpatialGridMap y (c₀ / Real.sqrt cut.cutoff.d.1)
        (c₀ * Real.sqrt cut.cutoff.d.1) out grid M.infrared.shell.p
      let a (i : Fin d) :=
        witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
      let X := NormedSpace.exp (ExteriorAlgebra.map J (W - C₀ • 1) +
        bilinearForm d (Matrix.diagonal a))
      S.discardedMoment D β ξ hT w F 0 =
        Complex.exp (C₀ + logSum) * gaussianCovarianceFunctional terminalCov
          (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X S.J) := by
  obtain ⟨ε, hε, h⟩ :=
    LastModeMovingCoordinates.discardedMoment_eq_gridHistory_of_initialRestriction
      (D := D) (ξ := ξ) (M := M)
  refine ⟨ε, hε, ?_⟩
  intro T hT y S F cut c₀ hc₀ n out hcut hplateau₀ P U G moment hs
    hP hχ hNear hmode hshort hplateau hratio
  obtain ⟨ω, hActive, hW⟩ := h hT S F hP hχ hNear hmode hshort hplateau hratio
  refine ⟨ω, hActive, ?_⟩
  intro d grid Γ τ e Z z cutoff L R displacement logSum g c C A f terminal terminalCov W C₀ J a X
  have hInitial := S.discardedInitial_atZero_eq_gridLog_of_summable
    (β := β) (ξ := ξ) (hT := hT) F cut c₀ hc₀ out grid M.infrared.shell.p ω hplateau₀ hs
  rw [hcut] at hInitial
  refine (hW grid X C₀ hInitial).trans (congrArg (Complex.exp (C₀ + logSum) * ·) ?_)
  exact lastMode_terminalGaussian_eq_of_ungatedCorrection M.infrared
    (fun i => (grid i).1) (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
    Z z M.torusHistory.fieldScale (Finset.univ.image e) X S.J

end TiltedIsing.Impl.Transfer

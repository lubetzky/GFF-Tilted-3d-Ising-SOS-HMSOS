-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingFullGridReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedChartReadout
import all TiltedIsing.Impl.Transfer.LastModeSourceFormula

/-! # The causal chart readout of the actual stopped polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

/-- The accumulated causal field factor is the positive square root
used in the physical stopping coordinates (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.causalSelectedFieldScale_eq_positiveRoot
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (N J : ℕ) :
    (∏ j ∈ Finset.range J, M.torusHistory.fieldScale j) * (Real.sqrt (N : ℝ) : ℂ) =
      (Real.sqrt ((N : ℝ) / M.bulk.referenceNormalization J) : ℂ) := by
  let r j := Real.sqrt (M.bulk.referenceNormalization j / M.bulk.referenceNormalization (j + 1))
  let a : ℝ := (∏ j ∈ Finset.range J, r j) * Real.sqrt N
  have ha : 0 ≤ a := mul_nonneg (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have haC : (a : ℂ) =
      (∏ j ∈ Finset.range J, M.torusHistory.fieldScale j) * (Real.sqrt (N : ℝ) : ℂ) := by
    dsimp only [a]
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    rfl
  have h := M.causalSelectedFieldScale_sq N J
  rw [← haC] at h
  change (a : ℂ) ^ 2 = (N : ℂ) / (M.bulk.referenceNormalization J : ℂ) at h
  have hsq : a ^ 2 = (N : ℝ) / M.bulk.referenceNormalization J := by exact_mod_cast h
  let b := Real.sqrt ((N : ℝ) / M.bulk.referenceNormalization J)
  have hb : b ^ 2 = (N : ℝ) / M.bulk.referenceNormalization J :=
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (M.bulk.referenceNormalization_pos J).le)
  rw [← haC]
  exact congrArg Complex.ofReal ((sq_eq_sq₀ ha (Real.sqrt_nonneg _)).mp (hsq.trans hb.symm))

/-- Use the positive stopping root in the original mode order.
All matched geometry is carried by the mode order and displacements,
so this reuses the same stop (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def LastModeMovingCoordinates.withPositiveScale
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) : LastModeMovingCoordinates T y :=
  { S with
    scale := (Real.sqrt ((T.scale : ℝ) / M.bulk.referenceNormalization S.J) : ℂ)
    scale_ne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2
      (div_pos (Nat.cast_pos.mpr T.scale.pos) (M.bulk.referenceNormalization_pos S.J))).ne' }

set_option backward.isDefEq.respectTransparency false in
/-- The positive Fourier frame computes the actual twisted Berezin
partition on the original selected modes (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.withPositiveScale_berezin_atZero
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ} (hy : IsUnitTwist y)
    (S : LastModeMovingCoordinates T y) {w : LiquidHoneycombWeights}
    {Dk : FourierTorus → ℂ} {δ : ℝ} (M : LastModeMatchedDispersion β w Dk δ)
    (F : Finset FirstSourceEdge) (hP : sourceFastSetup S.family S.member = M.physical) :
    berezin 2 ((S.withPositiveScale M).polynomial D β ξ hT w F 0) =
      rgBerezin D β hβ ξ hξ T hT w y hy.1 (fun _ => 0) :=
  lastModeMoving_polynomial_berezin_atZero hβ hξ hy (S.withPositiveScale M) F
    ((congrArg PhysicalDispersionSetup.mu hP).trans M.bare_eq)

set_option backward.isDefEq.respectTransparency false in
/-- Identify the entire actual stopped polynomial with the readout of the
same causal chart history, including the deleted determinant, retained
kinetic exponential, and accumulated vacuum factors. This is an exact
identity before the terminal Berezin integral (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.polynomial_atZero_eq_causalChart_of_readouts
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ) {n : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (ω : Fin S.discarded → Fin 2) (F : Finset FirstSourceEdge) (hc : c ≠ 0)
    (hExternal : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (hScale : S.scale = (Real.sqrt ((T.scale : ℝ) / M.bulk.referenceNormalization S.J) : ℂ))
    (hDeleted : deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk (S.mode 0) (S.mode 1) ≠ 0)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) :
    let J := S.J
    ∃ ε : ℝ, 0 < ε ∧
      ((∀ j ≤ J + 1, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      (∀ j < J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
      let P₀ := sourceFastSetup S.family S.member
      let V₀ := witnessSpatialInteraction D β ξ hT cut y c out
      let Cuv := witnessMovingPhysicalSiteCovariance T S.family S.member y
      let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional Cuv) V₀
      (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
        (firstSourceOrdinaryLogCoefficient moment j)‖)) →
      let Γ := torusFirstStepModePeriodLattice T
      let P := M.infrared
      let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let e := grid.symm ∘ S.discardedGridEmbedding ω
      let Z := M.bulk.referenceNormalization
      let z j := Z (j + 1) / Z j - 1
      let χ j q := (adaptedInfraredCutoff P (j + 1) q : ℂ)
      let L ν := linearDispersion P.shell ν
      let R ν q := localDispersion P.shell ν q - L ν q
      let g := criticalCausalShells (criticalHalfCutoff P)
        (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) false)
        (fun j => if j = 0 then 0 else z (j - 1)) Z false
      let t := M.torusHistory.fieldScale
      let C j := finiteVolumeBBFGridCovariance Γ τ grid (fun ν q => t j ^ 2 * g (j + 1) ν q)
      let A j := bilinearForm d (finiteVolumeBBFGridCovariance Γ τ grid
        (fun ν q => if χ j q = 0 then 0 else -(z j : ℂ) * L ν q))
      let terminal ν q := (Z J : ℂ) * (χ J q / ((Z J : ℂ) * L ν q + R ν q))
      let terminalCov := Matrix.diagonal fun i : Fin d =>
        if i ∈ Finset.univ.image e then terminal (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))
        else 0
      let W := ∑' j, firstSourceOrdinaryLogCoefficient moment j
      let C₀ := grassmannScalarPart n W
      let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out grid P.shell.p
      let a (i : Fin d) :=
        witnessMovingCompensatingJet P₀ (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
      let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
        bilinearForm d (Matrix.diagonal a))
      let bare := finiteVolumeShellMoment (finiteVolumeBBFGridCovariance Γ τ grid (g 0))
        LinearMap.id LinearMap.id X
      ∀ {m : ℕ} (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
        (hθ : ∀ x, ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1)
        (hτ : ∀ ν x, ‖τ ν x‖ = 1) (κ ρ : ℝ) (cΓ : ℕ → ℝ)
        (hρ : 0 < ρ) (hcΓ : ∀ j, 0 < cΓ j)
        (initial : FiniteVolumeJetChart Γ) (correction : ℕ → FiniteVolumeJetChart Γ)
        (bareLog : ℂ),
      let s j := infraredScale P.shell (j + 1)
      let hs : ∀ j, 0 < s j := fun j => div_pos P.shell.dStar.property (by positivity)
      let ζ j := 1 + M.torusHistory.z (j + 1)
      let shell j ν q := t j ^ 2 * g (j + 1) ν q
      let read j := finiteVolumeBBFGridChartPolynomial Γ P.shell.p τ grid κ ρ (s j)
      let U := witnessGridChartProjectedHistory Γ d τ hτ shell κ ρ s cΓ hρ hs ζ correction initial
      let order j r := finiteVolumeBBFGridOrderChart Γ d τ (shell j) κ ρ (s j) (cΓ j)
        hρ (hs j) (ζ j) (U j + correction j) r
      let vacuum j r := grassmannScalarPart d
        (finiteVolumeBBFGridLogCoefficient (C j) (t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
          (read j (U j + correction j)) r)
      WitnessGridChartBalanced initial →
      (∀ j < J, WitnessGridChartBalanced (correction j)) →
      bare = Complex.exp bareLog • IsNilpotent.exp (read 0 initial) →
      (∀ j < J, read j (correction j) = A j) →
      (∀ j < J, Summable (fun r => ‖order j r‖)) →
      (∀ j < J, Summable (fun r => ‖vacuum j r‖)) →
      let selected := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
        Fin.natAdd S.discarded
      let ψ := (Real.sqrt (T.scale : ℝ) : ℂ) • lastModeGridRestriction selected
      let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let K := bilinearForm 2 (Matrix.diagonal fun ν =>
        lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z J))
      let logRatio := ∑ j ∈ Finset.range J, ∑ i,
        Complex.log (1 + (z j : ℂ) * (if i ∈ Finset.univ.image e then χ j (q i) else 0) *
          L (grid i).1 (q i) / (L (grid i).1 (q i) + R (grid i).1 (q i) / (Z j : ℂ)))
      let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        Dk (S.mode 0) (S.mode 1)
      let fac := (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        (M.torusHistory.Z J / (T.scale : ℂ)) ^ 2 * ΔD
      WitnessGridChartBalanced (U J) ∧
        S.polynomial D β ξ hT cut.cutoff.weights F 0 =
          fac • (Complex.exp (C₀ + logRatio + bareLog + ∑ j ∈ Finset.range J, ∑' r, vacuum j r) •
            (finiteVolumeShellMoment terminalCov LinearMap.id ψ (IsNilpotent.exp (read J (U J))) *
              IsNilpotent.exp K))) := by
  intro J
  obtain ⟨ε, hε, hstep⟩ :=
    S.causalSelectedPolynomial_eq_of_chartReadouts (M := M) hT cut c out ω J hP hχ hNear hActive hq
  refine ⟨ε, hε, ?_⟩
  intro hplateau hratio d grid P₀ V₀ Cuv moment hsum Γ P τ e Z z χ L R g t C A terminal terminalCov
    W C₀ φ a X bare m site hθ hτ κ ρ cΓ hρ hcΓ initial correction bareLog s hs ζ shell read U order vacuum
    hInitial hCorrection hBare hA hOrder hVac selected ψ q K logRatio ΔD fac
  obtain ⟨hBalanced, hRead⟩ := hstep hplateau hratio grid site hθ hτ κ ρ cΓ hρ hcΓ
    initial correction bareLog hInitial hCorrection hBare hA hOrder hVac
  refine ⟨hBalanced, ?_⟩
  have ht : S.scale = (∏ j ∈ Finset.range S.J, M.torusHistory.fieldScale j) *
      (Real.sqrt (T.scale : ℝ) : ℂ) :=
    hScale.trans (M.causalSelectedFieldScale_eq_positiveRoot T.scale S.J).symm
  have hsq : S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J := by
    rw [ht, M.causalSelectedFieldScale_sq]
  have hActual := S.polynomial_atZero_eq_outerGridMoment_of_summable (hT := hT) M F cut c hc
    out grid ω hExternal hP hχ hActive hp hsq hDeleted hsum
  let ψ₀ := (∏ j ∈ Finset.range J, t j) • ψ
  have hψ : S.scale • lastModeGridRestriction selected = ψ₀ := by
    rw [ht]
    exact mul_smul _ _ _
  let initialCov := Matrix.diagonal fun i =>
    if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P 0 (q i) : ℂ) /
      localDispersion P.shell (grid i).1 (q i) else 0
  let K₀ := bilinearForm d (Matrix.diagonal fun i => localDispersion P.shell (grid i).1 (q i))
  change S.polynomial D β ξ hT cut.cutoff.weights F 0 =
    fac • (Complex.exp C₀ • (finiteVolumeShellMoment initialCov LinearMap.id
      (S.scale • lastModeGridRestriction selected) X *
        IsNilpotent.exp (ExteriorAlgebra.map (S.scale • lastModeGridRestriction selected) K₀))) at hActual
  rw [hψ] at hActual
  change Complex.exp C₀ • (finiteVolumeShellMoment initialCov LinearMap.id ψ₀ X *
      IsNilpotent.exp (ExteriorAlgebra.map ψ₀ K₀)) =
    Complex.exp (C₀ + logRatio + bareLog + ∑ j ∈ Finset.range J, ∑' r, vacuum j r) •
      (finiteVolumeShellMoment terminalCov LinearMap.id ψ (IsNilpotent.exp (read J (U J))) *
        IsNilpotent.exp K) at hRead
  rw [hActual, hRead]

end TiltedIsing.Impl.Transfer

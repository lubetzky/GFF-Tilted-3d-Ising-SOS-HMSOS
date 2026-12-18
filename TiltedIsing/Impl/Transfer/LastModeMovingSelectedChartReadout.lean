-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedKinetic

/-! # Exact four-field causal readout of the compensated grid logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Combine the exact causal integration of the compensated ultraviolet
exponential with the chart readout at the same stop. The selected bare
quadratic and both accumulated vacuum contributions appear explicitly
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.causalSelectedPolynomial_eq_of_chartReadouts
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ) {n : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (ω : Fin S.discarded → Fin 2) (J : ℕ)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) :
    ∃ ε : ℝ, 0 < ε ∧
      ((∀ j ≤ J + 1, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      (∀ j < J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
      let P₀ := sourceFastSetup S.family S.member
      let V₀ := witnessSpatialInteraction D β ξ hT cut y c out
      let Cuv := witnessMovingPhysicalSiteCovariance T S.family S.member y
      let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional Cuv) V₀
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
      let initialCov := Matrix.diagonal fun i =>
        if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P 0 (q i) : ℂ) /
          localDispersion P.shell (grid i).1 (q i) else 0
      let K₀ := bilinearForm d (Matrix.diagonal fun i => localDispersion P.shell (grid i).1 (q i))
      let K := bilinearForm 2 (Matrix.diagonal fun ν =>
        lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z J))
      let logRatio := ∑ j ∈ Finset.range J, ∑ i,
        Complex.log (1 + (z j : ℂ) * (if i ∈ Finset.univ.image e then χ j (q i) else 0) *
          L (grid i).1 (q i) / (L (grid i).1 (q i) + R (grid i).1 (q i) / (Z j : ℂ)))
      let ψ₀ := (∏ j ∈ Finset.range J, t j) • ψ
      WitnessGridChartBalanced (U J) ∧
        Complex.exp C₀ • (finiteVolumeShellMoment initialCov LinearMap.id ψ₀ X *
          IsNilpotent.exp (ExteriorAlgebra.map ψ₀ K₀)) =
        Complex.exp (C₀ + logRatio + bareLog + ∑ j ∈ Finset.range J, ∑' r, vacuum j r) •
          (finiteVolumeShellMoment terminalCov LinearMap.id ψ (IsNilpotent.exp (read J (U J))) *
            IsNilpotent.exp K)) := by
  obtain ⟨ε, hε, hPrefix⟩ :=
    S.selectedMoment_eq_causalPrefix_of_smallRatios M ω hP hχ hNear hActive hq
  refine ⟨ε, hε, ?_⟩
  intro hplateau hratio d grid P₀ V₀ Cuv moment Γ P τ e Z z χ L R g t C A terminal terminalCov
    W C₀ φ a X bare m site hθ hτ κ ρ cΓ hρ hcΓ initial correction bareLog s hs ζ shell read U order vacuum
    hInitial hCorrection hBare hA hOrder hVac selected ψ q initialCov K₀ K logRatio ψ₀
  let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
  let hist := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A bare
  let rawK j := bilinearForm d (Matrix.diagonal fun i => L (grid i).1 (q i) +
    R (grid i).1 (q i) / (Z j : ℂ))
  have hrawK₀ : rawK 0 = K₀ := by
    have hZ₀ : (Z 0 : ℂ) = 1 := M.torusHistory.Z_zero
    simp only [rawK, K₀, hZ₀, div_one, R, add_sub_cancel]
  have hbareCoeff : ExteriorAlgebra.map ψ (rawK J) = K :=
    S.causalSelectedKinetic_eq_bareCoefficient M ω hq J grid
  have h := hPrefix J hplateau hratio grid X (Real.sqrt (T.scale : ℝ) : ℂ)
  have hψ₀ : ((∏ j ∈ Finset.range J, t j) * (Real.sqrt (T.scale : ℝ) : ℂ)) •
      lastModeGridRestriction selected = ψ₀ := by
    rw [← smul_smul]
  change finiteVolumeShellMoment initialCov LinearMap.id
      (((∏ j ∈ Finset.range J, t j) * (Real.sqrt (T.scale : ℝ) : ℂ)) • lastModeGridRestriction selected) X *
        IsNilpotent.exp (ExteriorAlgebra.map
          (((∏ j ∈ Finset.range J, t j) * (Real.sqrt (T.scale : ℝ) : ℂ)) •
            lastModeGridRestriction selected) (rawK 0)) =
      Complex.exp logRatio • (finiteVolumeShellMoment terminalCov LinearMap.id ψ (hist J) *
        IsNilpotent.exp (ExteriorAlgebra.map ψ (rawK J))) at h
  rw [hψ₀, hrawK₀, hbareCoeff] at h
  obtain ⟨hBalanced, hRead⟩ := S.causalSelectedMoment_eq_of_chartReadouts (M := M)
    hT cut c out ω J grid site hθ hτ κ ρ cΓ hρ hcΓ initial correction bareLog
    hInitial hCorrection hBare hA hOrder hVac
  change finiteVolumeShellMoment terminalCov LinearMap.id ψ (hist J) =
    Complex.exp (bareLog + ∑ j ∈ Finset.range J, ∑' r, vacuum j r) •
      finiteVolumeShellMoment terminalCov LinearMap.id ψ (IsNilpotent.exp (read J (U J))) at hRead
  refine ⟨hBalanced, ?_⟩
  rw [h, hRead, smul_mul_assoc, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

end TiltedIsing.Impl.Transfer

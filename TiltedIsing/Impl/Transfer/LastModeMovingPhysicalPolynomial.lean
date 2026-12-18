-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingFullGridReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingF54CausalMoment
import TiltedIsing.Impl.Transfer.LastModeMovingSelectedKinetic

/-! # The actual four-field polynomial on the causal grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The original-character stopped polynomial uses the causal grid moment
with the selected bare kinetic exponential restored. The ultraviolet scalar,
absorption ratios, and discarded determinant all multiply this same moment
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.polynomial_atZero_eq_causalGridMoment_of_nonzeroDenominators
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge) (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0)
    {n : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (ω : Fin S.discarded → Fin 2)
    (hExternal : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν))
    (hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (hScale : S.scale = (∏ j ∈ Finset.range S.J, M.torusHistory.fieldScale j) *
      (Real.sqrt (T.scale : ℝ) : ℂ)) :
    ((∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
    LastModePrefixDenominatorsNonzero M S.J →
    ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
    let Γ := torusFirstStepModePeriodLattice T
    let P := M.infrared
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist P.shell.p θ
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let Z := M.bulk.referenceNormalization
    let z j := Z (j + 1) / Z j - 1
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let L i := linearDispersion P.shell (grid i).1 (q i)
    let R i := localDispersion P.shell (grid i).1 (q i) - L i
    let logRatio := ∑ j ∈ Finset.range S.J, ∑ i,
      Complex.log (1 + (z j : ℂ) *
        (if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P (j + 1) (q i) : ℂ) else 0) *
        L i / (L i + R i / (Z j : ℂ)))
    let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk (S.mode 0) (S.mode 1)
    det ≠ 0 →
    let log := S.ultravioletSiteLog β ξ hT cut c out
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U (log j)‖)) →
    let W := ∑' j, log j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid P.shell.p
    let a (i : Fin d) := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal a))
    let G := lastModeCausalGridMoment P Γ θ grid Z z (fun j => Real.sqrt (Z j / Z (j + 1)))
      S.J (Finset.univ.image e) select (Real.sqrt (T.scale : ℝ)) X
    let bare ν := lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z S.J)
    S.polynomial D β ξ hT cut.cutoff.weights F 0 =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
          (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2 * det) •
        (Complex.exp (C₀ + logRatio) •
          (G * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))))) := by
  have hstep := S.selectedMoment_eq_causalPrefix_of_nonzeroDenominators M ω hP hχ hNear hActive hq
  intro hplateau hratio d grid Γ P θ τ e select Z z q L R logRatio det hdet log hsum
    W C₀ φ a X G bare
  have hsq : S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J := by
    rw [hScale, M.causalSelectedFieldScale_sq]
  have hActual := S.polynomial_atZero_eq_outerGridMoment_of_summable M F cut c hc out grid ω
    hExternal hP hχ hActive hp hsq hdet hsum
  let ψ := (Real.sqrt (T.scale : ℝ) : ℂ) • lastModeGridRestriction select
  let initialCov := Matrix.diagonal fun i =>
    if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P 0 (q i) : ℂ) /
      localDispersion P.shell (grid i).1 (q i) else 0
  let K₀ := bilinearForm d (Matrix.diagonal fun i => localDispersion P.shell (grid i).1 (q i))
  let K := bilinearForm d (Matrix.diagonal fun i => L i + R i / (Z S.J : ℂ))
  let fac := (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2 * det
  change S.polynomial D β ξ hT cut.cutoff.weights F 0 =
    fac • (Complex.exp C₀ •
      (finiteVolumeShellMoment initialCov LinearMap.id (S.scale • lastModeGridRestriction select) X *
        IsNilpotent.exp (ExteriorAlgebra.map (S.scale • lastModeGridRestriction select) K₀))) at hActual
  have hread := hstep S.J hplateau hratio grid X (Real.sqrt (T.scale : ℝ))
  dsimp only at hread
  rw [← hScale] at hread
  have hK : ExteriorAlgebra.map ψ K = bilinearForm 2 (Matrix.diagonal bare) :=
    S.causalSelectedKinetic_eq_bareCoefficient M ω hq S.J grid
  have hmoment := S.causalGridMoment_eq_bareThenAbsorbed M ω grid X
  change G = _ at hmoment
  have hindex (j : ℕ) :
      (if j = 0 then 0 else M.bulk.referenceNormalization (j - 1 + 1) /
        M.bulk.referenceNormalization (j - 1) - 1) =
      (if j = 0 then 0 else M.bulk.referenceNormalization j /
        M.bulk.referenceNormalization (j - 1) - 1) := by
    cases j <;> simp
  have hfield (j : ℕ) : M.torusHistory.fieldScale j =
      (Real.sqrt (Z j / Z (j + 1)) : ℂ) := rfl
  simp only [hindex, hfield, Complex.ofReal_eq_zero] at hread
  dsimp only at hmoment
  change _ = Complex.exp logRatio • (_ * IsNilpotent.exp (ExteriorAlgebra.map ψ K)) at hread
  rw [← hmoment, hK] at hread
  have hK₀ : bilinearForm d (Matrix.diagonal fun i => L i + R i / (Z 0 : ℂ)) = K₀ := by
    have hZ₀ : (Z 0 : ℂ) = 1 := M.torusHistory.Z_zero
    simp [hZ₀, L, R, K₀]
  rw [hK₀] at hread
  rw [hActual, hread]
  simp only [Complex.exp_add, smul_smul, mul_assoc, fac]

set_option backward.isDefEq.respectTransparency false in
/-- Specialize the exact physical readout to the fixed-symbol ratio threshold. -/
theorem LastModeMovingCoordinates.polynomial_atZero_eq_causalGridMoment_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge) (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0)
    {n : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (ω : Fin S.discarded → Fin 2)
    (hExternal : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν))
    (hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (hScale : S.scale = (∏ j ∈ Finset.range S.J, M.torusHistory.fieldScale j) *
      (Real.sqrt (T.scale : ℝ) : ℂ)) :
    ∃ ε : ℝ, 0 < ε ∧
    ((∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
    (∀ j < S.J, |M.bulk.referenceNormalization (j + 1) /
      M.bulk.referenceNormalization j - 1| ≤ ε) →
    ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
    let Γ := torusFirstStepModePeriodLattice T
    let P := M.infrared
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist P.shell.p θ
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let Z := M.bulk.referenceNormalization
    let z j := Z (j + 1) / Z j - 1
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let L i := linearDispersion P.shell (grid i).1 (q i)
    let R i := localDispersion P.shell (grid i).1 (q i) - L i
    let logRatio := ∑ j ∈ Finset.range S.J, ∑ i,
      Complex.log (1 + (z j : ℂ) *
        (if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P (j + 1) (q i) : ℂ) else 0) *
        L i / (L i + R i / (Z j : ℂ)))
    let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk (S.mode 0) (S.mode 1)
    det ≠ 0 →
    let log := S.ultravioletSiteLog β ξ hT cut c out
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U (log j)‖)) →
    let W := ∑' j, log j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid P.shell.p
    let a (i : Fin d) := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal a))
    let G := lastModeCausalGridMoment P Γ θ grid Z z (fun j => Real.sqrt (Z j / Z (j + 1)))
      S.J (Finset.univ.image e) select (Real.sqrt (T.scale : ℝ)) X
    let bare ν := lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z S.J)
    S.polynomial D β ξ hT cut.cutoff.weights F 0 =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
          (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2 * det) •
        (Complex.exp (C₀ + logRatio) •
          (G * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))))) := by
  obtain ⟨ε, hε, hden⟩ := M.prefixDenominatorsNonzero_of_smallRatios
  refine ⟨ε, hε, ?_⟩
  intro hplateau hr
  exact S.polynomial_atZero_eq_causalGridMoment_of_nonzeroDenominators M F cut c hc
    out ω hExternal hP hχ hNear hActive hq hp hScale hplateau (hden S.J hr)

end TiltedIsing.Impl.Transfer

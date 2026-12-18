-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalPolynomial
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments

/-! # Interaction readout of the original-character stopped polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The exponential of the connected two-pair action has scalar one. -/
theorem grassmannScalarPart_lastModeExp (x y z : ℂ) :
    grassmannScalarPart 2 (NormedSpace.exp (x • pair 0 0 + y • pair 1 1 +
      z • (pair 0 0 * pair 1 1) : Algebra 2)) = 1 := by
  let H : Algebra 2 := x • pair 0 0 + y • pair 1 1 + z • (pair 0 0 * pair 1 1)
  let aug : Algebra 2 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hp₀ : aug (pair 0 0) = 0 := by simp [aug, pair, psiB, psiW, ExteriorAlgebra.algebraMapInv]
  have hp₁ : aug (pair 1 1) = 0 := by simp [aug, pair, psiB, psiW, ExteriorAlgebra.algebraMapInv]
  have hzero : aug H = 0 := by simp [H, hp₀, hp₁]
  rw [grassmannScalarPart_eq_augmentation]
  change aug (NormedSpace.exp H) = 1
  rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) aug
    aug.toLinearMap.continuous_of_finiteDimensional H
    (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top H 0),
    hzero, NormedSpace.exp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Transfer the connected terminal readout to the actual finite-volume
polynomial including the selected bare kinetic term. Its prefactor is
the scalar of that polynomial, so it can be evaluated independently by
the stopped-history quadrature (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.polynomial_atZero_action_of_nonzeroDenominators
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
    ∀ (C : ℝ) (Vvac : ℂ),
      (∃ uPlus uMinus v : ℂ, ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ C * δ ∧
        G * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) =
          Complex.exp Vvac • NormedSpace.exp ((bare 0 + uPlus) • pair 0 0 +
            (bare 1 + uMinus) • pair 1 1 + v • (pair 0 0 * pair 1 1))) →
      ∃ uPlus uMinus v : ℂ, ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ C * δ ∧
        let H : Algebra 2 := (bare 0 + uPlus) • pair 0 0 +
          (bare 1 + uMinus) • pair 1 1 + v • (pair 0 0 * pair 1 1)
        let P := S.polynomial D β ξ hT cut.cutoff.weights F 0
        P = grassmannScalarPart 2 P • NormedSpace.exp H) := by
  have hP := S.polynomial_atZero_eq_causalGridMoment_of_nonzeroDenominators
    (D := D) (ξ := ξ) (hT := hT) M F cut c hc out ω hExternal hP hχ hNear hActive hq hp hScale
  intro hplateau hratio d grid Γ P θ τ e select Z z q L R logRatio det hdet log hsum
    W C₀ φ a X G bare C Vvac hRead
  obtain ⟨uPlus, uMinus, v, hu, hRead⟩ := hRead
  let H : Algebra 2 := (bare 0 + uPlus) • pair 0 0 +
    (bare 1 + uMinus) • pair 1 1 + v • (pair 0 0 * pair 1 1)
  change G * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) =
    Complex.exp Vvac • NormedSpace.exp H at hRead
  have hactual := hP hplateau hratio grid hdet hsum
  let fac := (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2 * det
  change S.polynomial D β ξ hT cut.cutoff.weights F 0 = fac •
    (Complex.exp (C₀ + logRatio) •
      (G * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)))) at hactual
  rw [hRead, smul_smul, smul_smul] at hactual
  have hScalar : grassmannScalarPart 2 (NormedSpace.exp H) = 1 :=
    grassmannScalarPart_lastModeExp _ _ _
  refine ⟨uPlus, uMinus, v, hu, ?_⟩
  change S.polynomial D β ξ hT cut.cutoff.weights F 0 =
    grassmannScalarPart 2 (S.polynomial D β ξ hT cut.cutoff.weights F 0) • NormedSpace.exp H
  rw [hactual, map_smul, hScalar, smul_eq_mul, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Specialize the exact physical readout to the fixed-symbol ratio threshold. -/
theorem LastModeMovingCoordinates.polynomial_atZero_action_of_causalGridReadout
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
    ∀ (C : ℝ) (Vvac : ℂ),
      (∃ uPlus uMinus v : ℂ, ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ C * δ ∧
        G * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) =
          Complex.exp Vvac • NormedSpace.exp ((bare 0 + uPlus) • pair 0 0 +
            (bare 1 + uMinus) • pair 1 1 + v • (pair 0 0 * pair 1 1))) →
      ∃ uPlus uMinus v : ℂ, ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ C * δ ∧
        let H : Algebra 2 := (bare 0 + uPlus) • pair 0 0 +
          (bare 1 + uMinus) • pair 1 1 + v • (pair 0 0 * pair 1 1)
        let P := S.polynomial D β ξ hT cut.cutoff.weights F 0
        P = grassmannScalarPart 2 P • NormedSpace.exp H) := by
  obtain ⟨ε, hε, hden⟩ := M.prefixDenominatorsNonzero_of_smallRatios
  refine ⟨ε, hε, ?_⟩
  intro hplateau hr
  exact S.polynomial_atZero_action_of_nonzeroDenominators M F cut c hc
    out ω hExternal hP hχ hNear hActive hq hp hScale hplateau (hden S.J hr)

end TiltedIsing.Impl.Transfer

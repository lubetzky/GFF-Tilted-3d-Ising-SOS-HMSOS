-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedReadoutSum
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatingChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletDualShell
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import Mathlib.Tactic

/-! # Compensated reflected readout on the active bare annulus -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped Classical ComplexConjugate FirstSourceGaussianBanach

private theorem ultravioletRestriction_comp_dual {d m : ℕ} (e : Fin m → Fin d) :
    (lastModeGridRestriction e).comp (firstBulkDualGeneratorMap d) =
      (firstBulkDualGeneratorMap m).comp (lastModeGridRestriction e) := by
  apply (Pi.basisFun ℂ (Fin (2 * d))).ext
  intro j
  obtain ⟨i, rfl⟩ := (colorSumEquiv d).surjective j
  cases i with
  | inl i =>
    rw [Pi.basisFun_apply, colorSumEquiv_inl]
    change lastModeGridRestriction e (firstBulkDualGeneratorMap d (blackVector i)) =
      firstBulkDualGeneratorMap m (lastModeGridRestriction e (blackVector i))
    simp only [lastModeGridRestriction, firstBulkDualGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white, firstStepGaussianLinearGeneratorMap_black,
      map_sum, map_smul]
  | inr i =>
    rw [Pi.basisFun_apply, colorSumEquiv_inr]
    change lastModeGridRestriction e (firstBulkDualGeneratorMap d (whiteVector i)) =
      firstBulkDualGeneratorMap m (lastModeGridRestriction e (whiteVector i))
    simp only [lastModeGridRestriction, firstBulkDualGeneratorMap_white,
      firstStepGaussianLinearGeneratorMap_white, firstStepGaussianLinearGeneratorMap_black,
      map_sum, map_smul, map_neg, smul_neg, Finset.sum_neg_distrib]

set_option backward.isDefEq.respectTransparency false in
/-- The compensated chart in the reflected comparison integrates on the
same active bare annulus as the physical ultraviolet polynomial. On the
conjugated grid, the shell moment is the signed dual of the moment at
the entrywise conjugate original covariance with the conjugate sampled
quadratic compensation (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletSignedReflection_activeBareMoment
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (S' : LastModeMovingCoordinates T (fun i => conj (y i)))
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (hS : sourceFastSetup S.family S.member = M.physical)
    (hS' : sourceFastSetup S'.family S'.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d n m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin n ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (e : Fin m ↪ Fin n) (κ ρ : ℝ) (hρ : 0 < ρ) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let s := infraredScale M.infrared.shell 0
    let hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
    let y' (i : Fin 3) := conj (y i)
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let θ' := (torusFirstStepOrientationCharacter y')⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let τ' := finiteVolumeBBFFlavorTwist p θ'
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) →
    (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (finiteVolumeBBFGridMomentum Γ τ (grid (e i)))) →
    ∀ hτ' : ∀ v z, ‖τ' v z‖ = 1,
    let b j := !(out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let W := ∑' j, log j
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    let rows := lastModeUltravioletRelativeRows Γ τ'
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x coeff))
    let chart := finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows
      (lastMode_ultravioletRelativeRows_finite Γ τ' κ ρ s b x coeff)
    let comp := lastMode_compensatingChart Γ τ' κ ρ s M.physical
    let proj := witnessGridChartAlternating Γ τ' hτ' κ ρ s hρ hs
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ' grid' κ ρ s
    let restrict := ExteriorAlgebra.map (lastModeGridRestriction e)
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p
    let V := restrict (ExteriorAlgebra.map φ (W - grassmannScalarPart d W • 1))
    let g := criticalMatchingShell (criticalHalfCutoff M.infrared)
      (adaptedInfraredCutoff M.infrared 0) false
    let C := (finiteVolumeBBFGridCovariance Γ τ grid g).submatrix e e
    let C' := (finiteVolumeBBFGridCovariance Γ τ' grid' g).submatrix e e
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid (e i)).2⁻¹)
    let B := bilinearForm m (Matrix.diagonal fun i => conj (a i))
    finiteVolumeShellMoment C' LinearMap.id LinearMap.id
        (NormedSpace.exp (restrict (read (proj (chart + comp))))) =
      ExteriorAlgebra.map (firstBulkDualGeneratorMap m)
        (finiteVolumeShellMoment (C.map conj) LinearMap.id LinearMap.id (NormedSpace.exp (V + B))) := by
  intro Γ p s hs y' grid' θ θ' τ τ' log hlog hactive hτ' b x W coeff rows chart comp proj read restrict
    φ V g C C' a B
  have hθ : θ' = θ⁻¹ := by
    change (torusFirstStepOrientationCharacter y')⁻¹ = θ⁻¹
    rw [lastMode_ultravioletOrientationCharacter_conj y h₀ h₁ h₂]
  have hθunit (z : ℤ × ℤ) : ‖θ' z‖ = 1 := by
    change ‖(torusFirstStepOrientationCharacter y')⁻¹ z‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hactive' (i : Fin m) :
      0 < adaptedInfraredCutoff M.infrared 0 (finiteVolumeBBFGridMomentum Γ τ' (grid' (e i))) := by
    change 0 < adaptedInfraredCutoff M.infrared 0
      (finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ')
        (criticalFermiExchange (grid (e i)).1, (grid (e i)).2⁻¹))
    rw [hθ]
    exact (lastMode_ultravioletReflectedGrid_compensatingJet
      M.infrared M.physical Γ θ (grid (e i)).1 (grid (e i)).2 (hactive i)).1
  have hread := S.ultravioletSignedReflection_chart_tsum hβ hξ h₀ h₁ h₂ hT cut r
    out grid p κ ρ s hρ hs hlog
  have hcomp := S'.compensatingForm_eq_activeOnsiteChart M hS' hχ grid' e κ ρ s hρ hs hactive'
  have hA := S.ultravioletReflectedGrid_compensatingForm M y h₀ h₁ h₂ S' hS hS' hχ grid e hactive
  have hB : restrict (read comp) = B := by
    refine hcomp.2.symm.trans ?_
    rw [lastModeGridRestriction_diagonal _ e.injective]
    change bilinearForm m (Matrix.diagonal fun i =>
      witnessMovingCompensatingJet (sourceFastSetup S'.family S'.member)
        (torusFirstStepActualModeMomentum y' (grid' (e i)).2⁻¹)) = B
    rw [hA, lastMode_causalGridDiagonal_colourExchange]
    simp only [neg_neg, B, a]
  have hproj : read (proj (chart + comp)) = read (chart + comp) :=
    witnessGridChartAlternating_polynomial_eq Γ p θ' hθunit grid' κ ρ s hρ hs (chart + comp)
      ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs _).mp (hread.1.add hcomp.1)) hτ'
  have hadd : read (chart + comp) = read chart + read comp :=
    finiteVolumeBBFGridChartPolynomial_add Γ p τ' grid' κ ρ s chart comp
  have hV : restrict (read chart) = ExteriorAlgebra.map (firstBulkDualGeneratorMap m) V := by
    change restrict (finiteVolumeBBFGridChartPolynomial Γ p τ' grid' κ ρ s chart) = _
    rw [hread.2]
    dsimp only [V, restrict]
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, ← LinearMap.comp_assoc, ultravioletRestriction_comp_dual,
      LinearMap.comp_assoc]
    conv_rhs => rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rw [LinearMap.comp_assoc]
  have hC : finiteVolumeBBFGridCovariance Γ τ' grid' g =
      (finiteVolumeBBFGridCovariance Γ τ grid g).map conj :=
    lastMode_ultravioletReflectedGrid_bareCovariance M.infrared T y h₀ h₁ h₂ grid
  have htranspose : C'.transpose = C.map conj := by
    unfold C C'
    rw [hC]
    ext i j
    change conj (finiteVolumeBBFGridCovariance Γ τ grid g (e j) (e i)) =
      conj (finiteVolumeBBFGridCovariance Γ τ grid g (e i) (e j))
    have hd : (finiteVolumeBBFGridCovariance Γ τ grid g).transpose =
        finiteVolumeBBFGridCovariance Γ τ grid g := Matrix.diagonal_transpose _
    exact congrArg conj (congrFun (congrFun hd (e i)) (e j))
  rw [hproj, hadd, map_add, hV, hB]
  simpa only [map_one, mul_one, htranspose, B] using
    lastMode_ultravioletDualShellMoment C' V 1 (fun i => conj (a i))

end TiltedIsing.Impl.Transfer

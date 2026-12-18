-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminalBound
public import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminalGeometry
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTerminalGrid
import Mathlib.Tactic

/-! # Uniform terminal data for the marked sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The selected
and discarded modes of the unmarked sampled stop satisfy the marked
response's terminal bounds. Keep the discarded covariance in the
outgoing field units and the two selected legs in the base torus units.
Shape, cutoff and chart bounds precede the mode-count cap and all operator
constants. The same finite embedding is used in every inequality. -/
theorem LastModeMovingCoordinates.sampledWitnessStopGeometry_of_commonBounds
    (H lo hi I c : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 0 ≤ I) (hc : 0 < c)
    (C : JetFlowConstants) :
    ∃ (b : ℕ) (Lcap B K : ℝ), 1 ≤ Lcap ∧ 0 ≤ B ∧ 0 ≤ K ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
    ∀ (Z : ℝ), 0 < Z → ∀ (a : ℂ), ‖a‖ ≤ 2 →
    ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
    rgTorusShapeNorm T ≤ H →
    let J := S.J + 1
    let s := infraredScale D.shell J
    lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
    (∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) →
    (∀ ν, adaptedInfraredCutoff D J (S.q ν) = 1) →
    (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection (D.shell.p ν)) (S.mode ν)) →
    (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D J q ≠ 0 →
      c * Z * momentumNorm q ≤ ‖(Z : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
    ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let momentum i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := coefficientRgRetainedCutoffModes D J momentum
    let eigen (ν : Fin 2) (q : ℝ × ℝ) :=
      (Z : ℂ) * ((adaptedInfraredCutoff D J q : ℂ) /
        ((Z : ℂ) * linearDispersion D.shell ν q +
          (localDispersion D.shell ν q - linearDispersion D.shell ν q)))
    let mask := Finset.univ.image (grid.symm ∘ S.discardedGridEmbedding ω)
    let v i := a ^ 2 * if i ∈ mask then eigen (grid i).1 (momentum i) else 0
    let g i := eigen (ω i) (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i)))
    let discarded := Finset.univ.filter (fun i => g i ≠ 0)
    let e : Fin discarded.card ↪ Fin S.discarded :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩
    let E := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
    let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘ Fin.natAdd S.discarded
    let r := (Real.sqrt (T.scale : ℝ) : ℂ)
    let gTerminal (i : Fin discarded.card) := a ^ 2 * (g (e i) / (T.scale : ℂ))
    discarded.card ≤ b ∧
      (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → v i = 0) ∧
      (∀ i, i ∉ active → v i = 0) ∧
      (∀ i, ‖gTerminal i‖ ≤ B) ∧
      (∀ i, r ^ 2 * gTerminal i = v (E (Fin.castAdd 2 i))) ∧
      (∀ i, E i ∈ active) ∧ E ∘ Fin.natAdd discarded.card = select ∧
      (∀ i j, |jetMomentumCoordinate (momentum (E i)) j| ≤ Lcap * s) ∧
      ∀ U : FiniteVolumeJetChart Γ, WitnessGridChartBalanced U →
        ‖ExteriorAlgebra.map ((diracScalarGeneratorMap r id id).comp (lastModeGridRestriction E))
          (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid (C.κ / 2) C.ρ s U)‖ ≤ K * ‖U‖ := by
  obtain ⟨b, Lcap, hLcap, hgeom⟩ := lastMode_sampledTerminalGeometry_of_inverseBound H hi I hH hhi hI
  obtain ⟨K, hK, hread⟩ := lastMode_sampledTerminalReadout_le_of_inverseBound H lo hi I hH hlo hhi hI C
  let B := 4 * (2 * H / (c * Real.pi))
  refine ⟨b, Lcap, B, K, hLcap, by positivity, hK, ?_⟩
  intro D hInv Z hZ a ha T y S hT J s hloStop hhiStop hq hplateau hnear hden ω d grid Γ τ momentum
    active eigen mask v g discarded e E select r gTerminal
  have hp :
      ∀ ν, adaptedInfraredCutoff D J (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) = 1 := by
    intro ν
    rw [← hq ν]
    exact hplateau ν
  have hGeometry := hgeom D hInv Z S hT hhiStop hp ω grid
  obtain ⟨hactive, hsupp, hmem, hdiag, hselect, _⟩ :=
    S.terminalRestriction_of_cutoffPlateau D (Z : ℂ) ω hq hplateau grid
  refine ⟨hGeometry.1, ?_, ?_, ?_, ?_, hmem, hselect, hGeometry.2, ?_⟩
  · intro i hi
    change a ^ 2 * (if i ∈ mask then eigen (grid i).1 (momentum i) else 0) = 0
    rw [show (if i ∈ mask then eigen (grid i).1 (momentum i) else 0) = 0 from hsupp i hi, mul_zero]
  · intro i hi
    change a ^ 2 * (if i ∈ mask then eigen (grid i).1 (momentum i) else 0) = 0
    rw [show (if i ∈ mask then eigen (grid i).1 (momentum i) else 0) = 0 from hactive i hi, mul_zero]
  · intro i
    have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    have hg : ‖g (e i) / (T.scale : ℂ)‖ ≤ 2 * H / (c * Real.pi) := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN]
      exact lastMode_terminalCovariance_le_of_activeDenominator hH hc D Z hZ J hden S hT hnear
        (e i) (ω (e i))
    dsimp only [gTerminal, B]
    rw [norm_mul, norm_pow]
    exact mul_le_mul (by nlinarith [norm_nonneg a]) hg (norm_nonneg _) (by norm_num)
  · intro i
    have hr : r ^ 2 = (T.scale : ℂ) := by
      dsimp only [r]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      norm_cast
    have hN : (T.scale : ℂ) ≠ 0 := by exact_mod_cast T.scale.ne_zero
    change r ^ 2 * (a ^ 2 * (g (e i) / (T.scale : ℂ))) =
      a ^ 2 * if E (Fin.castAdd 2 i) ∈ mask then eigen (grid (E (Fin.castAdd 2 i))).1
        (momentum (E (Fin.castAdd 2 i))) else 0
    rw [show (if E (Fin.castAdd 2 i) ∈ mask then eigen (grid (E (Fin.castAdd 2 i))).1
      (momentum (E (Fin.castAdd 2 i))) else 0) = g (e i) from hdiag i, hr]
    field_simp [hN]
  · intro U hU
    simpa only [one_smul, ExteriorAlgebra.map_id, AlgHom.id_apply] using
      hread D hInv Z 1 (by norm_num) S hT hloStop hhiStop hp ω grid U hU

end TiltedIsing.Impl.Transfer

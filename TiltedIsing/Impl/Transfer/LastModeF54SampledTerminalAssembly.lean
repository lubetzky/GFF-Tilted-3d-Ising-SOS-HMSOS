-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminalScalar
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalCoefficients
import Mathlib.Tactic

/-! # Uniform terminal logarithm and action of the physical sampled prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Apply the common terminal bounds to the actual chart of a sampled
history. Its last field change and its terminal covariance use the same
canonical normalization. Both estimates precede the chart, stop and twist
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledTerminalReadout_of_uniformHistory
    (H lo hi I c K : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 0 ≤ I)
    (hc : 0 < c) (hK : 0 ≤ K) (C : JetFlowConstants) :
    ∃ δmax Cterm : ℝ, 0 < δmax ∧ 0 < Cterm ∧
      ∀ (D : AdaptedInfraredCutoffData) (Hflow : SourceCriticalHistory),
      ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
      (∀ j, 0 < R.Z j) → (∀ j, |R.z (j + 1)| ≤ 1 / 4) →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      let s := infraredScale D.shell (S.J + 1)
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
      (∀ ν, adaptedInfraredCutoff D (S.J + 1)
        (physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν))))
          (D.shell.p ν)) = 1) →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν)) →
      (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D (S.J + 1) q ≠ 0 →
        c * R.Z S.J * momentumNorm q ≤ ‖(R.Z S.J : ℂ) * linearDispersion D.shell ν q +
          (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
      ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
      let Z := R.Z S.J
      let a := ((Real.sqrt (Z / R.Z (S.J + 1)) : ℝ) : ℂ)⁻¹
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      ∀ (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δmax → ‖U‖ ≤ K * δ →
      let q i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
      let L i := linearDispersion D.shell (ω i) (q i)
      let R i := localDispersion D.shell (ω i) (q i) - L i
      let g i := (Z : ℂ) * ((adaptedInfraredCutoff D (S.J + 1) (q i) : ℂ) /
        ((Z : ℂ) * L i + R i))
      let active := Finset.univ.filter (fun i => g i ≠ 0)
      let e : Fin active.card ↪ Fin S.discarded :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm.toEmbedding.trans
          ⟨Subtype.val, Subtype.val_injective⟩
      let E := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
      let k := active.card + 2
      let Y := ExteriorAlgebra.map
        ((diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id).comp
          (lastModeGridRestriction E))
        (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid (C.κ / 2) C.ρ s U)
      let Y' := ExteriorAlgebra.map
        (a • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)) Y
      let terminal := finiteVolumeShellMoment (Matrix.diagonal fun i => g (e i) / (T.scale : ℂ))
        (lastModeGridRestriction (Fin.castAdd 2 : Fin active.card → Fin k))
        (lastModeGridRestriction (Fin.natAdd active.card : Fin 2 → Fin k))
        (IsNilpotent.exp Y')
      let z := grassmannScalarPart 2 terminal
      Complex.exp (Complex.log z) = z ∧ ‖Complex.log z‖ ≤ Cterm * δ ∧
        z ≠ 0 ∧ ‖finiteVolumeConnectedInteraction (z⁻¹ • terminal)‖ ≤ Cterm * δ ∧
        terminal = z • 1 + (monomialBasis 2).coord {0, 2} terminal • pair 0 0 +
          (monomialBasis 2).coord {1, 3} terminal • pair 1 1 -
          (monomialBasis 2).coord Finset.univ terminal • (pair 0 0 * pair 1 1) := by
  obtain ⟨B, hB, hread⟩ := lastMode_sampledTerminalReadout_le_of_inverseBound H lo hi I
    hH hlo hhi hI C
  obtain ⟨η, A, hη, hA, hterminal⟩ :=
    lastMode_sampledTerminalScalar_and_action_of_commonBounds hH hhi hI hc
  let B' := max 1 (B * K)
  have hB' : 0 < B' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨η / (2 * B'), A * B', div_pos hη (by positivity), mul_pos hA hB', ?_⟩
  intro D Hflow hInv R hZ hz T y S hshape s hloStop hhiStop hplateau hnear hden ω d grid
    Z a Γ τ U hU δ hδ hδmax hUbound q L rem g active e E k Y Y' terminal z
  have hRatio : Z / R.Z (S.J + 1) = (1 + R.z (S.J + 1))⁻¹ := by
    change R.Z S.J / R.Z (S.J + 1) = _
    rw [(R.step S.J).2, div_mul_eq_div_div, div_self (hZ S.J).ne', one_div]
  have ha : ‖a‖ ≤ 2 := by
    change ‖((Real.sqrt (Z / R.Z (S.J + 1)) : ℝ) : ℂ)⁻¹‖ ≤ 2
    rw [hRatio, Real.sqrt_inv, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_inv]
    exact (Real.sqrt_le_left (by norm_num)).2 (by linarith [(abs_le.mp (hz S.J)).2])
  have hYnorm : ‖Y'‖ ≤ B' * δ := by
    refine (hread D hInv Z a ha S hshape hloStop hhiStop hplateau ω grid U hU).trans ?_
    calc
      _ ≤ B * (K * δ) := mul_le_mul_of_nonneg_left hUbound hB
      _ = B * K * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  have hYsmall : ‖Y'‖ < η := hYnorm.trans_lt (by
    have hb := (le_div_iff₀ (show 0 < 2 * B' by positivity)).mp hδmax
    linarith only [hb, hη])
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hnil := (witnessGridChartPolynomial_even_nilpotent Γ D.shell.p τ grid
    (C.κ / 2) C.ρ s hρ hs U hU).2
  have hnil' : IsNilpotent Y' := (hnil.map (ExteriorAlgebra.map
    ((diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id).comp
      (lastModeGridRestriction E)))).map
        (ExteriorAlgebra.map (a • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)))
  obtain ⟨_, hexp, hlog, hne, hconn⟩ := hterminal D hInv Z (hZ S.J) S hshape hhiStop
    hnear hden ω Y' hnil' hYsmall
  refine ⟨hexp, hlog.trans ?_, hne, hconn.trans ?_, ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hYnorm hA.le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hYnorm hA.le
  let S' := { S with q := fun ν => physicalTorusChartDifference (S.momentum
    (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν) }
  let read := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid (C.κ / 2) C.ρ s U
  have hreadEq := (S'.terminalMoment_eq_boundedReadout_of_cutoffPlateau
    D (Z : ℂ) a ω (fun _ => rfl) hplateau grid (IsNilpotent.exp read)).2.2
  let Q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
  let v i := if i ∈ Finset.univ.image (grid.symm ∘ S.discardedGridEmbedding ω) then
    let l := linearDispersion D.shell (grid i).1 (Q i)
    (Z : ℂ) * ((adaptedInfraredCutoff D (S.J + 1) (Q i) : ℂ) /
      ((Z : ℂ) * l + (localDispersion D.shell (grid i).1 (Q i) - l)))
    else 0
  let select := (grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _)) ∘
    Fin.natAdd S.discarded
  let r := (Real.sqrt (T.scale : ℝ) : ℂ)
  let Ymap := (diracScalarGeneratorMap r id id).comp (lastModeGridRestriction E)
  let Fmap := a • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)
  have hterm : finiteVolumeShellMoment (a ^ 2 • Matrix.diagonal v) LinearMap.id
      ((r • lastModeGridRestriction select).comp
        (a • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)))
      (IsNilpotent.exp read) = terminal := by
    refine hreadEq.trans ?_
    change finiteVolumeShellMoment _ _ _
      (ExteriorAlgebra.map Fmap (ExteriorAlgebra.map Ymap (IsNilpotent.exp read))) = _
    rw [IsNilpotent.map_exp hnil, IsNilpotent.map_exp (hnil.map _)]
    rfl
  have hθ (x : ℤ × ℤ) : ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1 := by
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hshape' := S.terminalChart_polynomial_eq_scalar_add_pairs ω D.shell.p hθ grid
    (C.κ / 2) C.ρ s hρ hs U hU (fun i => a ^ 2 * v i) (r * a)
  have hcov : a ^ 2 • Matrix.diagonal v = Matrix.diagonal (fun i => a ^ 2 * v i) := by
    rw [← Matrix.diagonal_smul]
    rfl
  have hfield : (r • lastModeGridRestriction select).comp
      (a • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) =
      (r * a) • lastModeGridRestriction select := by
    rw [LinearMap.comp_smul, LinearMap.comp_id, smul_smul, mul_comm a r]
  rw [hcov, hfield] at hterm
  dsimp only [z]
  exact hterm ▸ hshape'

end TiltedIsing.Impl.Transfer

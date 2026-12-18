-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54SampledTerminalReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingF54SampledTerminalScale
public import TiltedIsing.Impl.Transfer.LastModeMovingF54CausalMoment
import TiltedIsing.Impl.Transfer.LastModeMovingF54SampledWinding
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalCoefficients
import Mathlib.Tactic

/-! # Sampled winding and the bounded terminal moment at the same stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The bare annulus and the `S.J` absorptions end at the same terminal
grid as the physical stop. The exact moment uses the sampled vacuum prefix
and reads the same causal grid moment as the reflection identity. The rescaled
interaction is uniformly small on the selected and discarded
terminal modes (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54SampledTerminalMoment_of_shellComparison
    (F : DressedDispersionSourceExactZeroFamily) (H lo hi : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (C : JetFlowConstants) (c c' M₀ B : ℝ)
    (hc' : 0 < c') (hcc' : c' < c) (hM₀ : 0 ≤ M₀) (hB : 0 ≤ B) :
    ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧
    ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
    LastModeF54ShellBudgetAt M H lo C →
    ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
    rgTorusShapeNorm T ≤ H →
    let J := S.J + 1
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    lo ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J →
    (T.scale : ℝ) * infraredScale M.infrared.shell J ≤ hi →
    (∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) →
    (∀ ν, adaptedInfraredCutoff M.infrared J (S.q ν) = 1) →
    ∀ (ω : Fin S.discarded → Fin 2),
    let Γ := torusFirstStepModePeriodLattice T
    let D := M.infrared
    let Z := M.bulk.referenceNormalization
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    let t := M.torusHistory.fieldScale
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s j := infraredScale D.shell j
    let ζ j := (Z (j + 1) : ℂ) / (Z j : ℂ)
    let κ := C.κ / 2
    let cGram := C.cΓ
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) {d m : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
      (_site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (U₀ : FiniteVolumeJetChart Γ) (sampled rawBulk : ℕ → FiniteVolumeJetChart Γ),
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1))
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ (s (j + 1))
            (M.torusHistory.z (j + 1) / (1 + M.torusHistory.z (j + 1))))
    let order j X r := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram
      hρ (hs j) (ζ j) X r
    let alt j := witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j))
    let shift j := sampled (j + 1) - rawBulk j
    let N : ℝ := T.scale
    let U := lastModeSampledChartHistory Γ d τ hτ g κ C.ρ s (fun _ => cGram) hρ hs ζ A shift U₀
    WitnessGridChartBalanced U₀ →
    (∀ j < J, WitnessGridChartBalanced (shift j)) →
    0 ≤ δ → δ ≤ ε →
    (∀ j < J, ‖sampled j + A j‖ ≤ M₀ * δ) → ‖sampled J‖ ≤ M₀ * δ →
    ‖U₀ - sampled 0‖ ≤ B * δ * Real.exp (-c * Real.sqrt (N * s 0)) →
    (∀ j < J, ‖alt j (∑' r, order j (sampled j + A j) r) - rawBulk j‖ ≤
      B * δ * Real.exp (-c * Real.sqrt (N * s (j + 1)))) →
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s j)
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
      t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let vac j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let cut j i := adaptedInfraredCutoff D j (q i)
    let active j := Finset.univ.filter (fun i : Fin d => cut j i ≠ 0)
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    (∀ j < J, E (j + 1) (read (j + 1) (shift j)) = 0) →
    ∀ X : Algebra d, E 0 X = E 0 (IsNilpotent.exp (read 0 U₀)) →
    let Zstop := (M.bulk.referenceNormalization S.J : ℂ)
    let eigen (ν : Fin 2) (k : ℝ × ℝ) :=
      Zstop * ((adaptedInfraredCutoff D (S.J + 1) k : ℂ) /
        (Zstop * linearDispersion D.shell ν k + (localDispersion D.shell ν k - linearDispersion D.shell ν k)))
    let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
    let q₀ i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let gStop i := eigen (ω i) (q₀ i)
    let discarded := Finset.univ.filter (fun i => gStop i ≠ 0)
    let e : Fin discarded.card ↪ Fin S.discarded :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩
    let terminalEmbedding := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
    let k := discarded.card + 2
    let r := (Real.sqrt (T.scale : ℝ) : ℂ)
    let invField := (M.torusHistory.fieldScale S.J)⁻¹
    let Y := ExteriorAlgebra.map
      ((diracScalarGeneratorMap r id id).comp (lastModeGridRestriction terminalEmbedding)) (read J (U J))
    let Y' := ExteriorAlgebra.map (invField • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)) Y
    let select := (grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _)) ∘
      Fin.natAdd S.discarded
    let terminal := finiteVolumeShellMoment (Matrix.diagonal (fun i => gStop (e i) / (T.scale : ℂ)))
      (lastModeGridRestriction (Fin.castAdd 2 : Fin discarded.card → Fin k))
      (lastModeGridRestriction (Fin.natAdd discarded.card : Fin 2 → Fin k))
      (IsNilpotent.exp Y')
    ‖Y'‖ ≤ K * δ ∧ IsNilpotent Y' ∧
    (∀ j < J, Summable (fun r => ‖vac j r‖)) ∧
    (terminal = grassmannScalarPart 2 terminal • 1 +
      (monomialBasis 2).coord {0, 2} terminal • pair 0 0 +
      (monomialBasis 2).coord {1, 3} terminal • pair 1 1 -
      (monomialBasis 2).coord Finset.univ terminal • (pair 0 0 * pair 1 1)) ∧
    lastModeCausalGridMoment D Γ θ grid Z (fun j => Z (j + 1) / Z j - 1)
      (fun j => Real.sqrt (Z j / Z (j + 1))) S.J (Finset.univ.image e₀) select
      (Real.sqrt (T.scale : ℝ)) X =
      Complex.exp (∑ j ∈ Finset.range J, ∑' r, vac j r) • terminal := by
  obtain ⟨L, hL, hscale⟩ := lastMode_sampledTerminalFieldScale_le_of_matchedFamily F H lo hi hH hlo hhi C
  obtain ⟨Q, _, ε, hQ, _, hε, hwind⟩ := lastMode_sampledCausalWinding_of_shellComparison
    H lo C lo c c' M₀ B hlo hc' hcc' hM₀ hB
  refine ⟨L * Q, ε, mul_nonneg hL hQ.le, hε, ?_⟩
  intro a β δ w Dk M hPhys hbudget T y S hshape J θ hloStop hhiStop hq hplateau ω
    Γ D Z g t τ s ζ κ cGram hρ hs hτ d m grid site U₀ sampled rawBulk A order alt shift N U
    hU₀ hshift hδ hδsmall hmass hmassJ hinit herror read cov f vac
    q cut active E hzero X hX Zstop eigen e₀ q₀ gStop discarded e terminalEmbedding k r
    invField Y Y' select terminal
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hscaleLower (j : ℕ) (hj : j ≤ J) : lo ≤ N * s j := by
    apply hloStop.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold s infraredScale
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
  obtain ⟨hU, hbal, _, hsum, hmoment⟩ := hwind M hbudget T hshape θ hθ J hloStop hτ grid site
    U₀ sampled rawBulk hU₀ hshift hδ hδsmall hscaleLower hmass hmassJ hinit herror
  have hplateau' (ν : Fin 2) :
      adaptedInfraredCutoff D J (physicalTorusChartDifference
        (S.momentum (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) = 1 := by
    rw [← hq ν]
    exact hplateau ν
  have hY : ‖Y'‖ ≤ L * ‖U J‖ :=
    hscale a M hPhys hbudget S hshape hloStop hhiStop hplateau' ω grid (U J) (hbal J le_rfl)
  obtain ⟨hv, hψ, hread⟩ :=
    S.sampledTerminalMoment_eq_boundedReadout M ω hq hplateau grid (IsNilpotent.exp (read J (U J)))
  let v i := if i ∈ Finset.univ.image e₀ then eigen (grid i).1 (q i) else 0
  have hn : IsNilpotent (read J (U J)) :=
    (witnessGridChartPolynomial_even_nilpotent Γ D.shell.p τ grid κ C.ρ
      (s J) hρ (hs J) (U J) (hbal J le_rfl)).2
  have hnY : IsNilpotent Y' := (hn.map _).map _
  have hterminal : finiteVolumeShellMoment (invField ^ 2 • Matrix.diagonal v) LinearMap.id
      ((r • lastModeGridRestriction select).comp (invField • LinearMap.id))
      (IsNilpotent.exp (read J (U J))) = terminal := by
    refine hread.trans ?_
    change _ = finiteVolumeShellMoment _ _ _ (IsNilpotent.exp _)
    rw [IsNilpotent.map_exp hn, IsNilpotent.map_exp (hn.map _)]
  refine ⟨hY.trans ((mul_le_mul_of_nonneg_left hU hL).trans_eq (by ring)),
    hnY, (fun j hj => (hsum j hj).2.2), ?_, ?_⟩
  · have hshape := S.terminalChart_polynomial_eq_scalar_add_pairs ω D.shell.p hθ grid
      κ C.ρ (s J) hρ (hs J) (U J) (hbal J le_rfl)
      (fun i => invField ^ 2 * v i) (r * invField)
    have hcov : invField ^ 2 • Matrix.diagonal v = Matrix.diagonal (fun i => invField ^ 2 * v i) := by
      rw [← Matrix.diagonal_smul]
      rfl
    have hfield : (r • lastModeGridRestriction select).comp (invField • LinearMap.id) =
        (r * invField) • lastModeGridRestriction select := by
      rw [LinearMap.comp_smul, LinearMap.comp_id, smul_smul, mul_comm invField r]
    rw [hcov, hfield] at hterminal
    exact hterminal ▸ hshape
  · refine (S.causalGridMoment_eq_bareThenAbsorbed M ω grid X).trans ?_
    refine (hmoment hzero S.J (Nat.lt_succ_self _) X v
      (r • lastModeGridRestriction select) hX hv hψ).trans ?_
    exact congrArg (_ • ·) hterminal

end TiltedIsing.Impl.Transfer

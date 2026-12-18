-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminalGeometry
public import TiltedIsing.Impl.Transfer.LastModeTerminalPhysicalChart
import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
import all TiltedIsing.Impl.Transfer.LastModeMovingF54SampledTerminalScale
import Mathlib.Tactic

/-! # Common bound on the sampled terminal interaction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- A common inverse chart bound controls the terminal support and the
momenta of both selected modes at the same sampled stop
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledTerminalGeometry_of_inverseBound
    (H hi I : ℝ) (hH : 0 < H) (hhi : 0 ≤ hi) (hI : 0 ≤ I) :
    ∃ (b : ℕ) (Lcap : ℝ), 1 ≤ Lcap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
      ∀ (Z : ℝ),
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      let s := infraredScale D.shell (S.J + 1)
      (T.scale : ℝ) * s ≤ hi →
      (∀ ν, adaptedInfraredCutoff D (S.J + 1)
        (physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν))))
          (D.shell.p ν)) = 1) →
      ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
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
      active.card ≤ b ∧
        ∀ i j, |jetMomentumCoordinate (finiteVolumeBBFGridMomentum Γ τ (grid (E i))) j| ≤
          Lcap * s := by
  obtain ⟨K, _, hcard⟩ := lastMode_terminalSupport_card_le_of_inverseBound hH hhi hI
  let Lcap := max 1 (2 * I)
  refine ⟨⌈K⌉₊, Lcap, le_max_left _ _, ?_⟩
  intro D hInv Z T y S hshape s htop hplateau ω d grid Γ τ q L R g active e E
  have hcount : active.card ≤ ⌈K⌉₊ := by
    exact_mod_cast (hcard D hInv Z (S.J + 1) S hshape htop ω).trans (Nat.le_ceil K)
  have hscale : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have htwo : 2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ Lcap :=
    (mul_le_mul_of_nonneg_left hInv (by norm_num)).trans (le_max_right _ _)
  have hcoord (x : ℝ × ℝ) (j : Fin 2) :
      |jetMomentumCoordinate x j| ≤ ‖x‖ := by
    by_cases hj : j = 0
    · simpa only [jetMomentumCoordinate, hj, ite_true] using
        (show |x.1| ≤ ‖x‖ from le_max_left _ _)
    · simpa only [jetMomentumCoordinate, hj, ite_false] using
        (show |x.2| ≤ ‖x‖ from le_max_right _ _)
  have hsmall (x : ℝ × ℝ) (hx : adaptedInfraredCutoff D (S.J + 1) x ≠ 0)
      (j : Fin 2) : |jetMomentumCoordinate x j| ≤ Lcap * s := by
    have hqnorm : ‖x‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * s :=
      le_of_not_gt fun h => hx ((lastMode_adaptedCutoff_bounds D (S.J + 1) x).2.2 h)
    exact (hcoord x j).trans (hqnorm.trans (mul_le_mul_of_nonneg_right htwo hscale))
  refine ⟨hcount, ?_⟩
  intro i j
  have he : grid (E i) = S.terminalGridEmbedding ω e i := grid.apply_symm_apply _
  rw [he]
  obtain ⟨i | ν, rfl⟩ := (finSumFinEquiv : Fin active.card ⊕ Fin 2 ≃ _).surjective i
  · rw [finSumFinEquiv_apply_left, S.terminalGridEmbedding_castAdd,
      S.discardedGridEmbedding_momentum D.shell.p ω (e i)]
    have hg : g (e i) ≠ 0 :=
      (Finset.mem_filter.mp ((Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm i).property).2
    exact hsmall (q (e i)) (fun h => hg (by
      simp only [g, h, Complex.ofReal_zero, zero_div, mul_zero])) j
  · rw [finSumFinEquiv_apply_right, S.terminalGridEmbedding_natAdd]
    let x := physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)
    have hread : finiteVolumeBBFGridMomentum Γ τ
        (ν, ((torusFirstStepCharacterModeIndex T).symm
          (S.order (Fin.natAdd S.discarded ν)).val)⁻¹) = x := by
      exact LastModeMovingCoordinates.selectedGridMomentum_eq
        { S with q := fun _ => x } D.shell.p ν rfl
    rw [hread]
    exact hsmall x (fun h => one_ne_zero ((hplateau ν).symm.trans h)) j

set_option backward.isDefEq.respectTransparency false in
/-- The norm of the terminal interaction on the sampled readout, including
the inverse last field change. The constants depend on common chart and
stopping bounds (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledTerminalReadout_le_of_inverseBound
    (H lo hi I : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 0 ≤ I)
    (C : JetFlowConstants) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
      ∀ (Z : ℝ) (a : ℂ), ‖a‖ ≤ 2 →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      let s := infraredScale D.shell (S.J + 1)
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
      (∀ ν, adaptedInfraredCutoff D (S.J + 1)
        (physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν))))
          (D.shell.p ν)) = 1) →
      ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      ∀ (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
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
      ‖ExteriorAlgebra.map (a •
        (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)) Y‖ ≤ B * ‖U‖ := by
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨b, Lcap, hLcap, hgeometry⟩ :=
    lastMode_sampledTerminalGeometry_of_inverseBound H hi I hH hhi hI
  obtain ⟨B, hB, hread⟩ := lastMode_terminalPhysicalChart_le
    (b + 2) H lo hi Lcap C.ρ hlo hLcap hρ
  let A := ∑ j ∈ Finset.range (b + 3), terminalScalarBound j
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => terminalScalarBound_nonneg j
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro D hInv Z a ha T y S hshape s hstop htop hplateau ω d grid Γ τ U hU
    q L R g active e E k Y
  obtain ⟨hb, hmomentum⟩ := hgeometry D hInv Z S hshape htop hplateau ω grid
  change active.card ≤ b at hb
  have hk : k ∈ Finset.range (b + 3) := Finset.mem_range.mpr (by dsimp only [k]; omega)
  have hAk : terminalScalarBound k ≤ A := Finset.single_le_sum
    (fun j _ => terminalScalarBound_nonneg j) hk
  have hY : ‖Y‖ ≤ B * ‖U‖ :=
    hread T s (C.κ / 2) hshape hstop htop (half_pos C.κ_pos).le Γ
      (witnessLastMode_card_modeQuotient T) U hU D.shell.p τ grid E
      (Nat.add_le_add_right hb 2) hmomentum
  exact (terminalScalar_map_norm_le k a ha Y).trans
    ((mul_le_mul hAk hY (norm_nonneg _) hA).trans_eq (by ring))

end TiltedIsing.Impl.Transfer

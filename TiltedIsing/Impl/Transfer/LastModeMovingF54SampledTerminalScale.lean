-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedAndDiscarded
public import TiltedIsing.Impl.Transfer.LastModeMovingUniformF54Budget
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Bounded terminal field change in the normalized sampled prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped FirstSourceGaussianBanach

private theorem terminalScalar_map_monomial (n : ℕ) (a : ℂ) (U : Finset (Fin (2 * n))) :
    ExteriorAlgebra.map (a • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))
      (monomialBasis n U) = a ^ U.card • monomialBasis n U := by
  have h (v : Fin U.card → GeneratorSpace n) :
      ExteriorAlgebra.map (a • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))
        (ExteriorAlgebra.ιMulti ℂ U.card v) =
        a ^ U.card • ExteriorAlgebra.ιMulti ℂ U.card v := by
    rw [ExteriorAlgebra.map_apply_ιMulti]
    simpa [Function.comp_def] using
      (ExteriorAlgebra.ιMulti ℂ U.card).toMultilinearMap.map_smul_univ (fun _ => a) v
  change ExteriorAlgebra.map (a • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))
      ((Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra U) =
    a ^ U.card • (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra U
  rw [ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card)]
  exact h _

set_option backward.isDefEq.respectTransparency false in
private noncomputable def terminalScalarBound (n : ℕ) : ℝ :=
  ∑ U : Finset (Fin (2 * n)),
    2 ^ U.card * ‖((monomialBasis n).coord U).toContinuousLinearMap‖ * ‖monomialBasis n U‖

set_option backward.isDefEq.respectTransparency false in
private theorem terminalScalarBound_nonneg (n : ℕ) : 0 ≤ terminalScalarBound n := by
  unfold terminalScalarBound
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _)

set_option backward.isDefEq.respectTransparency false in
private theorem terminalScalar_map_norm_le (n : ℕ) (a : ℂ) (ha : ‖a‖ ≤ 2) (X : Algebra n) :
    ‖ExteriorAlgebra.map (a • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)) X‖ ≤
      terminalScalarBound n * ‖X‖ := by
  let b := monomialBasis n
  let G := ExteriorAlgebra.map (a • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))
  have he : G X = ∑ U, (b.coord U X * a ^ U.card) • b U := by
    conv_lhs => rw [← b.sum_repr X]
    simp only [map_sum, map_smul, smul_smul, G, b, terminalScalar_map_monomial]
    rfl
  change ‖G X‖ ≤ _
  rw [he, terminalScalarBound, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ => ?_)
  have hcoord : ‖b.coord U X‖ ≤ ‖(b.coord U).toContinuousLinearMap‖ * ‖X‖ :=
    (b.coord U).toContinuousLinearMap.le_opNorm X
  have hp : ‖a‖ ^ U.card ≤ (2 : ℝ) ^ U.card := pow_le_pow_left₀ (norm_nonneg _) ha _
  calc
    _ ≤ (‖b.coord U X‖ * ‖a‖ ^ U.card) * ‖b U‖ := by
      rw [← norm_pow, ← norm_mul]
      exact norm_smul_le _ _
    _ ≤ ((‖(b.coord U).toContinuousLinearMap‖ * ‖X‖) * (2 : ℝ) ^ U.card) * ‖b U‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hcoord hp (pow_nonneg (norm_nonneg _) _) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-- Undo the last outgoing-field normalization on the actual bounded
terminal carrier. The cost is uniform in the twist and in the stopping
scale. It also applies when a selected mode is singular, since no selected
eigenvalue is inverted (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledTerminalFieldScale_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) (H lo hi : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (C : JetFlowConstants) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      LastModeF54ShellBudgetAt M H lo C →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      let s := infraredScale M.infrared.shell (S.J + 1)
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
      (∀ ν, adaptedInfraredCutoff M.infrared (S.J + 1)
        (physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν))))
          (M.infrared.shell.p ν)) = 1) →
      ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      ∀ (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
      let q i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let L i := linearDispersion M.infrared.shell (ω i) (q i)
      let R i := localDispersion M.infrared.shell (ω i) (q i) - L i
      let Z := M.bulk.referenceNormalization S.J
      let g i := (Z : ℂ) * ((adaptedInfraredCutoff M.infrared (S.J + 1) (q i) : ℂ) /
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
        (finiteVolumeBBFGridChartPolynomial Γ M.infrared.shell.p τ grid (C.κ / 2) C.ρ s U)
      ‖ExteriorAlgebra.map ((M.torusHistory.fieldScale S.J)⁻¹ •
        (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)) Y‖ ≤ B * ‖U‖ := by
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨B, hB, hread⟩ := lastMode_causalTerminalSelectedAndDiscarded_le_of_matchedFamily
    F H lo hi C.ρ hH hlo hhi hρ
  obtain ⟨b, _, _, hgeometry⟩ := lastMode_causalTerminalSelectedAndDiscarded_geometry_of_matchedFamily
    F H hi hH hhi
  let A := ∑ j ∈ Finset.range (b + 3), terminalScalarBound j
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => terminalScalarBound_nonneg j
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro a β δ w Dk M hPhys hbudget T y S hshape s hstop htop hplateau ω d grid Γ τ U hU
    q L R Z g active e E k Y
  obtain ⟨hb, _⟩ := hgeometry a M hPhys S hshape htop hplateau ω grid
  change active.card ≤ b at hb
  have hk : k ∈ Finset.range (b + 3) := Finset.mem_range.mpr (by dsimp only [k]; omega)
  have hAk : terminalScalarBound k ≤ A := Finset.single_le_sum
    (fun j _ => terminalScalarBound_nonneg j) hk
  let t := M.torusHistory.fieldScale S.J
  have hr : ‖(M.bulk.referenceNormalization (S.J + 1) : ℂ) /
      M.bulk.referenceNormalization S.J‖ ≤ 2 := by
    let z : ℂ := (M.bulk.referenceNormalization (S.J + 1) : ℂ) / M.bulk.referenceNormalization S.J
    have hz : ‖z - 1‖ ≤ C.ε₀ := (hbudget.2.1 S.J).1
    have hε : C.ε₀ ≤ 1 / 96 := C.epsilon_le.trans (min_le_left _ _)
    calc
      ‖z‖ = ‖(z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have ht : t ^ 2 * (M.bulk.referenceNormalization (S.J + 1) : ℂ) =
      M.bulk.referenceNormalization S.J := M.torusHistory.fieldScale_sq S.J
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), zero_mul] at ht
    exact M.torusHistory.Z_ne_zero S.J ht.symm
  have htInv : t⁻¹ ^ 2 =
      (M.bulk.referenceNormalization (S.J + 1) : ℂ) / M.bulk.referenceNormalization S.J := by
    apply (eq_div_iff (M.torusHistory.Z_ne_zero S.J)).2
    change t⁻¹ ^ 2 * (M.bulk.referenceNormalization S.J : ℂ) = _
    rw [← ht, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, one_mul]
  have htNorm : ‖t⁻¹‖ ≤ 2 := by
    have hh : ‖t⁻¹‖ ^ 2 ≤ 2 := by rw [← norm_pow, htInv]; exact hr
    nlinarith [norm_nonneg t⁻¹]
  have hY : ‖Y‖ ≤ B * ‖U‖ :=
    hread a M hPhys S hshape hstop htop hplateau ω grid (C.κ / 2) (half_pos C.κ_pos).le U hU
  exact (terminalScalar_map_norm_le k t⁻¹ htNorm Y).trans
    ((mul_le_mul hAk hY (norm_nonneg _) hA).trans_eq (by ring))

end TiltedIsing.Impl.Transfer

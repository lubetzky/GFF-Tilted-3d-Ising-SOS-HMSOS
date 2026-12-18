-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeTerminalPhysicalChart
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSupport
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalQuadraticBulkError
import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
import TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds

/-! # Uniform readout bound on the active and selected causal terminal modes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

/-- Put the two selected coordinates after the active discarded coordinates
in the finite terminal exterior space (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def LastModeMovingCoordinates.terminalGridEmbedding
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ω : Fin S.discarded → Fin 2) {m : ℕ} (e : Fin m ↪ Fin S.discarded) :
    Fin (m + 2) ↪ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T) := by
  let E := e.trans (S.discardedGridEmbedding ω)
  let A : Fin 2 ↪ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T) :=
    ⟨fun ν => (ν, ((torusFirstStepCharacterModeIndex T).symm
      (S.order (Fin.natAdd S.discarded ν)).val)⁻¹), fun _ _ h => congrArg Prod.fst h⟩
  have hd : Disjoint (Set.range E) (Set.range A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨ν, hν⟩
    have hchar := congrArg (fun a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T) =>
      a.2⁻¹) hν
    change (((torusFirstStepCharacterModeIndex T).symm
      (S.order (Fin.natAdd S.discarded ν)).val)⁻¹)⁻¹ =
      (((torusFirstStepCharacterModeIndex T).symm
      (S.order (Fin.castAdd 2 (e i))).val)⁻¹)⁻¹ at hchar
    simp only [inv_inv] at hchar
    have ho := S.order.injective
      (Subtype.ext ((torusFirstStepCharacterModeIndex T).symm.injective hchar))
    have hi := congrArg Fin.val ho
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hi
    omega
  exact finSumFinEquiv.symm.toEmbedding.trans
    (Equiv.sumEmbeddingEquivProdEmbeddingDisjoint.symm ⟨(E, A), hd⟩)

@[simp] theorem LastModeMovingCoordinates.terminalGridEmbedding_castAdd
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ω : Fin S.discarded → Fin 2) {m : ℕ} (e : Fin m ↪ Fin S.discarded) (i : Fin m) :
    S.terminalGridEmbedding ω e (Fin.castAdd 2 i) = S.discardedGridEmbedding ω (e i) := by
  simp only [LastModeMovingCoordinates.terminalGridEmbedding, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem LastModeMovingCoordinates.terminalGridEmbedding_natAdd
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ω : Fin S.discarded → Fin 2) {m : ℕ} (e : Fin m ↪ Fin S.discarded) (ν : Fin 2) :
    S.terminalGridEmbedding ω e (Fin.natAdd m ν) =
      (ν, ((torusFirstStepCharacterModeIndex T).symm
        (S.order (Fin.natAdd S.discarded ν)).val)⁻¹) := by
  simp only [LastModeMovingCoordinates.terminalGridEmbedding, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At the causal stop, the number of discarded modes with nonzero
covariance is bounded and all terminal momenta are within a common
multiple of the stopping scale. The momentum estimate includes both
selected modes (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem lastMode_causalTerminalSelectedAndDiscarded_geometry_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily)
    (H hi : ℝ) (hH : 0 < H) (hhi : 0 ≤ hi) :
    ∃ (b : ℕ) (Lcap : ℝ), 1 ≤ Lcap ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      let s := infraredScale M.infrared.shell (S.J + 1)
      (T.scale : ℝ) * s ≤ hi →
      (∀ ν, adaptedInfraredCutoff M.infrared (S.J + 1)
        (physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν))))
          (M.infrared.shell.p ν)) = 1) →
      ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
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
      active.card ≤ b ∧
        ∀ i j, |jetMomentumCoordinate (finiteVolumeBBFGridMomentum Γ τ (grid (E i))) j| ≤
          Lcap * s := by
  obtain ⟨K, _, hcard⟩ := lastMode_terminalSupport_card_le_of_matchedFamily F hH hhi
  let Lcap := max 1 (4 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹)
  refine ⟨⌈K⌉₊, Lcap, le_max_left _ _, ?_⟩
  intro a β δ w Dk M hM T y S hshape s htop hplateau ω d grid Γ τ q L R Z g active e E
  have hcount : active.card ≤ ⌈K⌉₊ := by
    have h : (active.card : ℝ) ≤ K :=
      hcard a (lastMode_delayNormalization M) hM { S with J := S.J + 1 } hshape htop ω
    exact_mod_cast h.trans (Nat.le_ceil K)
  have hInv := dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a
  rw [← lastMode_matchedAdaptedCoordinateEquiv_eq F a M hM] at hInv
  have hscale : 0 ≤ s := (div_pos M.infrared.shell.dStar.property (by positivity)).le
  have htwo : 2 * ‖M.infrared.A.symm.toContinuousLinearMap‖ ≤ Lcap := by
    calc
      _ ≤ 2 * (2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹) :=
        mul_le_mul_of_nonneg_left hInv (by norm_num)
      _ = 4 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹ := by ring
      _ ≤ Lcap := le_max_right _ _
  have hcoord (x : ℝ × ℝ) (j : Fin 2) :
      |jetMomentumCoordinate x j| ≤ ‖x‖ := by
    by_cases hj : j = 0
    · simpa only [jetMomentumCoordinate, hj, ite_true] using
        (show |x.1| ≤ ‖x‖ from le_max_left _ _)
    · simpa only [jetMomentumCoordinate, hj, ite_false] using
        (show |x.2| ≤ ‖x‖ from le_max_right _ _)
  have hsmall (x : ℝ × ℝ) (hx : adaptedInfraredCutoff M.infrared (S.J + 1) x ≠ 0)
      (j : Fin 2) : |jetMomentumCoordinate x j| ≤ Lcap * s := by
    have hqnorm : ‖x‖ ≤ 2 * ‖M.infrared.A.symm.toContinuousLinearMap‖ * s :=
      le_of_not_gt fun h => hx ((lastMode_adaptedCutoff_bounds M.infrared (S.J + 1) x).2.2 h)
    exact (hcoord x j).trans (hqnorm.trans (mul_le_mul_of_nonneg_right htwo hscale))
  refine ⟨hcount, ?_⟩
  intro i j
  have he : grid (E i) = S.terminalGridEmbedding ω e i := grid.apply_symm_apply _
  rw [he]
  obtain ⟨i | ν, rfl⟩ := (finSumFinEquiv : Fin active.card ⊕ Fin 2 ≃ _).surjective i
  · rw [finSumFinEquiv_apply_left, S.terminalGridEmbedding_castAdd,
      S.discardedGridEmbedding_momentum M.infrared.shell.p ω (e i)]
    have hg : g (e i) ≠ 0 :=
      (Finset.mem_filter.mp ((Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm i).property).2
    exact hsmall (q (e i)) (fun h => hg (by
      simp only [g, h, Complex.ofReal_zero, zero_div, mul_zero])) j
  · rw [finSumFinEquiv_apply_right, S.terminalGridEmbedding_natAdd]
    let x := physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)
    have hread : finiteVolumeBBFGridMomentum Γ τ
        (ν, ((torusFirstStepCharacterModeIndex T).symm
          (S.order (Fin.natAdd S.discarded ν)).val)⁻¹) = x := by
      exact LastModeMovingCoordinates.selectedGridMomentum_eq
        { S with q := fun _ => x } M.infrared.shell.p ν rfl
    rw [hread]
    exact hsmall x (fun h => one_ne_zero ((hplateau ν).symm.trans h)) j

set_option backward.isDefEq.respectTransparency false in
/-- A single rescaled chart bounds the whole terminal Gaussian input with the
two selected modes left as exterior variables. The active discarded set is
the support of the actual stopped covariance (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalTerminalSelectedAndDiscarded_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily)
    (H lo hi ρ : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      let s := infraredScale M.infrared.shell (S.J + 1)
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
      (∀ ν, adaptedInfraredCutoff M.infrared (S.J + 1)
        (physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν))))
          (M.infrared.shell.p ν)) = 1) →
      ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (κ : ℝ), 0 ≤ κ →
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
      ‖ExteriorAlgebra.map
        ((diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id).comp
          (lastModeGridRestriction E))
        (finiteVolumeBBFGridChartPolynomial Γ M.infrared.shell.p τ grid κ ρ s U)‖ ≤ B * ‖U‖ := by
  obtain ⟨b, Lcap, hLcap, hgeometry⟩ :=
    lastMode_causalTerminalSelectedAndDiscarded_geometry_of_matchedFamily F H hi hH hhi
  obtain ⟨B, hB, hp⟩ := lastMode_terminalPhysicalChart_le (b + 2) H lo hi Lcap ρ hlo hLcap hρ
  refine ⟨B, hB, ?_⟩
  intro a β δ w Dk M hM T y S hshape s hstop htop hplateau ω d grid κ hκ Γ τ U hU
    q L R Z g active e E
  obtain ⟨hcount, hmomentum⟩ := hgeometry a M hM S hshape htop hplateau ω grid
  exact hp T s κ hshape hstop htop hκ Γ (witnessLastMode_card_modeQuotient T)
    U hU M.infrared.shell.p τ grid E (Nat.add_le_add_right hcount 2) hmomentum

end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedMoment
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalConnected
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalQuadraticBulkError

/-! # Uniform terminal connected action on the actual shifted chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The terminal step with the actual masked discarded covariance and both
selected modes gives a nonzero scalar and a uniform bound on the normalized
connected interaction. The bound is in the physical selected field units
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalTerminalSelectedAction_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily)
    (H lo hi ρ : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hρ : 0 < ρ) :
    ∃ ε η C : ℝ, 0 < ε ∧ 0 < η ∧ 0 < C ∧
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
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ j ≤ S.J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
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
      let e₀ := (S.discardedGridEmbedding ω).trans grid.symm.toEmbedding
      let G (i : Fin d) := if i ∈ Finset.univ.image e₀ then
        let x := finiteVolumeBBFGridMomentum Γ τ (grid i)
        let l := linearDispersion M.infrared.shell (grid i).1 x
        let r := localDispersion M.infrared.shell (grid i).1 x - l
        (Z : ℂ) * ((adaptedInfraredCutoff M.infrared (S.J + 1) x : ℂ) / ((Z : ℂ) * l + r))
        else 0
      ‖U‖ < η →
      let X := finiteVolumeBBFGridChartPolynomial Γ M.infrared.shell.p τ grid κ ρ s U
      let Q := finiteVolumeShellMoment (Matrix.diagonal G) LinearMap.id
        ((Real.sqrt (T.scale : ℝ) : ℂ) • lastModeGridRestriction (E ∘ Fin.natAdd active.card))
        (NormedSpace.exp X)
      grassmannScalarPart 2 Q ≠ 0 ∧
        ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Q)⁻¹ • Q)‖ ≤ C * ‖U‖ := by
  obtain ⟨B, hB, hchart⟩ := lastMode_causalTerminalSelectedAndDiscarded_le_of_matchedFamily
    F H lo hi ρ hH hlo hhi hρ
  obtain ⟨K, _, hcard⟩ := lastMode_terminalSupport_card_le_of_matchedFamily F hH hhi
  obtain ⟨ε, J₀, hε, hJ₀, hcov⟩ := lastMode_causalTerminalCovariance_le_of_matchedFamily F hH
  obtain ⟨η, A, hη, hA, hlog⟩ := lastMode_terminalSelectedConnected_le ⌈K⌉₊ J₀ hJ₀
  let D := max 1 B
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ε, η / D, A * D, hε, div_pos hη hD, mul_pos hA hD, ?_⟩
  intro a β δ w Dk M hM T y S hshape s hlo' hhi' hplateau hnear hratio
    ω d grid κ hκ Γ τ U hU q L R Z g active e E e₀ G hsmall X Q
  have hcount : active.card ≤ ⌈K⌉₊ := by
    have h : (active.card : ℝ) ≤ K :=
      hcard a (lastMode_delayNormalization M) hM { S with J := S.J + 1 } hshape hhi' ω
    exact_mod_cast h.trans (Nat.le_ceil K)
  have hG (i : Fin S.discarded) : G (e₀ i) = g i := by
    have hi : e₀ i ∈ Finset.univ.image e₀ := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hid : grid (e₀ i) = S.discardedGridEmbedding ω i := grid.apply_symm_apply _
    dsimp only [G]
    rw [ite_eq_left hi, hid, S.discardedGridEmbedding_momentum M.infrared.shell.p ω i]
    rfl
  have he (i : Fin active.card) : E (Fin.castAdd 2 i) = e₀ (e i) := by
    change grid.symm (S.terminalGridEmbedding ω e (Fin.castAdd 2 i)) = _
    rw [S.terminalGridEmbedding_castAdd]
    rfl
  have hsupp (i : Fin d) (hi : i ∉ Set.range (E ∘ Fin.castAdd 2)) : G i = 0 := by
    by_cases h : i ∈ Finset.univ.image e₀
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      rw [hG]
      by_contra hj
      let p : active := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let k := Fintype.equivFinOfCardEq (Fintype.card_coe active) p
      have hk : e k = j := congrArg Subtype.val
        ((Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm_apply_apply p)
      exact hi ⟨k, (he k).trans (congrArg e₀ hk)⟩
    · exact ite_eq_right h
  let N : ℝ := T.scale
  let c : ℂ := Real.sqrt N
  let g' (i : Fin active.card) := g (e i) / (N : ℂ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hN₀ : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hc : c ^ 2 = (N : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hN.le]
  have hg' (i : Fin active.card) : ‖g' i‖ ≤ J₀ := by
    have hb : ‖g (e i)‖ ≤ J₀ * N :=
      (hcov a M hM S S.J hshape hnear hratio (e i) (ω (e i))).1
    change ‖g (e i) / (N : ℂ)‖ ≤ J₀
    rw [norm_div, Complex.norm_of_nonneg hN.le]
    exact (div_le_iff₀ hN).2 hb
  let P := ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp (lastModeGridRestriction E))
  let V := P X
  have hV : ‖V‖ ≤ D * ‖U‖ :=
    (hchart a M hM S hshape hlo' hhi' hplateau ω grid κ hκ U hU).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 B) (norm_nonneg U))
  have hVη : ‖V‖ < η := hV.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hD).mp hsmall)
  have hscale (i : Fin active.card) : c ^ 2 * g' i = G (E (Fin.castAdd 2 i)) := by
    rw [hc, he, hG, show g' i = g (e i) / (N : ℂ) from rfl, mul_div_cancel₀ _ hN₀]
  have hread := lastMode_terminalSelectedMoment_rescale E G hsupp c g' hscale (NormedSpace.exp X)
  have hexp : P (NormedSpace.exp X) = NormedSpace.exp V :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) P
      P.toLinearMap.continuous_of_finiteDimensional X (by
        simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top X 0)
  change finiteVolumeShellMoment _ _ _ _ = _ at hread
  rw [show Q = _ from hread, hexp]
  obtain ⟨hn, hb⟩ := hlog active.card hcount g' hg' V hVη
  exact ⟨hn, hb.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hV hA.le)⟩

end TiltedIsing.Impl.Transfer

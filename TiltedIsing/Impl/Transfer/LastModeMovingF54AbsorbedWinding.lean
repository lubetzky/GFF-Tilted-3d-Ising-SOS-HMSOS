-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54AbsorbedReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledTerminal
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumGridCorrectionSum
import Mathlib.Tactic

/-! # The winding bootstrap at the physical absorbed shell covariances -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Grassmann
open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- A balanced finite-volume shell chart in the reserved ball has an
absolutely summable scalar logarithm. Compare with the zero chart at
the same covariance and keep the volume and scale factors
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledVacuum_summable_of_chartBall
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ z, ‖θ z‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ s cGram Λ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L W : JetLeg × ((ℤ × ℤ) ⧸ Γ) → H)
    {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (u : FiniteVolumeJetChart Γ) (hsmall : Λ * ‖u‖ ≤ 1) (hu : WitnessGridChartBalanced u) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let gram := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, gram l m = ⟪L l, W m⟫_ℂ) →
    (∀ l, ‖L l‖ ≤ 1) → (∀ m, ‖W m‖ ≤ 1) →
    (∀ l m, (∑' z, ‖gram (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
    let cov := finiteVolumeBBFGridCovariance Γ τ grid g
    let vac r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient cov P
      (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u) r)
    Summable (fun r => ‖vac r‖) ∧
      ‖∑' r, vac r‖ ≤ 2 * (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) * (s ^ 2 * ‖u‖) := by
  intro τ gram hpair hL hW hline cov vac
  have hzero : WitnessGridChartBalanced (0 : FiniteVolumeJetChart Γ) := by
    intro k α hα x
    rfl
  have h0 : finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s 0 = 0 := by
    have h := finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ s 0 0
    apply add_left_cancel (a := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s 0)
    simpa only [zero_add, add_zero] using h.symm
  have hlogZero (r : ℕ) : finiteVolumeBBFGridLogCoefficient cov P 0 (r + 1) = 0 := by
    let F := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
    let E := (externalCovarianceFunctional (d := d) cov).comp F.toLinearMap
    have hE : E 1 = 1 := by
      change externalCovarianceFunctional cov (F 1) = 1
      rw [map_one]
      simp [← externalCovarianceFunctional_doubled]
    have hf : firstSourceExternalMomentSeries E 0 = 1 := by
      ext n
      cases n with
      | zero => simp [firstSourceExternalMomentSeries, hE]
      | succ n => simp [firstSourceExternalMomentSeries]
    change firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E 0) (r + 1) = 0
    rw [hf]
    unfold firstSourceOrdinaryLogCoefficient
    apply Finset.sum_eq_zero
    intro i hi
    simp [zero_pow (Finset.ne_of_mem_erase hi)]
  have hscalarZero (r : ℕ) : grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient cov P
      (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s 0) (r + 1)) = 0 := by
    rw [h0, hlogZero]
    exact map_zero _
  dsimp only [cov, τ] at hscalarZero
  obtain ⟨hsum, hmass⟩ := witnessLastMode_gridVacuumCorrection_sum_le Γ p θ hθ g
    κ ρ s cGram Λ hκ hρ hs hGram hΛ hreserve L W grid site P 0 u
    (by simpa only [norm_zero, zero_add] using hsmall)
    ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs _).mp hzero)
    ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs _).mp (by simpa only [zero_add] using hu))
    hpair hL hW hline
  have htail : Summable (fun r => ‖vac (r + 1)‖) := by
    simpa only [zero_add, hscalarZero, sub_zero] using hsum
  have hsummable : Summable (fun r => ‖vac r‖) := (summable_nat_add_iff 1).mp htail
  have hvac : vac 0 = 0 := by
    simp [vac, finiteVolumeBBFGridLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hshift : (∑' r, vac (r + 1)) = ∑' r, vac r := by
    simpa only [Finset.sum_range_one, hvac, zero_add, add_comm 1] using
      hsummable.of_norm.sum_add_tsum_nat_add 1
  refine ⟨hsummable, ?_⟩
  rw [← hshift]
  simpa only [zero_add, hscalarZero, sub_zero] using hmass

set_option backward.isDefEq.respectTransparency false in
/-- Apply the winding bootstrap to the absorbed prefix in the incoming
field units. The matched record supplies the response reserve, line
and Gram bounds for the actual covariances. Only the initial discrepancy,
the one-shell comparisons against the planar outputs, and the reference
chart masses are needed (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.sampledAbsorbedWinding_of_shellComparison
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (H cstar : ℝ) (C : JetFlowConstants)
    (a c c' M₀ B : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c)
    (hM₀ : 0 ≤ M₀) (hB : 0 ≤ B)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ K E ε : ℝ, 0 < K ∧ 0 ≤ E ∧ 0 < ε ∧
    ∀ (hbudget : LastModeF54ShellBudgetAt M H cstar C)
      (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
    ∀ (J : ℕ), cstar ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J →
    let Γ := torusFirstStepModePeriodLattice T
    let D := M.infrared
    let Z := M.bulk.referenceNormalization
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    let t := M.torusHistory.fieldScale
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let G j ν q := t j ^ 2 * g (j + 1) ν q
    let s j := infraredScale D.shell (j + 1)
    let ζ j := (Z (j + 1) : ℂ) / (Z j : ℂ)
    let κ := C.κ / 2
    let cGram := (5 / 4 : ℝ) * C.cΓ
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) {d m : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
      (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (U₀ : FiniteVolumeJetChart Γ) (A sampled rawBulk : ℕ → FiniteVolumeJetChart Γ),
    let order j X r := finiteVolumeBBFGridOrderChart Γ d τ (G j) κ C.ρ (s j) cGram
      hρ (hs j) (ζ j) X r
    let alt j := witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j))
    let shift j := sampled (j + 1) - rawBulk j
    let N : ℝ := T.scale
    let U := lastModeSampledChartHistory Γ d τ hτ G κ C.ρ s (fun _ => cGram) hρ hs ζ A shift U₀
    WitnessGridChartBalanced U₀ →
    (∀ j < J, WitnessGridChartBalanced (A j)) →
    (∀ j < J, WitnessGridChartBalanced (shift j)) →
    0 ≤ δ → δ ≤ ε →
    (∀ j ≤ J, a ≤ N * s j) →
    (∀ j < J, ‖sampled j + A j‖ ≤ M₀ * δ) → ‖sampled J‖ ≤ M₀ * δ →
    ‖U₀ - sampled 0‖ ≤ B * δ * Real.exp (-c * Real.sqrt (N * s 0)) →
    (∀ j < J, ‖alt j (∑' r, order j (sampled j + A j) r) - rawBulk j‖ ≤
      B * δ * Real.exp (-c * Real.sqrt (N * s (j + 1)))) →
    let vac j r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ grid (G j))
      (t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s j) (U j + A j)) r)
    ‖U J‖ ≤ K * δ ∧
    (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧
    (∀ j ≤ J, ‖U j - sampled j‖ ≤ E * δ * Real.exp (-c' * Real.sqrt (N * s j))) ∧
    (∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
      Summable (fun r => ‖order j (U j + A j) r‖) ∧
      Summable (fun r => ‖vac j r‖)) := by
  letI := lastMode_commonF54SamplingKernel
  let Λ := C.c₁ / C.cΓ
  have hΛ : 0 < Λ := div_pos C.c₁_pos C.cΓ_pos
  obtain ⟨K, E, ε₀, hK, hE, hε₀, hterminal⟩ :=
    lastMode_sampledTerminalChart_le_of_shellComparison a c c' (C.κ / 2)
      ((5 / 4) * C.cΓ) Λ M₀ B ha hc' hcc' (half_pos C.κ_pos).le
      (mul_pos (by norm_num) C.cΓ_pos) hΛ hM₀ hB
  let ε₁ := (16 * (Λ * K))⁻¹
  have hε₁ : 0 < ε₁ := inv_pos.mpr (mul_pos (by norm_num) (mul_pos hΛ hK))
  refine ⟨K, E, min ε₀ ε₁, hK, hE, lt_min hε₀ hε₁, ?_⟩
  intro hbudget T hT θ hθ J hstop Γ D Z g t τ G s ζ κ cGram hρ hs hτ d m grid site U₀ A sampled rawBulk
    order alt shift N U hU₀ hA hshift hδ hδsmall hscale hmass hmassJ hinit herror vac
  let Hq := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ))
  let gram j := finiteVolumeJetBBFUnitPairing Γ τ (G j) (s j) (cGram * s j)
  have hg (j : Fin J) := (M.sampledAbsorbedBudget_of_f54 H cstar C hbudget T hT θ hθ J hstop).2 j j.isLt
  choose L W hpair hL hW using fun j : Fin J => (hg j).2.2.2
  let L' (j : ℕ) : JetLeg × ((ℤ × ℤ) ⧸ Γ) → Hq := if hj : j < J then L ⟨j, hj⟩ else 0
  let W' (j : ℕ) : JetLeg × ((ℤ × ℤ) ⧸ Γ) → Hq := if hj : j < J then W ⟨j, hj⟩ else 0
  have hratio (j : ℕ) (_hj : j < J) : ζ j ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (M.bulk.referenceNormalization_pos (j + 1)).ne')
      (Complex.ofReal_ne_zero.mpr (M.bulk.referenceNormalization_pos j).ne')
  have hreserve (j : ℕ) (_hj : j < J) :
      (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) +
        4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / C.ρ)) ≤ 1 :=
    lastMode_absorbedDegreeReserve_of_f54 C hcalc.cR_ge_one (ζ j)
      ((hbudget.2.1 j).1.trans hcalc.radius_le)
  have hpair' (j : ℕ) (hj : j < J) (l m) : gram j l m = ⟪L' j l, W' j m⟫_ℂ := by
    simpa only [L', W', dite_eq_left hj] using hpair ⟨j, hj⟩ l m
  have hL' (j : ℕ) (hj : j < J) (l) : ‖L' j l‖ ≤ 1 := by
    simpa only [L', dite_eq_left hj] using hL ⟨j, hj⟩ l
  have hW' (j : ℕ) (hj : j < J) (m) : ‖W' j m‖ ≤ 1 := by
    simpa only [W', dite_eq_left hj] using hW ⟨j, hj⟩ m
  have hline (j : ℕ) (hj : j < J) (l m) :
      (∑' x, ‖gram j (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ (s j) x) ≤ Λ / (s j) ^ 2 :=
    (hg ⟨j, hj⟩).2.2.1 l m
  have hat := hterminal Γ D.shell 1 N d τ hτ G C.ρ hρ ζ A sampled rawBulk U₀ J δ
    hδ (hδsmall.trans (min_le_left _ _))
  simp only [Nat.one_add, Nat.succ_eq_add_one] at hat
  obtain ⟨hterm, hwind, horders⟩ := hat hscale hratio hreserve Hq L' W' hpair' hL' hW' hline
    hmass hmassJ hinit herror
  have hbal (j : ℕ) (hj : j ≤ J) : WitnessGridChartBalanced (U j) := by
    induction j with
    | zero => exact hU₀
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      exact (witnessGridChart_alternating_balanced Γ τ hτ κ C.ρ (s j / 2) hρ
        (half_pos (hs j)) _ (witnessGridChart_step_balanced Γ d τ (G j) κ C.ρ (s j)
          cGram hρ (hs j) (ζ j) (U j + A j) ((ih hj'.le).add (hA j hj'))
          (horders j hj').2.of_norm)).add (hshift j hj')
  have hε := hδsmall.trans (min_le_right _ _)
  have hball : 16 * (Λ * (K * δ)) ≤ 1 := by
    have hb : (16 * (Λ * K)) * δ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (mul_pos (by norm_num) (mul_pos hΛ hK))).mp (by
        simpa only [ε₁, one_div] using hε)
    convert hb using 1
    ring
  refine ⟨hterm, hbal, hwind, fun j hj => ?_⟩
  have hnorm := mul_le_mul_of_nonneg_left (horders j hj).1 hΛ.le
  have hsmall : Λ * ‖U j + A j‖ ≤ 1 / 16 := by linarith only [hball, hnorm]
  refine ⟨by change Λ * ‖U j + A j‖ / 2 ≤ 1 / 32; linarith only [hsmall],
    (horders j hj).2, ?_⟩
  have hcarry : 0 ≤ (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) := by positivity
  have hreserveVac : 4 * ((5 / 4) * Real.sqrt cGram / C.ρ) ≤ 1 := by
    have hb := hreserve j hj
    rw [mul_div_assoc]
    linarith only [hb, hcarry]
  exact (lastMode_sampledVacuum_summable_of_chartBall Γ D.shell.p θ hθ (G j) κ C.ρ
    (s j) cGram Λ (half_pos C.κ_pos).le hρ (hs j) (mul_pos (by norm_num) C.cΓ_pos)
    hΛ.le hreserveVac (L' j) (W' j) grid site (t j • LinearMap.id) (U j + A j)
    (hsmall.trans (by norm_num)) ((hbal j hj.le).add (hA j hj))
    (hpair' j hj) (hL' j hj) (hW' j hj) (hline j hj)).1

end TiltedIsing.Impl.Transfer

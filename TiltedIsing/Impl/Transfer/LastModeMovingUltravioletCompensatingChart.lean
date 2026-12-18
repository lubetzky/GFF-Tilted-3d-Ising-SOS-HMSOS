-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOnsiteChart
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedMoment
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveJet
import Mathlib.Tactic

/-! # Active chart of the actual moving ultraviolet compensation -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The compensation uses one constant and two derivative coefficients
per flavour, at zero relative displacement. -/
@[expose] noncomputable def lastMode_compensatingChart
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (P : PhysicalDispersionSetup) : FiniteVolumeJetChart Γ :=
  ∑ v : Fin 2, ∑ a : Option (Fin 2), lastMode_onsiteJetChart Γ τ κ ρ s v
    (a.elim JetMultiIndex.zero JetMultiIndex.unit) (lastMode_compensatingJetCoefficient P v a)

private theorem gridChartPolynomial_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    {I : Type*} (t : Finset I) (U : I → FiniteVolumeJetChart Γ) :
    finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (∑ i ∈ t, U i) =
      ∑ i ∈ t, finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (U i) := by
  let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
  change read (∑ i ∈ t, U i) = ∑ i ∈ t, read (U i)
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h : read 0 = read 0 + read 0 := by
      simpa only [zero_add] using finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ s 0 0
    exact (add_left_cancel (show read 0 + 0 = read 0 + read 0 by rw [add_zero, ← h])).symm
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hadd (V W : FiniteVolumeJetChart Γ) : read (V + W) = read V + read W :=
      finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ s V W
    rw [hadd, ih]

set_option backward.isDefEq.respectTransparency false in
/-- The compensation in the actual ultraviolet exponent is read from
the balanced weighted chart on the active outer grid, prior to the bare
matching-shell integration (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.compensatingForm_eq_activeOnsiteChart_of_chart
    (D : AdaptedInfraredCutoffData) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hcenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν)
    (hcutoff : ∀ q, adaptedInfraredCutoff D 0 q =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member) q) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (e : Fin m ↪ Fin d) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let q j := finiteVolumeBBFGridMomentum Γ τ (grid j)
    let A j := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid j).2⁻¹)
    let U := lastMode_compensatingChart Γ τ κ ρ s (sourceFastSetup S.family S.member)
    (∀ i, 0 < adaptedInfraredCutoff D 0 (q (e i))) →
    WitnessGridChartBalanced U ∧
      ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal A)) =
        ExteriorAlgebra.map (lastModeGridRestriction e)
          (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) := by
  intro Γ p θ τ q A U he
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hne : Nonempty (Fin d) :=
    Nonempty.map grid.symm (show Nonempty (FiniteVolumeBBFGrid Γ) from ⟨(0, 1)⟩)
  have hd : 0 < d := by simpa using Fintype.card_pos_iff.mpr hne
  constructor
  · intro n a ha x
    change (lastMode_compensatingChart Γ τ κ ρ s (sourceFastSetup S.family S.member) : FiniteVolumeJetChart Γ) ⟨n, a, x⟩ = 0
    unfold lastMode_compensatingChart
    simp only [lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun j _ =>
      lastMode_onsiteJetChart_balanced Γ τ κ ρ s v _ _ n a ha x))
  · rw [S.compensatingForm_eq_activeOnsiteJets_of_chart D hcenter hcutoff grid e he]
    congr 1
    change _ = finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
      (lastMode_compensatingChart Γ τ κ ρ s (sourceFastSetup S.family S.member))
    unfold lastMode_compensatingChart
    rw [gridChartPolynomial_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [gridChartPolynomial_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact (lastMode_onsiteJetChart_polynomial Γ p θ hθ grid hd κ ρ s hρ hs v _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The compensation in the actual ultraviolet exponent is read from
the balanced weighted chart on the active outer grid, prior to the bare
matching-shell integration (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.compensatingForm_eq_activeOnsiteChart
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (e : Fin m ↪ Fin d) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let q j := finiteVolumeBBFGridMomentum Γ τ (grid j)
    let A j := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid j).2⁻¹)
    let U := lastMode_compensatingChart Γ τ κ ρ s M.physical
    (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (q (e i))) →
    WitnessGridChartBalanced U ∧
      ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal A)) =
        ExteriorAlgebra.map (lastModeGridRestriction e)
          (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) := by
  obtain ⟨hcenter, hcutoff⟩ := M.physicalOuterChart_eq (sourceFastSetup S.family S.member) hP hχ
  simpa only [hP] using S.compensatingForm_eq_activeOnsiteChart_of_chart M.infrared hcenter hcutoff grid e κ ρ s hρ hs

/-- At the physical outer scale, the weighted chart size of the actual
compensation is bounded by the three matched jet coefficients. The
mass coefficient contains a factor of the outer scale that cancels the
quadratic weight, and each slope contains one derivative. -/
theorem lastMode_compensatingChart_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w x, ‖τ w x‖ = 1) (κ ρ : ℝ) (hρ : 0 < ρ) (P : PhysicalDispersionSetup) :
    ‖lastMode_compensatingChart Γ τ κ ρ P.s0.val P‖ ≤
      2 * ρ ^ 2 * (‖P.y.1‖ + ‖P.y.2.1‖ + ‖P.y.2.2‖) := by
  let s := P.s0.val
  have hs : 0 < s := P.s0.property
  let U v (a : Option (Fin 2)) := lastMode_onsiteJetChart Γ τ κ ρ s v
    (a.elim JetMultiIndex.zero JetMultiIndex.unit) (lastMode_compensatingJetCoefficient P v a)
  have horder (a : Fin 2) : (JetMultiIndex.unit a).order = 1 := by
    fin_cases a <;> decide
  have hsum (v : Fin 2) : ∑ a, ‖U v a‖ =
      ρ ^ 2 * (‖P.y.1‖ + ‖P.y.2.1‖ + ‖P.y.2.2‖) := by
    rw [Fintype.sum_option, Fin.sum_univ_two]
    simp only [U, lastMode_onsiteJetChart_norm Γ τ hτ κ ρ s hρ hs,
      Option.elim_none, Option.elim_some, horder, pow_one]
    fin_cases v <;>
      simp [lastMode_compensatingJetCoefficient, JetMultiIndex.zero, JetMultiIndex.order,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.s0.property, s] <;>
      field_simp [P.s0.property.ne'] <;> ring
  change ‖∑ v, ∑ a, U v a‖ ≤ _
  calc
    _ ≤ ∑ v, ‖∑ a, U v a‖ := norm_sum_le _ _
    _ ≤ ∑ v, ∑ a, ‖U v a‖ := Finset.sum_le_sum (fun v _ => norm_sum_le _ _)
    _ = _ := by simp_rw [hsum]; rw [Fin.sum_univ_two]; ring

set_option backward.isDefEq.respectTransparency false in
/-- In the unnormalized terminal moment, the actual ultraviolet
compensation can be replaced with its onsite chart. The covariance uses
only the discarded modes of the combined active and selected array
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.terminalSelectedMoment_eq_with_compensatingChart
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (e : Fin (m + 2) ↪ Fin d) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (g : Fin d → ℂ) (hg : ∀ j, j ∉ Set.range (e ∘ Fin.castAdd 2) → g j = 0)
    (t : ℂ) (V : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let q j := finiteVolumeBBFGridMomentum Γ τ (grid j)
    let A j := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid j).2⁻¹)
    let U := lastMode_compensatingChart Γ τ κ ρ s M.physical
    let B := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let ψ := t • lastModeGridRestriction (e ∘ Fin.natAdd m)
    (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (q (e i))) →
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ
        (NormedSpace.exp (V + bilinearForm d (Matrix.diagonal A))) =
      finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ (NormedSpace.exp (V + B)) := by
  intro Γ p τ q A U B ψ he
  have hchart := (S.compensatingForm_eq_activeOnsiteChart M hP hχ grid e κ ρ s hρ hs he).2
  let R := ExteriorAlgebra.map (lastModeGridRestriction e)
  change R (bilinearForm d (Matrix.diagonal A)) = R B at hchart
  have hexp (Y : Algebra d) : R (NormedSpace.exp Y) = NormedSpace.exp (R Y) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) R R.toLinearMap.continuous_of_finiteDimensional Y
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top Y 0)
  change finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
      (t • lastModeGridRestriction (e ∘ Fin.natAdd m)) _ =
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
      (t • lastModeGridRestriction (e ∘ Fin.natAdd m)) _
  rw [lastMode_terminalSelectedMoment_restrict e g hg,
    lastMode_terminalSelectedMoment_restrict e g hg]
  change finiteVolumeShellMoment _ _ _ (R (NormedSpace.exp _)) =
    finiteVolumeShellMoment _ _ _ (R (NormedSpace.exp _))
  rw [hexp, hexp, map_add, map_add, hchart]

end TiltedIsing.Impl.Transfer

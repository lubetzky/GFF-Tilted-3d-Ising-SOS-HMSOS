-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingFullGridReadout
import all TiltedIsing.Impl.Transfer.LastModeMovingGrid
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection

/-! # The outer compensating jet on the active flavour grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers

/-- The old matched record supplies the outer physical centers and cutoff
required by the geometry-only seed comparison. -/
theorem LastModeMatchedDispersion.physicalOuterChart_eq
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (P : PhysicalDispersionSetup)
    (hP : P = M.physical) (hχ : M.infrared.shell.chi = M.physical.chi) :
    (∀ ν, M.infrared.shell.p ν = physicalDispersionPointCoordinates P ν) ∧
      (∀ q, adaptedInfraredCutoff M.infrared 0 q = physicalDispersionAdaptedCutoff P q) := by
  subst P
  refine ⟨?_, M.outerCutoff_eq_physical_of_profile hχ⟩
  intro ν
  fin_cases ν
  · exact M.center_eq.1.trans M.plus_eq
  · exact M.center_eq.2.trans M.minus_eq

set_option backward.isDefEq.respectTransparency false in
/-- On any active outer flavour-grid mode, the actual moving compensation
is the affine jet of that flavour at the grid displacement. This is the
input needed to represent the compensation by onsite jet rows before the
bare matching shell (eq. (5.21) [`eq:physical-dispersion`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.compensatingJet_eq_activeFlavourJet_of_chart
    (D : AdaptedInfraredCutoffData) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hcenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν)
    (hcutoff : ∀ q, adaptedInfraredCutoff D 0 q =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member) q)
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let q := finiteVolumeBBFGridMomentum Γ τ a
    let k := torusFirstStepActualModeMomentum y a.2⁻¹
    0 < adaptedInfraredCutoff D 0 q →
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member) k =
      if a.1 = 0 then physicalDispersionJetPlus (sourceFastSetup S.family S.member) q
      else physicalDispersionJetMinus (sourceFastSetup S.family S.member) q := by
  intro Γ p τ q k hactive
  have hq : q = physicalTorusChartDifference k (p a.1) := by
    simpa only [inv_inv] using
      lastMode_shiftedGridMomentum_eq_chartDifference T y p a.1 a.2⁻¹
  have hp (ν : Fin 2) :
      p ν = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν := hcenter ν
  let A (ν : Fin 2) := physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member)
    (physicalTorusChartDifference k (physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν))
  have hA : 0 < A a.1 := by
    rw [hq, hp a.1, hcutoff] at hactive
    exact hactive
  have hdisj := witnessMovingCutoff_chartDisjoint S.family S.member k
  change A 0 = 0 ∨ A 1 = 0 at hdisj
  rw [witnessMovingCompensatingJet]
  change (if A 0 = 0 then physicalDispersionJetMinus (sourceFastSetup S.family S.member)
    (physicalTorusChartDifference k (physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) 1))
    else physicalDispersionJetPlus (sourceFastSetup S.family S.member)
      (physicalTorusChartDifference k (physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) 0))) = _
  by_cases ha : a.1 = 0
  · rw [ha] at hA
    rw [ite_eq_right hA.ne', ite_eq_left ha, hq, ha, hp 0]
  · have ha' : a.1 = 1 := Fin.eq_one_of_ne_zero a.1 ha
    rw [ha'] at hA
    rw [ite_eq_left (hdisj.resolve_right hA.ne'), ite_eq_right ha, hq, ha', hp 1]

set_option backward.isDefEq.respectTransparency false in
/-- On any active outer flavour-grid mode, the actual moving compensation
is the affine jet of that flavour at the grid displacement. This is the
input needed to represent the compensation by onsite jet rows before the
bare matching shell (eq. (5.21) [`eq:physical-dispersion`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.compensatingJet_eq_activeFlavourJet
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let q := finiteVolumeBBFGridMomentum Γ τ a
    let k := torusFirstStepActualModeMomentum y a.2⁻¹
    0 < adaptedInfraredCutoff M.infrared 0 q →
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member) k =
      if a.1 = 0 then physicalDispersionJetPlus M.physical q
      else physicalDispersionJetMinus M.physical q := by
  obtain ⟨hcenter, hcutoff⟩ := M.physicalOuterChart_eq (sourceFastSetup S.family S.member) hP hχ
  simpa only [hP] using S.compensatingJet_eq_activeFlavourJet_of_chart M.infrared hcenter hcutoff a

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the moving compensating quadratic to active modes
allows the affine flavour jet to replace the full-grid multiplier.
The embedding may contain both the integrated and the selected modes
of the actual stopped polynomial. -/
theorem LastModeMovingCoordinates.compensatingForm_eq_activeFlavourForm_of_chart
    (D : AdaptedInfraredCutoffData) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hcenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν)
    (hcutoff : ∀ q, adaptedInfraredCutoff D 0 q =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member) q) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (e : Fin m ↪ Fin d) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let q j := finiteVolumeBBFGridMomentum Γ τ (grid j)
    let A j := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid j).2⁻¹)
    let B j := if (grid j).1 = 0 then physicalDispersionJetPlus (sourceFastSetup S.family S.member) (q j)
      else physicalDispersionJetMinus (sourceFastSetup S.family S.member) (q j)
    (∀ i, 0 < adaptedInfraredCutoff D 0 (q (e i))) →
    ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal A)) =
      ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal B)) := by
  intro Γ p τ q A B hae
  rw [lastModeGridRestriction_diagonal _ e.injective, lastModeGridRestriction_diagonal _ e.injective]
  have h : A ∘ e = B ∘ e := funext fun i =>
    S.compensatingJet_eq_activeFlavourJet_of_chart D hcenter hcutoff (grid (e i)) (hae i)
  rw [h]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the moving compensating quadratic to active modes
allows the affine flavour jet to replace the full-grid multiplier.
The embedding may contain both the integrated and the selected modes
of the actual stopped polynomial. -/
theorem LastModeMovingCoordinates.compensatingForm_eq_activeFlavourForm
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (e : Fin m ↪ Fin d) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let q j := finiteVolumeBBFGridMomentum Γ τ (grid j)
    let A j := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid j).2⁻¹)
    let B j := if (grid j).1 = 0 then physicalDispersionJetPlus M.physical (q j)
      else physicalDispersionJetMinus M.physical (q j)
    (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (q (e i))) →
    ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal A)) =
      ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal B)) := by
  obtain ⟨hcenter, hcutoff⟩ := M.physicalOuterChart_eq (sourceFastSetup S.family S.member) hP hχ
  simpa only [hP] using S.compensatingForm_eq_activeFlavourForm_of_chart M.infrared hcenter hcutoff grid e

end TiltedIsing.Impl.Transfer

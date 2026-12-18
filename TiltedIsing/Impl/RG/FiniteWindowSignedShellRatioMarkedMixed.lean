-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioMarkedStep
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherPolarization
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.RG.FiniteWindowStagedHigherFactoring

/-! # Mixed directional estimates for the varied normalized shell -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem normalizedFieldLog_analyticAt (w : Window)
    (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ) (X : PreparedCoords w)
    (hVac : scalarPart (integrate C (packet9ShellOfCoordinates X)) ≠ 0) :
    AnalyticAt ℂ (fun A : PreparedCoords w => fun U => (basis _).coord U
      (logNormalized (integrate C (packet9ShellOfCoordinates A)))) X := by
  have hA : Packet9FiniteWindowAlgCoordsAnalytic
      (packet9ShellOfCoordinates : PreparedCoords w → Alg (irDim (packet7InitialRadius w.D) w.L)) X := by
    intro U
    simp only [stagedShell_coord]
    let proj : PreparedCoords w →L[ℂ] ℂ := ContinuousLinearMap.proj U
    exact proj.analyticAt X
  have hf : Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : PreparedCoords w => integrate C (packet9ShellOfCoordinates A)) X :=
    packet9PilotCoordsLinearMap (partialWick C)
      (packet9PilotCoordsExpTrunc (packet9PilotCoordsLinearMap substitute.toLinearMap hA))
  exact AnalyticAt.pi (packet9PilotCoordsLogNormalized hf hVac)

private theorem diagonal_coord_iteratedDeriv_eq (w : Window)
    (f : PreparedCoords w → PreparedCoords w) (X Y : PreparedCoords w)
    (k : ℕ) (hf : ContDiffAt ℂ k f X)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    iteratedDeriv k (fun z : ℂ => f (X + z • Y) U) 0 =
      iteratedFDeriv ℂ k f X (fun _ => Y) U := by
  let g (x : PreparedCoords w) := f (X+x)
  let E : PreparedCoords w →L[ℂ] ℂ := ContinuousLinearMap.proj U
  let L : ℂ →L[ℂ] PreparedCoords w := (1 : ℂ →L[ℂ] ℂ).smulRight Y
  have hf' : ContDiffAt ℂ k f (X+0) := by simpa only [add_zero] using hf
  have hg : ContDiffAt ℂ k g 0 := hf'.comp 0 (by fun_prop)
  have hg₀ : ContDiffAt ℂ k g (L 0) := by simpa only [map_zero] using hg
  have hComp := hg₀.comp 0 L.contDiff.contDiffAt
  have hEval := E.iteratedFDeriv_comp_left hComp (i := k) le_rfl
  have hShift : iteratedFDeriv ℂ k g 0 = iteratedFDeriv ℂ k f X := by
    simpa only [add_zero] using iteratedFDeriv_comp_add_left (f := f) k X 0
  change iteratedDeriv k (E ∘ (g ∘ L)) 0 = _
  have hPath : iteratedDeriv k (E ∘ (g ∘ L)) 0 = E (iteratedDeriv k (g ∘ L) 0) :=
    congrArg (fun Q : ContinuousMultilinearMap ℂ (fun _ : Fin k => ℂ) ℂ => Q (fun _ => 1)) hEval
  rw [hPath]
  unfold iteratedDeriv
  rw [iteratedFDeriv_at_zero_comp_linear L hg, hShift]
  simp [E, L, ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- The normalized, divided shell map has a mixed derivative bound in the
product of the incoming staged seminorms. The factorial and the
polarization factor depend only on the number of marked directions. -/
theorem stagedNormalizedStep_mixed_bound_atPrescribedRatios_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A F : ℝ, 1 ≤ A ∧ 1 ≤ F ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z zNext : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let C := stagedShellCov w j z
      ‖z‖ ≤ 1/2 → 1 ≤ stagedScale j*L → ‖zNext‖ ≤ 1/201 →
      ∀ H κ t : ℝ, 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → 0 ≤ t → 2*(A*t) ≤ 1/2 →
      ∀ X : PreparedCoords w, X ∈ PreparedTame w →
      stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
      scalarPart (integrate C (packet9ShellOfCoordinates X)) ≠ 0 →
      Summable (fun n => ‖scalarPart (stepLogCoefficient C
        (substitute (packet9ShellOfCoordinates X)) n)‖) →
      ∀ k : ℕ, 0 < k → ∀ y : Fin k → PreparedCoords w, (∀ i, y i ∈ PreparedTame w) →
      let f (a : PreparedCoords w) : PreparedCoords w := stagedFieldDivision w (1+zNext)⁻¹
        (fun U => (basis _).coord U (logNormalized (integrate C (packet9ShellOfCoordinates a))))
      stagedSeminormOf w H (j+1) (iteratedFDeriv ℂ k f X y) ≤
        (2^(k+1) * (k.factorial : ℝ) * (A*F)^(k-1) * (k : ℝ)^k / k.factorial) *
          ∏ i, stagedSeminormOf w H j (y i) := by
  obtain ⟨A,F,hA,hF,hBound⟩ := stagedNormalizedStep_diagonal_bound_atPrescribedRatios_of_ordinaryCap P
  refine ⟨A,F,hA,hF,?_⟩
  intro i z zNext j L hL N w C hz hR hzNext H κ t hH hκ ht hSmall X hX hCap hv hVac k hk y hy f
  let G (a : PreparedCoords w) : PreparedCoords w := fun U => (basis _).coord U
    (logNormalized (integrate C (packet9ShellOfCoordinates a)))
  let Div := (stagedFieldDivision w (1+zNext)⁻¹).toContinuousLinearMap
  let S : Submodule ℂ (PreparedCoords w) :=
    { carrier := PreparedTame w
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb U hU => by
        change a U + b U = 0
        rw [ha U hU, hb U hU, add_zero]
      smul_mem' := fun c a ha U hU => by
        change c * a U = 0
        rw [ha U hU, mul_zero] }
  have hG : AnalyticAt ℂ G X := normalizedFieldLog_analyticAt w C X hv
  have hf : ContDiffAt ℂ ⊤ f X := Div.contDiff.contDiffAt.comp X hG.contDiffAt
  let B := 2^(k+1) * (k.factorial : ℝ) * (A*F)^(k-1)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hF₀ : 0 ≤ F := zero_le_one.trans hF
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine stagedSeminorm_multilinear_le_of_diagonal S (stagedSeminormOf w H j)
    (stagedSeminormOf w H (j+1)) k (iteratedFDeriv ℂ k f X)
    (fun v σ => hf.iteratedFDeriv_comp_perm v σ) hB ?_ y hy
  intro Y hY
  have hEq : iteratedFDeriv ℂ k f X (fun _ => Y) =
      Div (fun U => iteratedDeriv k (fun a : ℂ => G (X+a • Y) U) 0) := by
    change iteratedFDeriv ℂ k (Div ∘ G) X (fun _ => Y) = _
    rw [Div.iteratedFDeriv_comp_left (hG.contDiffAt (n := k)) le_rfl]
    apply congrArg Div
    funext U
    exact (diagonal_coord_iteratedDeriv_eq w G X Y k hG.contDiffAt U).symm
  rw [hEq]
  exact hBound i z zNext j L hL N hz hR hzNext H κ t hH hκ ht hSmall
    X Y hX hY hCap hVac k hk

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

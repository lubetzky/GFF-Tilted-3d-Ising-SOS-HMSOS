-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLastPreparation
import all TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioMarkedMixed
public import TiltedIsing.Impl.RG.FiniteWindowTestedJetCalculus

/-! # Marked jets of the actual next preparation on a prescribed ratio prefix -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Marked derivatives of the actual prepared successor are bounded by
the ordered partitions of the incoming direction tuple. The outgoing
kinetic subtraction is constant in the source amplitude. -/
theorem packet9SignedPreparedStep_jet_le_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A F : ℝ, 1 ≤ A ∧ 1 ≤ F ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z zNext : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let C := stagedShellCov w j z
      ‖z‖ ≤ 1/2 → 1 ≤ stagedScale j*L → ‖zNext‖ ≤ 1/201 →
      ∀ H κ t : ℝ, 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → 0 ≤ t → 2*(A*t) ≤ 1/2 →
      ∀ (m : ℕ) (U : (Fin m → ℂ) → PreparedCoords w),
      let X := U 0
      let V (a : Fin m → ℂ) := logNormalized (integrate C (packet9ShellOfCoordinates (U a)))
      let next (a : Fin m → ℂ) : PreparedCoords w := fun S => (basis _).coord S
        (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L zNext (V a))
      let price (n : ℕ) := 2^(n+1) * (n.factorial : ℝ) * (A*F)^(n-1) * (n : ℝ)^n / n.factorial
      AnalyticAt ℂ U 0 → X ∈ PreparedTame w →
      (∀ n, 0 < n → ∀ y : Fin n → Fin m → ℂ, iteratedFDeriv ℂ n U 0 y ∈ PreparedTame w) →
      stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
      scalarPart (integrate C (packet9ShellOfCoordinates X)) ≠ 0 →
      Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute (packet9ShellOfCoordinates X)) n)‖) →
      ∀ k : ℕ, 0 < k → ∀ y : Fin k → Fin m → ℂ,
      stagedSeminormOf w H (j+1) (iteratedFDeriv ℂ k next 0 y) ≤
        ∑ p : OrderedFinpartition k, price p.length * ∏ a,
          stagedSeminormOf w H j (iteratedFDeriv ℂ (p.partSize a) U 0 (y ∘ p.emb a)) := by
  obtain ⟨A,F,hA,hF,hBound⟩ := stagedNormalizedStep_mixed_bound_atPrescribedRatios_of_ordinaryCap P
  refine ⟨A,F,hA,hF,?_⟩
  intro i z zNext j L hL N w C hz hR hzNext H κ t hH hκ ht hSmall m U X V next price
    hU hX hTame hCap hv hVac k hk y
  let G (a : PreparedCoords w) : PreparedCoords w := fun S => (basis _).coord S
    (logNormalized (integrate C (packet9ShellOfCoordinates a)))
  let Div := (stagedFieldDivision w (1+zNext)⁻¹).toContinuousLinearMap
  let f := Div ∘ G
  have hG : AnalyticAt ℂ G X := normalizedFieldLog_analyticAt w C X hv
  have hF : ContDiffAt ℂ k f X := Div.contDiff.contDiffAt.comp X hG.contDiffAt
  have hComp : ContDiffAt ℂ k (G ∘ U) 0 := hG.contDiffAt.comp 0 hU.contDiffAt
  have hEq : iteratedFDeriv ℂ k next 0 y = iteratedFDeriv ℂ k (f ∘ U) 0 y := by
    change iteratedFDeriv ℂ k next 0 y = iteratedFDeriv ℂ k (Div ∘ (G ∘ U)) 0 y
    rw [Div.iteratedFDeriv_comp_left hComp le_rfl]
    funext S
    exact packet9SignedShell_prepared_jet_coord w zNext hk y V S hComp
  rw [hEq, iteratedFDeriv_comp_apply_sum hF hU.contDiffAt]
  refine (seminorm_sum_le (stagedSeminormOf w H (j+1)) _ _).trans
    (Finset.sum_le_sum fun p _ => ?_)
  exact hBound i z zNext j L hL N hz hR hzNext H κ t hH hκ ht hSmall X hX hCap hv hVac
    p.length (p.length_pos hk) _ (fun a => hTame _ (p.partSize_pos a) _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

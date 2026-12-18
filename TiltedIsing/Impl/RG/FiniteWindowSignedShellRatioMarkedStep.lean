-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioMarkedSeries
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioFree
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherOrderInfimum
import TiltedIsing.Impl.RG.FiniteWindowStagedFactoring

/-! # Uniform directional derivative prices at prescribed shell ratios -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The directional derivatives of the normalized Gaussian field log
have a period-uniform seminorm bound at independently prescribed ratios.
The one-vertex order uses the free Wick term. All remaining orders are
summed using the incoming ordinary cap. -/
theorem stagedNormalizedStep_diagonal_bound_atPrescribedRatios_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A F : ℝ, 1 ≤ A ∧ 1 ≤ F ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z zNext : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let C := stagedShellCov w j z
      ‖z‖ ≤ 1/2 → 1 ≤ stagedScale j*L → ‖zNext‖ ≤ 1/201 →
      ∀ H κ t : ℝ, 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → 0 ≤ t → 2*(A*t) ≤ 1/2 →
      ∀ X Y : PreparedCoords w, X ∈ PreparedTame w → Y ∈ PreparedTame w →
      stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
      Summable (fun n => ‖scalarPart (stepLogCoefficient C
        (substitute (packet9ShellOfCoordinates X)) n)‖) →
      ∀ k : ℕ, 0 < k →
      let D (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
        iteratedDeriv k (fun u : ℂ => (basis _).coord U
          (logNormalized (integrate C (packet9ShellOfCoordinates (X + u • Y))))) 0
      stagedSeminormOf w H (j+1) (stagedFieldDivision w (1+zNext)⁻¹ D) ≤
        (2^(k+1) * (k.factorial : ℝ) * (A*F)^(k-1)) * (stagedSeminormOf w H j Y)^k := by
  obtain ⟨A,F,hA,hF,hBound⟩ := stagedHigherOrder_outgoing_le_atPrescribedRatios_of_ordinaryCap P
  refine ⟨A,F,hA,hF,?_⟩
  intro i z zNext j L hL N w C hz hR hzNext H κ t hH hκ ht hSmall X Y hX hY hCap hVac k hk D
  let d := (1+zNext)⁻¹
  let B := stagedSeminormOf w H j Y
  have hB : 0 ≤ B := apply_nonneg _ _
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hF₀ : 0 ≤ F := zero_le_one.trans hF
  let G := (k.factorial : ℝ) * (A*F)^(k-1) * B^k
  let M (p : ℕ) := (G*2^k)*(1/2 : ℝ)^p
  have hM : Summable M :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left _
  have hM₀ (p : ℕ) : 0 ≤ M p := by dsimp [M,G]; positivity
  refine (stagedNormalizedStep_diagonal_bound_of_orderMass w C d j H X Y hX hY
    hVac k M hM hM₀ ?_).trans_eq ?_
  · intro p
    by_cases hkp : 2 ≤ k+p
    · refine (hBound i z zNext j L hL N hz hR hzNext H κ t hH hκ ht X Y hY hCap k p hk hkp).trans ?_
      apply ENNReal.ofReal_le_ofReal
      change G * ((↑((p+k).choose k) : ℝ) * (A*t)^p) ≤ M p
      have hChoose : (↑((p+k).choose k) : ℝ) ≤ (2 : ℝ)^(p+k) := by
        exact_mod_cast Nat.choose_le_two_pow (p+k) k
      calc
        _ ≤ G * (2^(p+k) * (A*t)^p) := by gcongr
        _ = (G*2^k) * (2*(A*t))^p := by rw [pow_add, mul_pow]; ring
        _ ≤ _ := by
          dsimp only [M]
          gcongr
    · have hk₁ : k = 1 := by omega
      have hp₀ : p = 0 := by omega
      subst k
      subst p
      let Y₀ := stagedLowModeProjection w Y
      have hJet (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
          ((1+0).factorial : ℂ) * ((0 : ℕ).factorial : ℂ)⁻¹ *
            stagedCumulantTestWithCovariance w C U (1+0)
              (Fin.append (fun _ : Fin 1 => Y) (fun _ : Fin 0 => X)) =
                stagedFreeStep w j z Y₀ U := by
        have hArg : Fin.append (fun _ : Fin 1 => Y) (fun _ : Fin 0 => X) =
            (fun _ : Fin 1 => Y) := by
          funext u
          exact Fin.addCases (fun a => Fin.append_left _ _ a) (fun a => a.elim0) u
        simp only [hArg, Nat.add_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
          inv_one, mul_one, one_mul, C, stagedCumulantTestWithCovariance_one_atPrescribedRatio,
          stagedFreeStep_apply, Y₀, staged_substitute_shell_proj w Y hY]
      let v₀ : PreparedCoords w := fun U =>
        ((1+0).factorial : ℂ) * ((0 : ℕ).factorial : ℂ)⁻¹ *
          stagedCumulantTestWithCovariance w C U (1+0)
            (Fin.append (fun _ : Fin 1 => Y) (fun _ : Fin 0 => X))
      change stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedFieldDivision w d v₀)) ≤ _
      have hEq : v₀ = stagedFreeStep w j z Y₀ := funext hJet
      rw [hEq]
      have h := stagedFreeStep_outgoingSeminorm_le_atPrescribedRatios w hH j z zNext hz hzNext
        Y₀ (stagedLowModeProjection_idem _ _)
      simp only [stagedSeminormOf_apply, Y₀, stagedLowModeProjection_idem] at h
      have h' := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_toReal (packet9StagedHfin H w (j+1) _),
        ENNReal.ofReal_toReal (packet9StagedHfin H w j _)] at h'
      refine h'.trans ?_
      rw [← ENNReal.ofReal_toReal (packet9StagedHfin H w j Y)]
      apply ENNReal.ofReal_le_ofReal
      change B ≤ M 0
      simp only [M, G, Nat.factorial_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
        pow_one, mul_one]
      linarith
  · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)]
    dsimp only [G]
    rw [pow_succ]
    ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

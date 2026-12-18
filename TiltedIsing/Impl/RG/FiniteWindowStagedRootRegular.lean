-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootBound
public import TiltedIsing.Impl.RG.FiniteWindowStagedRootOrderInfimum
import TiltedIsing.Impl.RG.FiniteWindowStagedRootUnary
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherOrders
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Summing the ordinary orders of a regular scalar root -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

/-- On a regular shell the ordinary cap supplies a summable price for
every positive derivative order of the scalar root. -/
theorem packet9PreparedShellRoot_regular_bound_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        j < jointStop w → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ stagedScale j * L →
        ∀ H κ t : ℝ, 20 * Real.sqrt stagedWordConst ≤ H →
          16 * Real.sqrt (max 1 (384 / Real.pi^2)) ≤ H → 0 ≤ κ → 0 ≤ t → t ≤ t₀ →
        ∀ X : PreparedCoords w, X ∈ PreparedTame w →
          scalarPart (integrate (stagedStepCov w g j) (packet9ShellOfCoordinates X)) ≠ 0 →
          stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
        (∀ Y ∈ PreparedTame w, ∃ ρ : ℝ, 0 < ρ ∧
          ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ m : ℕ → ℝ,
            Summable m ∧ ∀ p (z : ℂ), ‖z‖ < ρ →
              ‖stagedCumulantTest w g j S p (fun _ => X + z • Y)‖ ≤ m p) →
        ∀ n : ℕ, 0 < n → ∀ y : Fin n → PreparedCoords w, (∀ a, y a ∈ PreparedTame w) →
          ‖iteratedFDeriv ℂ n (packet9PreparedShellRoot w g j X) X y‖ ≤
            (2^(n+1) * (n : ℝ)^n) * ∏ a, stagedSeminormOf w H j (y a) := by
  classical
  obtain ⟨A, hA, hOrder⟩ := stagedRootOrder_scalar_le_of_ordinaryCap P
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨(2*A)⁻¹, by positivity, ?_⟩
  intro i g j L hL N w hj hz hSide H κ t hH hH' hκ ht ht₀ X hX hv hCap hEnv n hn y hy
  have hAt : A*t ≤ 1/2 := by
    rw [← one_div] at ht₀
    have h := (le_div_iff₀ (by positivity : 0 < 2*A)).mp ht₀
    nlinarith
  have hCov : packet9PreparedShellCovariance w g j = stagedStepCov w g j := by
    rw [packet9PreparedShellCovariance, if_pos hj]
  let K : ℝ := n.factorial * 2^(n+1)
  have h := packet9PreparedShellRoot_bound_of_connectedOrderMass w g j H X hX
    (by rw [hCov]; exact hv) n hn (K := K) (by unfold K; positivity)
  have hAux : ∀ Y ∈ PreparedTame w, ∃ ρ > (0 : ℝ),
      let C := packet9PreparedShellCovariance w g j
      let S (z : ℂ) := substitute (packet9ShellOfCoordinates (X + z • Y))
      (∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ b : ℕ → ℝ,
        Summable b ∧ ∀ p (z : ℂ), ‖z‖ < ρ →
          ‖(basis _).coord U (stepLogCoefficient C (S z) p)‖ ≤ b p) ∧
      ∃ M : ℕ → ℝ, Summable M ∧
        (∀ p, ‖iteratedDeriv n (fun z : ℂ => scalarPart (stepLogCoefficient C (S z) p)) 0‖ ≤ M p) ∧
        (∑' p, M p) ≤ K * (stagedSeminormOf w H j Y)^n := by
    intro Y hY
    obtain ⟨ρ, hρ, hEnvY⟩ := hEnv Y hY
    refine ⟨ρ, hρ, ?_, ?_⟩
    · simpa only [hCov, stagedCumulantTest_diag] using hEnvY
    let m (p : ℕ) := ((n.factorial : ℝ) * (stagedSeminormOf w H j Y)^n) *
      ((p+n).choose n * (1/2 : ℝ)^p)
    let M (p : ℕ) := if n ≤ p then m (p-n) else 0
    have hhalf : ‖(1/2 : ℝ)‖ < 1 := by norm_num
    have hm : Summable m := (summable_choose_mul_geometric_of_norm_lt_one n hhalf).mul_left _
    have hM (p : ℕ) : M (p+n) = m p := by simp [M, Nat.le_add_left]
    have hSummable : Summable M :=
      (summable_nat_add_iff n).mp (by simpa only [hM] using hm)
    refine ⟨M, hSummable, ?_, ?_⟩
    · intro p
      change ‖iteratedDeriv n (fun z : ℂ => (basis _).coord ∅
        (stepLogCoefficient (packet9PreparedShellCovariance w g j)
          (substitute (packet9ShellOfCoordinates (X + z • Y))) p)) 0‖ ≤ M p
      simp only [hCov, ← stagedCumulantTest_diag]
      by_cases hp : n ≤ p
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
        rw [stagedCumulantTest_iteratedDeriv_path_pack w g j ∅ X Y hX hY]
        rw [show M (n+k) = m k by rw [Nat.add_comm n k, hM]]
        by_cases hs : 2 ≤ n+k
        · refine (hOrder i g j L hL N hz hSide H κ t hH' hκ ht X Y hY hCap n k hn hs).trans ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hA₀.le ht) hAt _) (by positivity))
            (by positivity)
        · have hn' : n = 1 := by omega
          have hk' : k = 0 := by omega
          subst n
          subst k
          have hAppend : Fin.append (fun _ : Fin 1 => Y) (fun _ : Fin 0 => X) = fun _ => Y := by
            funext a
            exact Fin.addCases (fun i => Fin.append_left ..) (fun i => Fin.elim0 i) a
          simp only [hAppend, Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.factorial_zero,
            Nat.cast_one, inv_one, one_mul, pow_one, pow_zero, Nat.choose_self, mul_one, m]
          exact stagedCumulantTest_one_scalar_le_seminorm w g j H hH hz Y hY
      · rw [stagedCumulantTest_iteratedDeriv_path]
        have he : (Finset.univ.filter (fun S : Finset (Fin p) => S.card = n)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro S hS
          have h := Finset.card_le_univ S
          simp only [Fintype.card_fin, (Finset.mem_filter.mp hS).2] at h
          exact hp h
        simp [he, M, hp]
    · rw [← hSummable.sum_add_tsum_nat_add n]
      simp only [hM, m, tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one n hhalf]
      have hZero : (∑ p ∈ Finset.range n, M p) = 0 :=
        Finset.sum_eq_zero fun p hp => if_neg (not_le.mpr (Finset.mem_range.mp hp))
      rw [hZero, zero_add]
      have hTwo : (1 : ℝ) / (1-1/2)^(n+1) = 2^(n+1) := by
        rw [show (1 : ℝ) - 1/2 = (2 : ℝ)⁻¹ by norm_num, one_div, inv_pow, inv_inv]
      rw [hTwo]
      unfold K
      exact le_of_eq (by ring)
  have hPrice := h hAux y hy
  refine hPrice.trans_eq ?_
  congr 1
  unfold K
  field_simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

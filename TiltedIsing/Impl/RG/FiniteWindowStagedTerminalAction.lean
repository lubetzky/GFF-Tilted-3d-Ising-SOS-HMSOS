-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedTerminalIncoming
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherOrderInfimum
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCarry
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple
import TiltedIsing.Impl.RG.FiniteWindowStagedWordMain

/-! # Small incoming action for the terminal integration -/

public section

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The last regular shell produces a small action in the plain seminorm
of the stop. The ordinary cap pays for its Haar restoration, and the
connected sum uses the same field weight at both stages. -/
theorem stagedTerminalSeminorm_le_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ) {m : ℕ} (F : Fourier m),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      let X := packet9PreparedShellCoordinates w g F j 0
      8 ≤ packet9TorusSize w.D w.L 0 → j+1 = jointStop w →
      ‖zAt w g j‖ ≤ 1/2 → 1 ≤ stagedScale j * L →
      ∀ H κ t : ℝ, 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → 0 ≤ t → t ≤ t₀ →
      X ∈ PreparedTame w → stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
      (∀ S, Summable fun n => ‖stagedCumulantTest w g j S n (fun _ => X)‖) →
      stagedSeminormOf w H (jointStop w) (packet9PreparedShellCoordinates w g F
        (jointStop w) 0) ≤ 2048*t := by
  classical
  obtain ⟨A, B, hA, hB, hOrders⟩ := stagedHigherOrder_outgoing_le_of_ordinaryCap P
  have hAB : 0 < A*B := mul_pos (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hB)
  refine ⟨(2048*(A*B))⁻¹, by positivity, ?_⟩
  intro i g j L hL N m F w X hSize hj hz hs H κ t hH hκ ht ht₀ hX hCap hSum
  let v := 1024*t
  have hv : 0 ≤ v := mul_nonneg (by norm_num) ht
  have hXν : stagedSeminormOf w H j X ≤ v := by
    rw [stagedSeminormOf_apply]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (stagedNuExt_le_ordinaryCap_at_lastRegular w hSize j hj H κ t hκ X hCap)).trans_eq
        (ENNReal.toReal_ofReal hv)
  have hSmall : A*B*v ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2048*(A*B))).mp
      (by simpa only [one_div] using ht₀ : t ≤ 1 / (2048*(A*B)))
    dsimp only [v]
    linarith only [h, show 2048 * (A * B) * t = 2 * (A * B * (1024 * t)) by ring]
  have hZ : stagedStepZ w g j = 0 := by simp [stagedStepZ, hj]
  have hDiv (Y : PreparedCoords w) : stagedStepDivision w g j Y = Y := by
    funext S
    simp [stagedStepDivision, stagedFieldDivision_apply, hZ]
  let a (n : ℕ) (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
    stagedCumulantTest w g j S n (fun _ => X)
  let ν := stagedSeminormOf w H (j+1)
  have hν (n : ℕ) (hn : 2 ≤ n) : ν (a n) ≤ v * (1/2 : ℝ)^(n-1) := by
    have hzNorm : ‖stagedStepZ w g j‖ ≤ 1/201 := by rw [hZ, norm_zero]; norm_num
    have hRaw := hOrders i g j L hL N hz hs hzNorm H κ t hH hκ ht X X hX hCap n 0 hn
    have hAppend : Fin.append (fun _ : Fin n => X) (fun _ : Fin 0 => X) = fun _ => X := by
      funext a
      exact Fin.addCases (fun i => Fin.append_left ..) (fun i => Fin.elim0 i) a
    dsimp only at hRaw
    simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
      Nat.zero_add, Nat.choose_self, pow_zero, hAppend] at hRaw
    let u := stagedSeminormOf w H j X
    have hu : 0 ≤ u := apply_nonneg _ _
    change stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedStepDivision w g j
      ((n.factorial : ℂ) • a n))) ≤ ENNReal.ofReal ((n.factorial : ℝ) * (A*B)^(n-1) * u^n) at hRaw
    rw [hDiv] at hRaw
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw
    change ν ((n.factorial : ℂ) • a n) ≤
      (ENNReal.ofReal ((n.factorial : ℝ) * (A*B)^(n-1) * u^n)).toReal at h'
    rw [map_smul_eq_mul, Complex.norm_natCast, ENNReal.toReal_ofReal (by positivity)] at h'
    have hFact : 0 < (n.factorial : ℝ) := by positivity
    rw [mul_assoc] at h'
    have hOrd : ν (a n) ≤ (A*B)^(n-1) * u^n := le_of_mul_le_mul_left h' hFact
    have hXv : A*B*u ≤ 1/2 := (mul_le_mul_of_nonneg_left hXν hAB.le).trans hSmall
    have hn' : (n-1)+1 = n := Nat.sub_add_cancel (by omega)
    have hPower : u^n = u^(n-1) * u := by rw [← pow_succ, hn']
    refine hOrd.trans ?_
    rw [hPower, ← mul_assoc, ← mul_pow, mul_comm]
    exact mul_le_mul hXν (pow_le_pow_left₀ (mul_nonneg hAB.le hu) hXv _) (by positivity) hv
  have hν₁ : ν (a 1) ≤ v := by
    have hEq : a 1 = stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w X) := by
      funext S
      rw [← stagedCumulantTest_one w g j S (stagedLowModeProjection w X)]
      simp only [a, stagedCumulantTest_apply, staged_substitute_shell_proj w X hX]
    rw [hEq]
    have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 20 * Real.sqrt stagedWordConst).trans hH
    have hCarry := stagedSeminorm_fieldDivision_le w H hH₀ j 0 (by simp)
      (packet9StagedHfin H w j) (packet9StagedHfin H w (j+1)) (stagedLowModeProjection w X)
    have hFree := packet9StagedFreeContraction_of_guards w g j (packet9StagedHfin H w)
      (PreparedTame w) hH hz (by omega) X hX
    rw [hDiv] at hFree
    have hDiv₁ : stagedFieldDivision w 1 (stagedLowModeProjection w X) =
        stagedLowModeProjection w X := by
      simpa only [stagedStepDivision, hZ, add_zero, inv_one] using (hDiv (stagedLowModeProjection w X))
    simp only [add_zero, inv_one, hDiv₁] at hCarry
    rw [stagedSeminorm_proj, stagedSeminorm_proj] at hCarry
    have hC : 8 * (stagedWordConst / H^2) + 201/400 ≤ 1 := by
      have hHp : 0 < H := lt_of_lt_of_le (by have := Real.sqrt_pos.2 stagedWordConst_pos; positivity) hH
      have hR : stagedWordConst / H^2 ≤ 1/400 := by
        apply (div_le_iff₀ (by positivity)).2
        have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ 20 * Real.sqrt stagedWordConst) hH 2
        rw [mul_pow, Real.sq_sqrt stagedWordConst_pos.le] at hSq
        linarith
      linarith
    have hTriangle := map_add_le_add ν
      (stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w X) - stagedLowModeProjection w X)
      (stagedLowModeProjection w X)
    rw [sub_add_cancel] at hTriangle
    rw [show ν (stagedLowModeProjection w X) = ν X from
      stagedSeminorm_proj w H (j+1) (packet9StagedHfin H w (j+1)) X] at hTriangle
    refine hTriangle.trans ((add_le_add hFree hCarry).trans ?_)
    rw [← add_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) hC).trans hXν
  rw [packet9PreparedShellCoordinates_stop_eq_undivided w g F j hj, ← hj]
  have hzero : a 0 = 0 := by
    funext S
    simp [a, stagedCumulantTest_diag, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hSumA : HasSum (fun n => stagedLowModeProjection w (a n)) (stagedLowModeProjection w
      (stagedUndividedStep w g j X)) := by
    refine Pi.hasSum.mpr fun S => ?_
    simp only [stagedLowModeProjection_apply]
    by_cases hS : stagedLowModeMask w S
    · simp only [hS, if_true]
      rw [(stagedUndividedStep_of_summable w g j X (hX ∅ (Or.inl rfl)) hSum S hS.1).1]
      exact ((hSum S).of_norm).hasSum
    · simp only [hS, if_false, hasSum_zero]
  let μ (V : PreparedCoords w) := stagedNuExt w H (j+1) (stagedLowModeProjection w V)
  have hGauge := gauge_tsum_le μ (by simp [μ, stagedNuExt_zero])
    (stagedNuProj_add_le w H (j+1))
    (fun c V => by simpa only [μ, map_smul] using
      stagedNuExt_smul_le w H (j+1) c (stagedLowModeProjection w V))
    (fun S => packet9StagedHfin H w (j+1) _) hSumA
  simp only [μ, stagedLowModeProjection_idem] at hGauge
  let b (n : ℕ) := if n = 0 then 0 else v * (1/2 : ℝ)^(n-1)
  have hb₀ (n : ℕ) : 0 ≤ b n := by unfold b; split <;> positivity
  have hb : Summable b := (summable_nat_add_iff 1).mp (by
    simpa [b] using (summable_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
      (by norm_num)).mul_left v)
  have hbSum : (∑' n, b n) = 2*v := by
    rw [← hb.sum_add_tsum_nat_add 1]
    have hg : (∑' n : ℕ, (1/2 : ℝ)^n) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
        (by norm_num : (1/2 : ℝ) < 1)]
      norm_num
    simp only [Finset.sum_range_one, b, if_pos rfl, zero_add, Nat.add_one_ne_zero, if_false,
      Nat.add_sub_cancel]
    rw [tsum_mul_left, hg]
    norm_num
    ring
  have hEach (n : ℕ) : μ (a n) ≤ ENNReal.ofReal (b n) := by
    change stagedNuExt w H (j+1) (stagedLowModeProjection w (a n)) ≤ _
    rw [← ENNReal.ofReal_toReal (packet9StagedHfin H w (j+1) (a n))]
    apply ENNReal.ofReal_le_ofReal
    change ν (a n) ≤ b n
    rcases n with _ | n
    · simp [hzero, b, ν]
    · rcases n with _ | n
      · simpa [b] using hν₁
      · simpa [b] using hν (n+2) (by omega)
  rw [stagedSeminormOf_apply]
  have hgauge : stagedNuExt w H (j+1) (stagedLowModeProjection w
      (stagedUndividedStep w g j X)) ≤ ENNReal.ofReal (2*v) := by
    refine hGauge.trans ((ENNReal.tsum_le_tsum hEach).trans_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg hb₀ hb, hbSum]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgauge
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*v)] at hreal
  exact hreal.trans_eq (by unfold v; ring)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

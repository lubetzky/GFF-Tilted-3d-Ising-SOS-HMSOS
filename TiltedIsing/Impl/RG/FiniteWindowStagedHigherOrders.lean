-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedHigherDerivative
import all TiltedIsing.Impl.RG.FiniteWindowStagedMixedSlot
import Mathlib.Logic.Equiv.Fintype

/-! # Packing marked slots before summing ordinary connected orders -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters TiltedIsing.Impl.Grassmann

private theorem stagedCumulantTestWithCovariance_comp_perm_of_tame (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) {r : ℕ}
    (a : Fin r → PreparedCoords w) (ha : ∀ i, a i ∈ PreparedTame w)
    (σ : Equiv.Perm (Fin r)) :
    stagedCumulantTestWithCovariance w C U r (a ∘ σ) = stagedCumulantTestWithCovariance w C U r a := by
  let X (i : Fin r) := splitAlg (substitute (packet9ShellOfCoordinates (a i)))
  have hEven (i : Fin r) : Packet9ReferenceEven (packet9ShellOfCoordinates (a i)) := by
    apply stagedShell_even_of_odd_coord_zero
    intro S hS
    rw [stagedShell_coord]
    exact ha i S (Or.inr hS)
  have hCom (i k : Fin r) : Commute (X i) (X k) :=
    ((hEven i).commute _).map (splitAlg.comp substitute)
  have hp := referenceUV_gaussianCovarianceJointCumulant_permute
    (Matrix.diagonal C) X hCom σ
  rw [stagedCumulantTestWithCovariance_apply, stagedCumulantTestWithCovariance_apply]
  change _ * (basis _).coord U (phiEmbed (gaussianCovarianceJointCumulant _ (X ∘ σ))) =
    _ * (basis _).coord U (phiEmbed (gaussianCovarianceJointCumulant _ X))
  rw [hp]

/-- Pack the (k) direction slots before the (p) ordinary slots. The
binomial count and the derivative factorial turn the original logarithmic
factor into the ordinary order divisor (p!). -/
theorem stagedCumulantTestWithCovariance_iteratedDeriv_path_pack (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (X Y : PreparedCoords w) (hX : X ∈ PreparedTame w) (hY : Y ∈ PreparedTame w) (k p : ℕ) :
    iteratedDeriv k (fun z : ℂ => stagedCumulantTestWithCovariance w C U (k + p) (fun _ => X + z • Y)) 0 =
      ((k + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
        stagedCumulantTestWithCovariance w C U (k + p) (Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X)) := by
  classical
  rw [stagedMultilinearTest_iteratedDeriv_path]
  let S₀ := (Finset.univ : Finset (Fin k)).map (Fin.castAddEmb p)
  let a (S : Finset (Fin (k + p))) := S.piecewise (fun _ => Y) (fun _ => X)
  have h₀ : S₀.card = k := by simp [S₀]
  have hApp : a S₀ = Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X) := by
    funext i
    refine Fin.addCases (m := k) (n := p) (motive := fun i => a S₀ i = _) ?_ ?_ i
    · intro i
      have hi : Fin.castAdd p i ∈ S₀ := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp [a, Finset.piecewise, hi]
    · intro i
      have hi : Fin.natAdd k i ∉ S₀ := by
        intro hm
        obtain ⟨l, _, hl⟩ := Finset.mem_map.mp hm
        have he : l.val = k + i.val := congrArg Fin.val hl
        omega
      simp [a, Finset.piecewise, hi]
  have hSame (S : Finset (Fin (k + p))) (hS : S.card = k) :
      stagedCumulantTestWithCovariance w C U (k+p) (a S) = stagedCumulantTestWithCovariance w C U (k+p) (a S₀) := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S₀ S (h₀.trans hS.symm)
    have hRaw : a S ∘ σ = a S₀ := by
      funext i
      have hm : σ i ∈ S ↔ i ∈ S₀ := by
        rw [← hσ]
        simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
      simp only [Function.comp_apply, a, Finset.piecewise, hm]
    have hT (i : Fin (k + p)) : a S i ∈ PreparedTame w := by
      simp only [a, Finset.piecewise]
      split <;> assumption
    rw [← hRaw]
    exact (stagedCumulantTestWithCovariance_comp_perm_of_tame w C U (a S) hT σ).symm
  have hCard : (Finset.univ.filter (fun S : Finset (Fin (k + p)) => S.card = k)).card =
      (k + p).choose k := by
    rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    simp
  rw [show (∑ S : Finset (Fin (k + p)) with S.card = k, stagedCumulantTestWithCovariance w C U (k+p) (a S)) =
    ∑ S : Finset (Fin (k + p)) with S.card = k, stagedCumulantTestWithCovariance w C U (k+p) (a S₀) from
      Finset.sum_congr rfl fun S hS => hSame S (Finset.mem_filter.mp hS).2]
  rw [Finset.sum_const, hCard, nsmul_eq_mul, hApp, ← mul_assoc]
  have hf : (k + p).choose k * k.factorial * p.factorial = (k + p).factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k p)
  have hf' : ((k + p).choose k : ℂ) * (k.factorial : ℂ) * (p.factorial : ℂ) =
      ((k + p).factorial : ℂ) := by exact_mod_cast hf
  have hne : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  rw [← hf', mul_inv_cancel_right₀ hne, mul_comm (k.factorial : ℂ)]

theorem stagedCumulantTest_comp_perm_of_tame (w : Window) (g : ℝ) (j : ℕ)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) {r : ℕ}
    (a : Fin r → PreparedCoords w) (ha : ∀ i, a i ∈ PreparedTame w)
    (σ : Equiv.Perm (Fin r)) :
    stagedCumulantTest w g j U r (a ∘ σ) = stagedCumulantTest w g j U r a :=
  stagedCumulantTestWithCovariance_comp_perm_of_tame w (stagedStepCov w g j) U a ha σ

/-- Pack the (k) direction slots before the (p) ordinary slots. The
binomial count and the derivative factorial turn the original logarithmic
factor into the ordinary order divisor (p!). -/
theorem stagedCumulantTest_iteratedDeriv_path_pack (w : Window) (g : ℝ) (j : ℕ)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (X Y : PreparedCoords w) (hX : X ∈ PreparedTame w) (hY : Y ∈ PreparedTame w) (k p : ℕ) :
    iteratedDeriv k (fun z : ℂ => stagedCumulantTest w g j U (k + p) (fun _ => X + z • Y)) 0 =
      ((k + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
        stagedCumulantTest w g j U (k + p) (Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X)) :=
  stagedCumulantTestWithCovariance_iteratedDeriv_path_pack w (stagedStepCov w g j) U X Y hX hY k p

/-- After the direction slots are packed, the normal series for the
directional derivative runs over exactly the number of ordinary vertices. -/
theorem stagedUndividedStep_iteratedDeriv_coord_hasSum_ordinaryOrder
    (w : Window) (g : ℝ) (j : ℕ) (X Y : PreparedCoords w)
    (hX : X ∈ PreparedTame w) (hY : Y ∈ PreparedTame w) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
      Summable u ∧ ∀ (r : ℕ) (z : ℂ), ‖z‖ < ρ →
        ‖stagedCumulantTest w g j U r (fun _ => X + z • Y)‖ ≤ u r)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hU : U.Nonempty) (k : ℕ) :
    HasSum (fun p => ((k + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
        stagedCumulantTest w g j U (k + p) (Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X)))
      (iteratedDeriv k (fun z : ℂ => stagedUndividedStep w g j (X + z • Y) U) 0) := by
  classical
  let f (r : ℕ) := iteratedDeriv k
    (fun z : ℂ => stagedCumulantTest w g j U r (fun _ => X + z • Y)) 0
  have hf : HasSum f (iteratedDeriv k (fun z : ℂ => stagedUndividedStep w g j (X + z • Y) U) 0) := by
    simpa only [f, stagedCumulantTest_iteratedDeriv_path] using
      stagedUndividedStep_iteratedDeriv_coord_hasSum w g j X Y
        (hX ∅ (Or.inl rfl)) (hY ∅ (Or.inl rfl)) hρ hb U hU k
  have hZero : (∑ i ∈ Finset.range k, f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    dsimp only [f]
    rw [stagedCumulantTest_iteratedDeriv_path]
    have hEmpty : (Finset.univ.filter (fun S : Finset (Fin i) => S.card = k)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro S _ hS
      have h := Finset.card_le_univ S
      simp only [Fintype.card_fin, hS] at h
      exact (not_le_of_gt (Finset.mem_range.mp hi)) h
    rw [hEmpty, Finset.sum_empty, mul_zero]
  have hTail := (hasSum_nat_add_iff' k).mpr hf
  rw [hZero, sub_zero] at hTail
  convert hTail using 1
  funext p
  rw [Nat.add_comm p k]
  exact (stagedCumulantTest_iteratedDeriv_path_pack w g j U X Y hX hY k p).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

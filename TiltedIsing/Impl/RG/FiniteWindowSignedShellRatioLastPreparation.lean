-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioPreparedBound
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioPreparation
import TiltedIsing.Impl.Reference.C3SeedPreparedKinetic
import TiltedIsing.Impl.RG.SignedReferenceShells
import TiltedIsing.Impl.RG.FiniteWindowStagedMaskWords
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import Mathlib.Tactic

/-! # Varying the preparation ratio with the incoming shell potential fixed -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The incoming signed potential at stage `j` only uses ratios of stages
strictly below `j`. -/
theorem gmt20SignedPotential_congr_ratios_before (P : GMT20Parameters) (c : ℝ) (g : ℂ)
    {m : ℕ} (F : Fourier m) (j : ℕ) (L : ℝ) (a : Fin m → ℂ) {z y : ℕ → ℂ}
    (h : ∀ k < j, z k = y k) :
    gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F j L a =
      gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g y F j L a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [gmt20SignedPotential]
    rw [h j (Nat.lt_succ_self j), ih (fun k hk => h k (hk.trans (Nat.lt_succ_self j)))]

/-- Varying the current ratio of a fixed incoming potential costs one
power of its displacement. This includes all the ratio dependence
of the ordinary prepared input at stage zero. -/
theorem packet9SignedShell_preparation_samePotential_cost_le
    (w : Window) (H κ : ℝ) (j : ℕ) (z y : ℂ) (hz : ‖z‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2)
    (V : Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let X : PreparedCoords w := fun S => (basis _).coord S (gmt20NativeShellInput P c w.L z V)
    let Y : PreparedCoords w := fun S => (basis _).coord S (gmt20NativeShellInput P c w.L y V)
    stagedOrdinaryNuExt w (H / 2) κ j X ≤
      stagedOrdinaryNuExt w H κ j Y +
        (‖z - y‖ₑ * ENNReal.ofReal (4 * H^2) +
          ENNReal.ofReal (2 * ‖z - y‖) * stagedOrdinaryNuExt w H κ j Y) := by
  intro P c X Y
  have hOld : stagedOrdinaryNuExt w (H / 2) κ j Y ≤ stagedOrdinaryNuExt w H κ j Y := by
    have h := stagedOrdinaryNuExt_fieldDivision_le w H κ j 1 (by norm_num) Y
    rw [show stagedFieldDivision w 1 Y = Y by
      funext S
      rw [stagedFieldDivision_apply, one_pow, one_mul]] at h
    exact h
  have hDifference := packet9SignedShell_preparation_difference_cost_le w H κ j z y hz hy V V
  change stagedOrdinaryNuExt w (H / 2) κ j (X - Y) ≤ _ at hDifference
  have hZero : stagedOrdinaryNuExt w H κ j (0 : PreparedCoords w) = 0 := by
    apply le_antisymm _ zero_le
    exact stagedOrdinaryNuExt_le w H κ j [] (by simp [stagedOrdinaryListValue])
  simp only [sub_self, map_zero, show (fun _ => (0 : ℂ)) = (0 : PreparedCoords w) by rfl,
    hZero, zero_add] at hDifference
  calc
    stagedOrdinaryNuExt w (H / 2) κ j X =
        stagedOrdinaryNuExt w (H / 2) κ j (Y + (X - Y)) := congrArg _ (by abel)
    _ ≤ _ := (stagedOrdinaryNuExt_add_le w (H / 2) κ j Y (X - Y)).trans
      (add_le_add hOld hDifference)

/-- At a fixed stage, half the field weight pays for a relative field
division whose multiplier per pair has norm at most four. -/
theorem stagedNuExt_fieldDivision_sameStage_le (w : Window) (H : ℝ) (j : ℕ)
    (r : ℂ) (hr : ‖r‖ ≤ 4) (X : PreparedCoords w) :
    stagedNuExt w (H / 2) j (stagedFieldDivision w r X) ≤ stagedNuExt w H j X := by
  conv_rhs => unfold stagedNuExt
  refine le_iInf fun l => le_iInf fun hl => ?_
  let rescale (t : StagedTerm w) := t.scale (r ^ (t.f / 2))
  refine (stagedNuExt_le (H / 2) j (l.map rescale) ?_).trans ?_
  · rw [stagedFieldDivision_listValue, hl]
  have hterm (t : StagedTerm w) : (rescale t).mass (H / 2) j ≤ t.mass H j := by
    obtain ⟨d, hd⟩ := t.even_f
    have hfd : t.f / 2 = d := by omega
    have hdegree : ((H / 2) * Real.sqrt (stagedScale j)) ^ t.f =
        (1 / 4 : ℝ) ^ d * (H * Real.sqrt (stagedScale j)) ^ t.f := by
      rw [hd, ← two_mul, pow_mul, pow_mul]
      rw [show (H / 2 * Real.sqrt (stagedScale j)) ^ 2 =
        (1 / 4 : ℝ) * (H * Real.sqrt (stagedScale j)) ^ 2 by ring, mul_pow]
    have hFourth : 0 ≤ (1 / 4 : ℝ) ^ d := by positivity
    have hCoeff : ‖r ^ d‖ₑ * ENNReal.ofReal ((1 / 4 : ℝ) ^ d) ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_pow, ← mul_pow]
      refine ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by positivity) ?_)
      linarith
    dsimp only [rescale]
    rw [StagedTerm.mass_scale, hfd]
    simp only [StagedTerm.mass, hdegree, mul_assoc ((1 / 4 : ℝ) ^ d), ENNReal.ofReal_mul hFourth]
    calc
      _ = (‖r ^ d‖ₑ * ENNReal.ofReal ((1 / 4 : ℝ) ^ d)) *
          (‖t.coeff‖ₑ * (ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ t.f *
            (stagedScale j) ^ ordinaryJetOrder t.dirs) * t.kernel.variation Set.univ)) := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul' hCoeff (le_refl _)
  clear hl X
  induction l with
  | nil => simp [stagedListMass]
  | cons t l ih =>
    simp only [stagedListMass, List.map_cons, List.sum_cons] at ih ⊢
    exact add_le_add (hterm t) ih

/-- Relative field division preserves tameness and the localized marked
price with half the original field weight. -/
theorem stagedSeminorm_fieldDivision_sameStage_le (w : Window) (H : ℝ) (j : ℕ)
    (r : ℂ) (hr : ‖r‖ ≤ 4) (X : PreparedCoords w) (hX : X ∈ PreparedTame w) :
    stagedFieldDivision w r X ∈ PreparedTame w ∧
      stagedSeminormOf w (H / 2) j (stagedFieldDivision w r X) ≤ stagedSeminormOf w H j X := by
  refine ⟨fun S hS => by rw [stagedFieldDivision_apply, hX S hS, mul_zero], ?_⟩
  have h := stagedNuExt_fieldDivision_sameStage_le w H j r hr (stagedLowModeProjection w X)
  rw [← stagedLowModeProjection_fieldDivision] at h
  exact ENNReal.toReal_mono (packet9StagedPresentationSpans H w j X) h

/-- Positive source derivatives of a fixed incoming potential change only
by the relative field division when varying the preparation ratio. -/
theorem packet9SignedShell_preparation_samePotential_jet_le
    (w : Window) (H : ℝ) (j : ℕ) (z y : ℂ) (hz : ‖z‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2)
    {m n : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℂ)
    (V : (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let prep (ζ : ℂ) (a : Fin m → ℂ) : PreparedCoords w :=
      fun S => (basis _).coord S (gmt20NativeShellInput P c w.L ζ (V a))
    let Y := iteratedFDeriv ℂ n (prep y) 0 v
    let X := iteratedFDeriv ℂ n (prep z) 0 v
    ContDiffAt ℂ n (prep y) 0 → Y ∈ PreparedTame w →
      X ∈ PreparedTame w ∧ stagedSeminormOf w (H / 2) j X ≤ stagedSeminormOf w H j Y := by
  intro P c prep Y X hDiff hY
  have hyNe : 1 + y ≠ 0 := by
    intro he
    have h := norm_sub_le (1 + y) y
    rw [add_sub_cancel_right, norm_one, he, norm_zero, zero_add] at h
    linarith
  let r := (1 + z)⁻¹ * (1 + y)
  let D := (stagedFieldDivision w r).toContinuousLinearMap
  let K := prep z 0 - D (prep y 0)
  have hAffine (a : Fin m → ℂ) : prep z a - D (prep y a) = K := by
    funext S
    have h (t : Fin m → ℂ) :=
      packet9SignedShell_preparation_coord_sub P c w.L z y (V t) (V t) S hyNe
    have h' := h a
    have h₀ := h 0
    dsimp only at h' h₀
    simp only [map_sub, sub_self, map_zero] at h' h₀
    change prep z a S - (r ^ (S.card / 2) * prep y a S) =
      prep z 0 S - (r ^ (S.card / 2) * prep y 0 S)
    change prep z a S - prep y a S = _ at h'
    change prep z 0 S - prep y 0 S = _ at h₀
    dsimp only [r, prep] at h' h₀ ⊢
    linear_combination h' - h₀
  have hEq : prep z = (D ∘ prep y) + fun _ => K := by
    funext a
    exact sub_eq_iff_eq_add.mp (hAffine a) |>.trans (add_comm _ _)
  have hJet : X = D Y := by
    have hZero : iteratedFDeriv ℂ n (fun _ : Fin m → ℂ => K) 0 = 0 := by
      rw [iteratedFDeriv_const_of_ne hn.ne']
      rfl
    dsimp only [X, Y]
    rw [hEq, iteratedFDeriv_add_apply (D.contDiff.contDiffAt.comp _ hDiff) contDiffAt_const,
      hZero, add_zero, D.iteratedFDeriv_comp_left hDiff le_rfl]
    rfl
  rw [hJet]
  have hr : ‖r‖ ≤ 4 := by
    have hAdd : ‖1 + y‖ ≤ 3 / 2 := by
      have hh := norm_add_le (1 : ℂ) y
      rw [norm_one] at hh
      linarith
    rw [show r = (1 + z)⁻¹ * (1 + y) by rfl, norm_mul]
    exact (mul_le_mul (inverseRatio_norm_le_two hz) hAdd (norm_nonneg _) (by norm_num)).trans (by norm_num)
  exact stagedSeminorm_fieldDivision_sameStage_le w H j r hr Y hY

/-- The kinetic summand in the preparation is constant in the source
amplitude. Each positive derivative therefore equals the undivided
derivative times its exterior coordinate's field factor. -/
theorem packet9SignedShell_prepared_jet_coord (w : Window) (z : ℂ)
    {m n : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℂ)
    (V : (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L))
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let Y (a : Fin m → ℂ) : PreparedCoords w := fun U => (basis _).coord U (V a)
    let X (a : Fin m → ℂ) : PreparedCoords w :=
      fun U => (basis _).coord U (gmt20NativeShellInput P c w.L z (V a))
    ContDiffAt ℂ n Y 0 →
      iteratedFDeriv ℂ n X 0 v S =
        ((1 + z)⁻¹) ^ (S.card / 2) * iteratedFDeriv ℂ n Y 0 v S := by
  classical
  intro P c Y X hY
  let D := (stagedFieldDivision w (1 + z)⁻¹).toContinuousLinearMap
  let K : PreparedCoords w := fun S =>
    ((w.L : ℂ)^2)⁻¹ * ∑ a : IRPair c w.L,
      if {phiIdx (irEquiv c w.L a) false, phiIdx (irEquiv c w.L a) true} = S then
        z * P.dispersion a.2 (P.modeMomentum w.L a.1.val) else 0
  let κ : (Fin m → ℂ) → PreparedCoords w := fun _ => K
  have hEq : X = D ∘ (Y - κ) := by
    funext a S
    exact packet7C3Prepared_coord_eq_sub_kinetic P c w.L z (V a) S
  have h₀ : iteratedFDeriv ℂ n κ 0 = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℂ) (E := Fin m → ℂ) hn.ne' K) 0
  have hDiff : ContDiffAt ℂ n (Y - κ) 0 := hY.sub contDiffAt_const
  rw [hEq, D.iteratedFDeriv_comp_left hDiff le_rfl]
  have hSub : iteratedFDeriv ℂ n (Y - κ) 0 = iteratedFDeriv ℂ n Y 0 := by
    rw [iteratedFDeriv_sub_apply hY contDiffAt_const, h₀, sub_zero]
  rw [hSub]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

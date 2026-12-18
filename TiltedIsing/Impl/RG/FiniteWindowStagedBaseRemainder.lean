-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordMain
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseStructure
public import TiltedIsing.Impl.RG.FiniteWindowTestedJetTame
import Mathlib.Tactic

/-! # The connected remainder at the base point: the target and its consumer chain
( proof reading)

By `packet9StepDeriv_sub_free` the base-vertex part of the unary remainder is the field division
`Div_j` of the connected remainder `R_j(y) = DΨ_j(a₀) y - F_j(P y)`, `Ψ_j` the undivided Gaussian
step, `a₀ = U_j(0)` the base vertex, `F_j` the linearisation at the zero vertex. Since
`ν_{j+1}(Div_j ·) ≤ (201/400) ν_j(·)`, it suffices to bound `ν_j(R_j(y)) ≤ c_R ν_j(y)` at stage `j`
with `c_R ≤ (173/1200)/(201/400) = 173/603`. This file states that bound as the named
proposition `Packet9StagedRemainderBound` (the guards and the ordinary cap of the base vertex are
premises), its constants-order form `Packet9StagedRemainderTarget`, and proves the chain
`Packet9StagedRemainderBound → Packet9StagedBaseContraction → n = 1 clause with c(1) ≤ 2/3`.

The ordinary cap is the presentation infimum `stagedOrdinaryNuExt` of the base vertex: the least
`∑ ‖coeff‖ · stagedOrdinaryMass` over the finite lists of terms whose *ordinary* (Haar-restored,
translation-invariant) value is `a₀` (the anchored variation of the pinned kernel with the extra
`s^{-2}`, `LabelledNorm`). Directions `y` are presented by plain localized
words (`StagedTerm.value`), only the extensive base vertex by restored words
(`StagedTerm.ordinaryValue`). -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The coordinate vector of one *ordinary* term: the Haar-restored transfer word of the
pinned kernel, `coeff • coords (finiteWindowTransferWord …)`, a translation-invariant extensive
vertex. Directions are presented by the plain words `StagedTerm.value`; only the base vertex is
presented by restored words, and it is costed by `stagedOrdinaryMass` of the pinned kernel. -/
def StagedTerm.ordinaryValue {w : Window} (t : StagedTerm w) : PreparedCoords w :=
  fun S => t.coeff * (basis _).coord S
    (TwoRun.finiteWindowTransferWord w t.β t.dirs (fun i : Fin 0 => i.elim0) t.kernel)

/-- The sum of the ordinary values of a list of terms. -/
def stagedOrdinaryListValue {w : Window} (l : List (StagedTerm w)) : PreparedCoords w :=
  (l.map StagedTerm.ordinaryValue).sum

/-- The ordinary-vertex presentation infimum of a coordinate vector (the cap quantity of the base
vertex): the least `∑ ‖coeff‖ · stagedOrdinaryMass` over the lists of terms
whose ordinary (Haar-restored) value is `a`; `⊤` if there is none. -/
def stagedOrdinaryNuExt (w : Window) (H κ : ℝ) (j : ℕ) (a : PreparedCoords w) : ℝ≥0∞ :=
  ⨅ (l : List (StagedTerm w)) (_ : stagedOrdinaryListValue l = a),
    (l.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum

theorem stagedOrdinaryNuExt_le (w : Window) (H κ : ℝ) (j : ℕ) {a : PreparedCoords w}
    (l : List (StagedTerm w)) (hl : stagedOrdinaryListValue l = a) :
    stagedOrdinaryNuExt w H κ j a ≤
      (l.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum :=
  iInf₂_le l hl

/-- The covariance of the Gaussian step `j`: the shell covariance of the scalar ratio `z_j`
(`stagedShellCov`). -/
abbrev stagedStepCov (w : Window) (g : ℝ) (j : ℕ) : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ :=
  (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j (zAt w g j)

/-- **The connected remainder at the base point** (the target; HEURISTIC, NOT proved).
Fix the window `w`, the coupling `g`, the profile `F`, the field unit `H`, the Steiner constant
`κ`, the ordinary cap `t`, the stage `j` and the constant `c_R`. Under the guards
`‖z_j‖ ≤ 1/2`, `‖z_{j+1}‖ ≤ 1/201` (the field division of the step), the side condition
`1 ≤ 2^{-j} L`, the nonvanishing vacuum of the base vertex, and the ordinary cap
`stagedOrdinaryNuExt (U_j 0) ≤ t`, every even scalar-free `y` satisfies
`ν_j(DΨ_j(U_j 0) y - F_j(P y)) ≤ c_R ν_j(y)`, where `ν_j = stagedSeminormOf w H j`. -/
def Packet9StagedRemainderBound (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H κ t : ℝ) (j : ℕ)
    (cR : ℝ) : Prop :=
  ‖zAt w g j‖ ≤ 1 / 2 → ‖stagedStepZ w g j‖ ≤ 1 / 201 → 1 ≤ ((2 : ℝ) ^ j)⁻¹ * w.L →
  scalarPart (integrate (stagedStepCov w g j)
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0 →
  stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤ ENNReal.ofReal t →
  ∀ y ∈ PreparedTame w,
    stagedSeminormOf w H j
        (fderiv ℂ (stagedUndividedStep w g j) (packet9PreparedShellCoordinates w g F j 0) y -
          stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w y)) ≤
      cR * stagedSeminormOf w H j y

/-- **The constants-order form of the target** (HEURISTIC, NOT proved).  Quantifier order: the
chart `D`; a Steiner constant `κ₀ > 0` (depending on `D` only); every field unit
`H ≥ H₀ = 20 √A_word`; a cap `t₀ > 0` (depending on `D, H`); then every torus size `L`, cutoff `N`,
coupling `g`, profile `F`, stage `j < jointStop`, `0 ≤ κ ≤ κ₀`, `0 ≤ t ≤ t₀`: the pointwise bound
with `c_R = 173/603`. -/
def Packet9StagedRemainderTarget : Prop :=
  ∀ D : AdaptedInfraredCutoffData, ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ H : ℝ, 20 * Real.sqrt stagedWordConst ≤ H → ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
        (κ t : ℝ), j < jointStop ⟨D, L, hL, N⟩ → 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ t₀ →
        Packet9StagedRemainderBound ⟨D, L, hL, N⟩ g F H κ t j (173 / 603)

/-- **The base-vertex part from the connected remainder** (PROVEN): the guards and the cap are
the premises of `Packet9StagedRemainderBound`, which gives
`Packet9StagedBaseContraction` with `c₁ = (201/400) c_R`. -/
theorem packet9StagedBaseContraction_of_remainder (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    {H : ℝ} (hH0 : 0 ≤ H) (j : ℕ) {κ t cR : ℝ}
    (hrem : Packet9StagedRemainderBound w g F H κ t j cR)
    (hz0 : ‖zAt w g j‖ ≤ 1 / 2)
    (hz : j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201)
    (hside : 1 ≤ ((2 : ℝ) ^ j)⁻¹ * w.L)
    (hvac : scalarPart (integrate (stagedStepCov w g j)
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0)
    (hcap : stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
      ENNReal.ofReal t)
    (T : Set (PreparedCoords w)) (hT : T ⊆ PreparedTame w) :
    Packet9StagedBaseContraction w g F H j (packet9StagedHfin H w) T (201 / 400 * cR) := by
  intro y hy
  have hΨ : DifferentiableAt ℂ (stagedUndividedStep w g j)
      (packet9PreparedShellCoordinates w g F j 0) :=
    (stagedUndividedStep_analyticAt w g j _ hvac).differentiableAt
  have hz1 := stagedStepZ_norm_le w g j hz
  rw [packet9StepDeriv_sub_free w g F j hΨ y]
  have hcarry := stagedSeminorm_fieldDivision_le w H hH0 j (stagedStepZ w g j) hz1
    (packet9StagedHfin H w j) (packet9StagedHfin H w (j + 1))
    (fderiv ℂ (stagedUndividedStep w g j) (packet9PreparedShellCoordinates w g F j 0) y -
      stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w y))
  have hR := hrem hz0 hz1 hside hvac hcap y (hT hy)
  change stagedSeminormOf w H (j + 1) (stagedFieldDivision w (1 + stagedStepZ w g j)⁻¹ _) ≤
    201 / 400 * cR * stagedSeminormOf w H j y
  calc _ ≤ 201 / 400 * stagedSeminormOf w H j _ := hcarry
    _ ≤ 201 / 400 * (cR * stagedSeminormOf w H j y) := by gcongr
    _ = _ := by ring

/-- **The `n = 1` clause from the connected remainder** (PROVEN UNDER FURTHER ASSUMPTIONS:
`Packet9StagedRemainderBound` with `c_R ≤ 173/603`, the guards, the vacuum and the ordinary cap are
hypotheses): `ν_{j+1}(D¹Φ_j y) ≤ (2/3) ν_j(y)` for every `H ≥ 20 √A_word`. -/
theorem packet9PreparedStepBounds_one_of_remainder (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    {H : ℝ} (j : ℕ) (hH : 20 * Real.sqrt stagedWordConst ≤ H) {κ t cR : ℝ} (hcR : cR ≤ 173 / 603)
    (hrem : Packet9StagedRemainderBound w g F H κ t j cR)
    (hz0 : ‖zAt w g j‖ ≤ 1 / 2)
    (hz : j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201)
    (hside : 1 ≤ ((2 : ℝ) ^ j)⁻¹ * w.L)
    (hvac : scalarPart (integrate (stagedStepCov w g j)
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0)
    (hcap : stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
      ENNReal.ofReal t)
    (T : Set (PreparedCoords w)) (hT : T ⊆ PreparedTame w) :
    ∀ y : Fin 1 → PreparedCoords w, (∀ i, y i ∈ T) →
      stagedSeminormOf w H (j + 1)
        (iteratedFDeriv ℂ 1 (packet9PreparedStep w g j)
          (packet9PreparedShellCoordinates w g F j 0) y) ≤
      2 / 3 * ∏ i, stagedSeminormOf w H j (y i) := by
  intro y hy
  have hH0 : 0 ≤ H := le_trans
    (by have := Real.sqrt_nonneg stagedWordConst; positivity) hH
  have hbase := packet9StagedBaseContraction_of_remainder w g F hH0 j hrem hz0 hz hside hvac hcap
    T hT
  have h := packet9PreparedStepBounds_one_of_base w g F j hH hz0 hz T _ hbase y hy
  have hbud := (stagedUnary_budget stagedWordConst_pos
    (stagedUnary_H0 stagedWordConst_pos hH) (le_refl (8 * (stagedWordConst / H ^ 2)))
    (c₁ := 201 / 400 * cR) (by linarith)).2
  exact h.trans (mul_le_mul_of_nonneg_right hbud
    (Finset.prod_nonneg fun i _ => apply_nonneg _ _))

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

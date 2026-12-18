-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm
import Mathlib.Tactic

/-! # The order-one step bound of the staged seminorms: carry proved, unary remainder stated


The linearised prepared step `D¹Φ_j(U_j 0) y` of a tame direction `y` is the field division
`R_j = rescaleEven (1 + z_{j+1})⁻¹` (the identity at the terminal step) of the Gaussian
linearisation `D¹Λ_j(U_j 0) y`, and `D¹Λ_j(U_j 0) y = P y + (contractions)`: the carry `P y` is the
part of `y` with no Wick contraction (substitution kills `ξ`), and the contractions are with the
other legs of `y` or with the base vertex.

* `stagedSeminorm_stepOne_le` (PROVEN UNDER FURTHER ASSUMPTIONS: the unary remainder bound
 `Packet9StagedUnaryBound` is the hypothesis, NOT proved): the order-one step bound
 `ν_{j+1}(D¹Φ_j y) ≤ (201/400 + c_u) ν_j(y)`, the carry contributing `201/400` by scale halving
 and field division (proved in `FiniteWindowStagedSeminorm`);
* `packet9PreparedStepBounds_one_of_unary`: the `n = 1` clause of `Packet9PreparedStepBounds`
 with `c 1 = 2/3` when `c_u ≤ 197/1200`. -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The field-division parameter of the prepared step `j`: `z_{j+1}` below the joint stop and
`0` at the terminal step (where the shell input is the identity). -/
def stagedStepZ (w : Window) (g : ℝ) (j : ℕ) : ℂ :=
  if j + 1 < jointStop w then zAt w g (j + 1) else 0

/-- The field division of the prepared step `j`. -/
def stagedStepDivision (w : Window) (g : ℝ) (j : ℕ) : PreparedCoords w →ₗ[ℂ] PreparedCoords w :=
  stagedFieldDivision w (1 + stagedStepZ w g j)⁻¹

/-- The order-one derivative of the prepared step `j` at the base point `U_j(0)`. -/
def packet9StepDeriv (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (y : PreparedCoords w) : PreparedCoords w :=
  iteratedFDeriv ℂ 1 (packet9PreparedStep w g j) (packet9PreparedShellCoordinates w g F j 0)
    (fun _ => y)

/-- The proper unary remainder bound, at constant `cu` (HEURISTIC input, NOT proved:
`O(Γ/H²)` for `H` large): the order-one step minus its carry is `ν_{j+1}`-bounded by `cu ν_j`
on the tame set `T`. -/
def Packet9StagedUnaryBound (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℝ) (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (T : Set (PreparedCoords w)) (cu : ℝ) : Prop :=
  ∀ y ∈ T, stagedSeminorm w H (j + 1) (hfin (j + 1))
      (packet9StepDeriv w g F j y - stagedStepDivision w g j (stagedLowModeProjection w y)) ≤
    cu * stagedSeminorm w H j (hfin j) y

theorem stagedSeminorm_proj (w : Window) (H : ℝ) (j : ℕ)
    (hfin : ∀ y : PreparedCoords w, stagedNuExt w H j (stagedLowModeProjection w y) ≠ ⊤)
    (y : PreparedCoords w) :
    stagedSeminorm w H j hfin (stagedLowModeProjection w y) = stagedSeminorm w H j hfin y := by
  rw [stagedSeminorm_apply, stagedSeminorm_apply, stagedLowModeProjection_idem]

/-- **The order-one step bound** (PROVEN UNDER FURTHER ASSUMPTIONS: `hunary`, the proper unary
remainder bound, and the guard `‖z_{j+1}‖ ≤ 1/201` are hypotheses): the carry costs `201/400`,
the remainder `cu`. -/
theorem stagedSeminorm_stepOne_le (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℝ)
    (hH : 0 ≤ H) (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (hz : j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201)
    (T : Set (PreparedCoords w)) (cu : ℝ)
    (hunary : Packet9StagedUnaryBound w g F H j hfin T cu) {y : PreparedCoords w} (hy : y ∈ T) :
    stagedSeminorm w H (j + 1) (hfin (j + 1)) (packet9StepDeriv w g F j y) ≤
      (201 / 400 + cu) * stagedSeminorm w H j (hfin j) y := by
  have hz' : ‖stagedStepZ w g j‖ ≤ 1 / 201 := by
    unfold stagedStepZ
    split_ifs with h
    · exact hz h
    · simp
  have hcarry := stagedSeminorm_fieldDivision_le w H hH j (stagedStepZ w g j) hz' (hfin j)
    (hfin (j + 1)) (stagedLowModeProjection w y)
  rw [stagedSeminorm_proj] at hcarry
  have hsub := hunary y hy
  calc stagedSeminorm w H (j + 1) (hfin (j + 1)) (packet9StepDeriv w g F j y)
      = stagedSeminorm w H (j + 1) (hfin (j + 1))
          ((packet9StepDeriv w g F j y -
              stagedStepDivision w g j (stagedLowModeProjection w y)) +
            stagedStepDivision w g j (stagedLowModeProjection w y)) := by
        rw [sub_add_cancel]
    _ ≤ stagedSeminorm w H (j + 1) (hfin (j + 1))
          (packet9StepDeriv w g F j y -
            stagedStepDivision w g j (stagedLowModeProjection w y)) +
        stagedSeminorm w H (j + 1) (hfin (j + 1))
          (stagedStepDivision w g j (stagedLowModeProjection w y)) := map_add_le_add _ _ _
    _ ≤ cu * stagedSeminorm w H j (hfin j) y + 201 / 400 * stagedSeminorm w H j (hfin j) y :=
        add_le_add hsub hcarry
    _ = (201 / 400 + cu) * stagedSeminorm w H j (hfin j) y := by ring

/-- The `n = 1` clause of `Packet9PreparedStepBounds` for the staged seminorms, with
`c 1 = 201/400 + cu` (PROVEN UNDER FURTHER ASSUMPTIONS: the unary remainder bound). -/
theorem packet9PreparedStepBounds_one_of_unary (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H : ℝ) (hH : 0 ≤ H) (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (hz : j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201)
    (T : Set (PreparedCoords w)) (cu : ℝ)
    (hunary : Packet9StagedUnaryBound w g F H j hfin T cu) :
    ∀ y : Fin 1 → PreparedCoords w, (∀ i, y i ∈ T) →
      stagedSeminorm w H (j + 1) (hfin (j + 1))
        (iteratedFDeriv ℂ 1 (packet9PreparedStep w g j)
          (packet9PreparedShellCoordinates w g F j 0) y) ≤
      (201 / 400 + cu) * ∏ i, stagedSeminorm w H j (hfin j) (y i) := by
  intro y hy
  have hyy : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hyy, Fin.prod_univ_one]
  exact stagedSeminorm_stepOne_le w g F H hH j hfin hz T cu hunary (hy 0)

/-- The budget: `201/400 + cu ≤ 2/3` as soon as `cu ≤ 197/1200`. -/
theorem stagedStepOne_budget {cu : ℝ} (h : cu ≤ 197 / 1200) : 201 / 400 + cu ≤ 2 / 3 := by
  linarith

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

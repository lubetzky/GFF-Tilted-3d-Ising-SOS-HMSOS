-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyNamedInputs
import Mathlib.Tactic

/-! # A common S-8 rate fixed before temperature -/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The common rate for the six S-8 components, chosen from constants fixed before β. -/
def uvSectionS8CommonRate (short line plane principal exceptional omission : ℝ) : ℝ :=
  min short (min line (min plane (min principal (min exceptional omission))) )

/-- A finite minimum of the component rates remains positive and is bounded by the short rate. -/
theorem uvSectionS8CommonRate_pos_le_short
    {short line plane principal exceptional omission : ℝ}
    (hshort : 0 < short) (hline : 0 < line) (hplane : 0 < plane)
    (hprincipal : 0 < principal) (hexceptional : 0 < exceptional)
    (homission : 0 < omission) :
    0 < uvSectionS8CommonRate short line plane principal exceptional omission ∧
      uvSectionS8CommonRate short line plane principal exceptional omission ≤ short := by
  unfold uvSectionS8CommonRate
  constructor
  · positivity
  · exact min_le_left _ _

/-- The short chart mass bound at its independently derived rate also holds at the common rate.
The rate is a parameter outside the temperature filter, so choosing the minimum in
`uvSectionS8CommonRate` happens before β. -/
theorem uvSectionS8ShortInput_of_commonRate
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (κ ρ Cd cd budget short line plane principal exceptional omission : ℝ)
    (hshortRate : 0 < short) (hCd : 0 ≤ Cd) (hBudget : 0 ≤ budget)
    (hshort : ShortInput P T rows κ ρ Cd cd short budget)
    (hline : 0 < line) (hplane : 0 < plane) (hprincipal : 0 < principal)
    (hexceptional : 0 < exceptional) (homission : 0 < omission) :
    ShortInput P T rows κ ρ Cd cd
      (uvSectionS8CommonRate short line plane principal exceptional omission) budget := by
  have ⟨hrate, hle⟩ := uvSectionS8CommonRate_pos_le_short
    hshortRate hline hplane hprincipal hexceptional homission
  have _hrate : 0 < uvSectionS8CommonRate short line plane principal exceptional omission := hrate
  unfold ShortInput Input uvSectionS8MassAt at hshort ⊢
  filter_upwards [hshort] with β hβ
  intro d I
  filter_upwards [hβ d I] with t ht
  have hroot : 0 ≤ Real.sqrt ((T β d).scale * (s.val / 2)) := Real.sqrt_nonneg _
  have hdecay : Real.exp (-short * Real.sqrt ((T β d).scale * (s.val / 2))) ≤
      Real.exp (-(uvSectionS8CommonRate short line plane principal exceptional omission) *
        Real.sqrt ((T β d).scale * (s.val / 2))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hroot]
  apply ht.trans
  have hfactor : 0 ≤ budget * coefficientRgMovingScale Cd cd β := by
    unfold coefficientRgMovingScale
    exact mul_nonneg hBudget (mul_nonneg hCd (le_of_lt (Real.exp_pos _)))
  exact mul_le_mul_of_nonneg_left hdecay hfactor

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartPairing
import Mathlib.Tactic

/-! # Native sine localization after folding to checkerboard cells

The two field positions in a charged kinetic pair have different
representatives. The white neighbors of the black site at the cell
origin occur at the cell displacements `0, (-1,-1), (0,-1), (-1,0)`.
The resulting local symbol has an even part on conserving momenta.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG

/-- The first and second coordinate slopes of (6.21) in native momentum. -/
def chartNativeUnit (ω a : Fin 2) : ℂ :=
  if a = 0 then Complex.I else if ω = 0 then -1 else 1

/-- The native kinetic stencil evaluated between the black origin and
the white site at displacement `r` in the cell lattice. -/
noncomputable def chartCellKineticRow (ω : Fin 2) (z : ℂ) (r : Position) : ℂ :=
  (Complex.I / 2) *
    (chartNativeUnit ω 0 * z * planeDifferenceWeight e₁ (chartCellSite 1 r) +
     chartNativeUnit ω 1 * z * planeDifferenceWeight e₂ (chartCellSite 1 r))

/-- On a kernel of the scalar kinetic form (6.21), the restored diagonal
native coefficient at the two sites is the folded stencil. -/
theorem chartCellKineticRow_eq_of_kineticForm {K : PlaneKernel} (h : PlaneKineticForm K)
    (ω : Fin 2) (r : Position) :
    let γ := chartFirstMajorana ω
    let x := chartCellSite 1 r
    planeKineticKernel K ![(0, γ), (x, γ)] * (fermiPhase γ 0 * fermiPhase γ x) =
      chartCellKineticRow ω (planeRatio K) r := by
  let γ := chartFirstMajorana ω
  let x := chartCellSite 1 r
  have hC : fermiPhase γ 0 * fermiPhase γ x ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hw : (if plusChirality γ then (-1 : ℂ) else 1) = chartNativeUnit ω 1 := by
    fin_cases ω <;> rfl
  change planeKineticKernel K ![(0, γ), (x, γ)] * (fermiPhase γ 0 * fermiPhase γ x) =
    chartCellKineticRow ω (planeRatio K) r
  rw [chartCellKineticRow]
  simp only [planeKineticKernel, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, sub_zero]
  change _ / (fermiPhase γ 0 * fermiPhase γ x) * (fermiPhase γ 0 * fermiPhase γ x) = _
  rw [div_mul_cancel₀ _ hC, (h.2 γ).1, (h.2 γ).2, hw]
  rfl

private theorem chartWhiteSite_eq (r : Position) {p : Position} (hp : chartSiteParity p = 1) :
    chartCellSite 1 r = p ↔ r = chartSiteCell p :=
  ⟨fun h => (chartSiteCell_cellSite 1 r).symm.trans (congrArg chartSiteCell h),
    fun h => h ▸ (chartCellSite_siteCell (γ := 1) (by simpa using hp))⟩

theorem chartCellKineticRow_four (ω : Fin 2) (z : ℂ) (r : Position) :
    chartCellKineticRow ω z r =
      (Complex.I / 2) *
        (chartNativeUnit ω 0 * z *
          ((if r = 0 then 1 else 0) - (if r = (-1, -1) then 1 else 0)) +
         chartNativeUnit ω 1 * z *
          ((if r = (0, -1) then 1 else 0) - (if r = (-1, 0) then 1 else 0))) := by
  simp only [chartCellKineticRow, planeDifferenceWeight,
    chartWhiteSite_eq r (p := e₁) (by decide),
    chartWhiteSite_eq r (p := -e₁) (by decide),
    chartWhiteSite_eq r (p := e₂) (by decide),
    chartWhiteSite_eq r (p := -e₂) (by decide)]
  rfl

/-- The anchored Fourier symbol on the conserving pair of slow momenta,
in common black–white labels. -/
noncomputable def chartCellKineticSymbol (ω : Fin 2) (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  ∑' r : Position, chartCellKineticRow ω z r * positionCharacter (-q) r

private theorem chartCellKineticSymbol_eq (ω : Fin 2) (z : ℂ) (q : ℝ × ℝ) :
    chartCellKineticSymbol ω z q =
      (Complex.I / 2) * (chartNativeUnit ω 0 * z *
        (positionCharacter (-q) 0 - positionCharacter (-q) (-1, -1)) +
        chartNativeUnit ω 1 * z *
        (positionCharacter (-q) (0, -1) - positionCharacter (-q) (-1, 0))) := by
  let f (r : Position) := positionCharacter (-q) r
  let P (r d : Position) := if r = d then f d else 0
  have h (r d : Position) : (if r = d then (1 : ℂ) else 0) * f r = P r d := by
    by_cases h : r = d <;> simp [P, h]
  have hs (d : Position) : HasSum (fun r => P r d) (f d) := hasSum_ite_eq d (f d)
  have H := ((((hs 0).sub (hs (-1, -1))).mul_left (chartNativeUnit ω 0 * z)).add
    (((hs (0, -1)).sub (hs (-1, 0))).mul_left (chartNativeUnit ω 1 * z))).mul_left (Complex.I / 2)
  refine (H.congr_fun ?_).tsum_eq
  intro r
  rw [chartCellKineticRow_four]
  symm
  change (Complex.I / 2) *
      (chartNativeUnit ω 0 * z * (P r 0 - P r (-1, -1)) +
      chartNativeUnit ω 1 * z * (P r (0, -1) - P r (-1, 0))) = _
  simp only [← h]
  change _ = _ * f r
  ring

/-- Along the diagonal in cell momentum, the transverse contributions
cancel. The remaining native sine is multiplied by the sublattice
phase. -/
theorem chartCellKineticSymbol_diagonal (ω : Fin 2) (z : ℂ) (t : ℝ) :
    chartCellKineticSymbol ω z (t, t) =
      -(z / 2) * (1 - Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) := by
  rw [chartCellKineticSymbol_eq]
  have h₀ : positionCharacter (-(t, t)) 0 = 1 := by simp [positionCharacter]
  have h₁ : positionCharacter (-(t, t)) (-1, -1) =
      Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) := by
    unfold positionCharacter
    congr 1
    norm_num
    ring
  have h₂ : positionCharacter (-(t, t)) (0, -1) =
      positionCharacter (-(t, t)) (-1, 0) := by simp [positionCharacter]
  rw [h₀, h₁, h₂, sub_self, mul_zero, add_zero]
  simp only [chartNativeUnit, ite_true]
  rw [show Complex.I / 2 * (Complex.I * z *
      (1 - Complex.exp (↑(2 * t) * Complex.I))) =
      (Complex.I * Complex.I) * (z / 2) * (1 - Complex.exp (↑(2 * t) * Complex.I)) by ring,
    Complex.I_mul_I, neg_one_mul]

/-- The even part is nonzero on any open slow interval for a nonzero
kinetic coefficient. -/
theorem chartCellKineticSymbol_even_part (ω : Fin 2) (z : ℂ) (t : ℝ) :
    chartCellKineticSymbol ω z (t, t) + chartCellKineticSymbol ω z (-t, -t) =
      -2 * z * (Real.sin t : ℂ) ^ 2 := by
  rw [chartCellKineticSymbol_diagonal, chartCellKineticSymbol_diagonal]
  have h : (2 : ℝ) * -t = -(2 * t) := by ring
  have hc : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  rw [h, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.sin_neg, Real.cos_neg,
    Real.cos_two_mul, hc]
  push_cast
  ring

/-- No odd sine stencil can reproduce this native cell symbol on any
open neighborhood of the conserving pair at zero momentum. -/
theorem chartCellKineticSymbol_ne_odd_germ (ω : Fin 2) {z : ℂ} (hz : z ≠ 0)
    (f : ℝ → ℂ) (hf : ∀ t, f (-t) = -f t) {d : ℝ} (hd : 0 < d) :
    ¬ ∀ t : ℝ, |t| < d → chartCellKineticSymbol ω z (t, t) = f t := by
  intro h
  let t := min (d / 2) (Real.pi / 2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htd : |t| < d := by
    rw [abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hsin : (Real.sin t : ℂ) ≠ 0 := by
    have htπ : t < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi ht htπ).ne'
  have he := chartCellKineticSymbol_even_part ω z t
  rw [h t htd, h (-t) (by simpa only [abs_neg] using htd), hf, add_neg_cancel] at he
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hz) (pow_ne_zero 2 hsin)) he.symm

end TiltedIsing.Impl.Reference.GMT17Native

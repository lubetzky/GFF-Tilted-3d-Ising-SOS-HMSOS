-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartEndpoint
public import TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import Mathlib.Tactic

/-! # Charged and folded native covariance

The two Majorana lines of each chirality coincide in (6.43)–(6.45).
The doubled charge basis therefore has zero equal-charge covariance
and twice the native line on an opposite-charge pair. The cell
multiplier includes the relative offset of the two sublattices.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG GMT17NativeShell
open scoped BigOperators

/-- Native Majorana label for the first copy of the chirality. -/
def chartFirstMajorana (ω : Fin 2) : Fin 4 := ω.castLE (by decide)

/-- The unprojected covariance of two doubled charge fields. -/
noncomputable def chartChargeCovariance (j : ℕ) (z : ℂ) (α β : Fin 4)
    (x y : Position) : ℂ :=
  ∑ γ : Fin 4, ∑ δ : Fin 4,
    chartMajoranaEntry α γ * chartMajoranaEntry β δ * planeCovariance j z (x, γ) (y, δ)

private noncomputable def chartNativeDiagonal (j : ℕ) (z : ℂ) (ω : Fin 2)
    (d : Position) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
    ∫ p : ℝ × ℝ, positionCharacter (-p) d * covarianceLift j z (chartFirstMajorana ω) p

private theorem chartPlaneCovariance_eq (j : ℕ) (z : ℂ) (x y : Position) (γ δ : Fin 4) :
    planeCovariance j z (x, γ) (y, δ) = if γ = δ then
      chartNativeDiagonal j z ⟨γ.val % 2, by omega⟩ (x - y) else 0 := by
  by_cases h : γ = δ
  · subst δ
    simp only [ite_true, planeCovariance, chartNativeDiagonal, covarianceLift, plusChirality,
      chartFirstMajorana, Fin.val_castLE, Nat.mod_mod]
  · simp [h, planeCovariance]

/-- The change of field units is exact before any Wick expansion.
In the alternating pairing, reversing the oriented black–white entry
uses the native skewness. -/
theorem chartChargeCovariance_eq (j : ℕ) (z : ℂ) (α β : Fin 4)
    (x y : Position) :
    chartChargeCovariance j z α β x y =
      if infraredLabelFlavor α = infraredLabelFlavor β ∧ α.val % 2 ≠ β.val % 2 then
        2 * planeCovariance j z (x, chartFirstMajorana (infraredLabelFlavor α))
          (y, chartFirstMajorana (infraredLabelFlavor α))
      else 0 := by
  unfold chartChargeCovariance
  simp_rw [chartPlaneCovariance_eq j z x y]
  fin_cases α <;> fin_cases β <;>
    norm_num [Fin.sum_univ_four, chartMajoranaEntry, infraredLabelFlavor,
      chartFirstMajorana, Fin.castLE, Complex.I_mul_I, Complex.I_sq] <;> ring

/-- Physical quasi-momentum for the dual of the cell basis
`(1,1), (1,-1)`. -/
noncomputable def chartCellMomentum (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 + q.2) / 2, (q.1 - q.2) / 2)

/-- Dressed GMT17 (C.2)–(C.3) multiplier in the cell's positive black
Fourier convention. The factor two from the charged covariance cancels
the inverse Jacobian of the cell momentum change. -/
noncomputable def chartCellMultiplier (j : ℕ) (z : ℂ) (ω : Fin 2) (q : ℝ × ℝ) : ℂ :=
  let p := -chartCellMomentum q
  Complex.exp (((p.1 : ℝ) : ℂ) * Complex.I) * covarianceLift j z (chartFirstMajorana ω) p

theorem chartCellMultiplier_eq (j : ℕ) (z : ℂ) (ω : Fin 2) (q : ℝ × ℝ) :
    chartCellMultiplier j z ω q =
      let p := -chartCellMomentum q
      Complex.exp (((p.1 : ℝ) : ℂ) * Complex.I) *
        (((shellLift j p : ℂ) * (1 + z) / (1 + z * (cutoffLift j p : ℂ))) /
         (2 * dirac (plusChirality (chartFirstMajorana ω)) (sineMomentum p))) := rfl

private theorem chartCellFourierPhase (p : ℝ × ℝ) (x y : Position) :
    positionCharacter (-p) (chartCellSite 0 x - chartCellSite 1 y) =
      positionCharacter (-(p.1 + p.2, p.1 - p.2)) (x - y) *
        Complex.exp ((p.1 : ℂ) * Complex.I) := by
  rcases p with ⟨p₁, p₂⟩
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  unfold chartCellSite chartCellDisplacement positionCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, Prod.fst_neg, Prod.snd_neg, Fin.val_zero,
    Fin.val_one, Nat.zero_mod, Nat.one_mod, Nat.cast_zero, Nat.cast_one]
  push_cast
  ring

/-- The Fourier phase of a black–white contraction written on the
common cell lattice. The identity retains the sublattice phase. -/
theorem chartCellCovariance_phase (j : ℕ) (z : ℂ) (ω : Fin 2) (x y : Position) :
    chartChargeCovariance j z (jetBlackLabel ω) (jetWhiteLabel ω)
        (chartCellSite 0 x) (chartCellSite 1 y) =
      2 * (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ,
          positionCharacter (-(p.1 + p.2, p.1 - p.2)) (x - y) *
          chartCellMultiplier j z ω (-(p.1 + p.2, p.1 - p.2))) := by
  have hc : infraredLabelFlavor (jetBlackLabel ω) = ω ∧
      infraredLabelFlavor (jetWhiteLabel ω) = ω ∧
      (jetBlackLabel ω).val % 2 ≠ (jetWhiteLabel ω).val % 2 := by
    fin_cases ω <;> decide
  rw [chartChargeCovariance_eq, if_pos ⟨hc.1.trans hc.2.1.symm, hc.2.2⟩, hc.1]
  unfold planeCovariance
  simp only [ite_true]
  congr 2
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  rw [chartCellFourierPhase]
  have hp : -chartCellMomentum (-(p.1 + p.2, p.1 - p.2)) = p := by
    apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
  simp only [chartCellMultiplier, hp, mul_assoc]

end TiltedIsing.Impl.Reference.GMT17Native

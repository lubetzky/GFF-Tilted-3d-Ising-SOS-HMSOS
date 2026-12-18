-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedJets
public import TiltedIsing.Impl.Reference.GMT17PrintedMomentum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpoint
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointDegree
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointSites
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointActivity
public import TiltedIsing.External.Defs.GMT17PrintedContourSymbol
public import TiltedIsing.External.Defs.GMT17PrintedBareSymbol
public import TiltedIsing.External.Defs.GMT17PrintedBare
import Mathlib.Tactic

/-! # The printed phased bare action on slow tests -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

theorem continuous_contourSymbol {n : ℕ} (sites : Fin n → Position) (color : Fin n → Fin 4) :
    Continuous (contourSymbol sites color) := by
  classical
  unfold contourSymbol
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => continuous_const.mul
      ((continuous_inverseCharacter _).comp (continuous_apply i)))

private theorem bare_quartic_value (a : ℝ) :
    bareSymbol a 1 id 0 = (bareCoordinate a : ℂ) := by
  have he : contourSymbol plaquetteOffset id 0 = -16 := by
    have h : (Matrix.of fun i t : Fin 4 =>
        fermiPrefactor (id t) * fermiPhase (id t) (plaquetteOffset i) *
          positionCharacter (-(0 : Fin 4 → Momentum) t) (plaquetteOffset i)) =
        !![1, -Complex.I, Complex.I, 1;
           1, Complex.I, -Complex.I, 1;
           1, -Complex.I, -Complex.I, -1;
           1, Complex.I, Complex.I, -1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [plaquetteOffset, e₁, e₂, fermiPrefactor,
          fermiPhase, fermiPoint, positionCharacter, ← Complex.exp_add,
          Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]
      rw [show ((Real.pi : ℂ) + Real.pi) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_two_pi_mul_I]
    rw [contourSymbol, h, Matrix.det_succ_row_zero]
    norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Fin.predAbove]
    all_goals ring_nf
    all_goals rw [Complex.I_sq]; norm_num
  change (2 : ℂ) * ((Real.exp a - 1 : ℝ) : ℂ) * contourSymbol plaquetteOffset id 0 = _
  rw [he]
  simp only [bareCoordinate, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-- The zero-source bare action has no quadratic term and has the signed
initial quartic of (6.50), p. 54. -/
theorem bare_jets (a : ℝ) : Jets 0 (bare a) (bareCoordinate a) 0 := by
  let F := bareSymbol a 1 id
  have hF : Continuous F := continuous_const.mul (continuous_contourSymbol _ _)
  have hq : HasConservingGerm (bare a 1) id (F ∘ conservingMomenta) :=
    hasConservingGerm_torusPairing_of_color (m := (1, 1)) sum_fermiPoint_quartic hF
      (fun q hc => by unfold bare F; rw [hc]; rfl)
  have h0 : HasConservingGerm (bare a 0) (fun _ => 0) (fun _ => 0) := by
    refine ⟨1, one_pos, continuousOn_const, fun q _ _ => ?_⟩
    simp [bare, bareSymbol, torusPairing, conservingPairing]
  refine ⟨F ∘ conservingMomenta, fun _ => 0, hq, h0, ?_, ?_⟩
  · simpa only [Function.comp_apply, conservingMomenta_zero] using bare_quartic_value a
  · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ))

/-- At zero coupling every proper contour activity vanishes. -/
theorem bare_zero : bare 0 = fun _ _ => 0 := by
  funext d q
  have hs : bareSymbol 0 d q.color = fun _ => 0 := by
    funext k
    match d with
    | 0 => rfl
    | 1 => simp [bareSymbol, BareEndpoint.activity]
    | d + 2 => simp [bareSymbol, BareEndpoint.activity, pow_succ]
  simp [bare, hs, torusPairing]

end TiltedIsing.Impl.Reference.GMT17Printed

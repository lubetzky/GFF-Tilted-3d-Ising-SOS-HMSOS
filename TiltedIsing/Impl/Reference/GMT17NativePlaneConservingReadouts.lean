-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLocalization
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Scalar readouts on the conserving germs of (6.17) and (6.33)

For the diagonal quadratic symbol the color is fixed, and the two
slow momenta are opposite. For the ordered quartic readout the three
momenta at the relative sites are free and the fourth compensates
their sum. Each color occurs once, so their Fermi momentum sum is a
reciprocal lattice vector.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology

/-- The diagonal symbol displaced horizontally from its Fermi point,
with the positive Fourier character of (6.17). -/
noncomputable def planeHorizontalDiagonalSymbol (K : PlaneKernel) (γ : Fin 4) (t : ℝ) : ℂ :=
  ∑' r : Position, positionCharacter (t, 0) r * (fermiPhase γ r * planeRootedQuadratic K γ r)

/-- The signed quartic symbol on conserving slow momenta. The first
site is pinned, and the remaining three positions retain their phases. -/
noncomputable def planeConservingQuarticSymbol (K : PlaneKernel) (p : Fin 3 → ℝ × ℝ) : ℂ :=
  ∑' x : Position × Position × Position,
    (positionCharacter (p 0) x.1 * positionCharacter (p 1) x.2.1 *
      positionCharacter (p 2) x.2.2) * planeQuarticTerm K x

/-- Evaluation at the four Fermi momenta gives the quartic readout. -/
theorem planeConservingQuarticSymbol_zero (K : PlaneKernel) :
    planeConservingQuarticSymbol K 0 = planeEll K := by
  simp [planeConservingQuarticSymbol, planeEll, positionCharacter]

private theorem horizontalCharacter_hasDerivAt (r : Position) (t : ℝ) :
    HasDerivAt (fun u : ℝ => positionCharacter (u, 0) r)
      (positionCharacter (t, 0) r * (Complex.I * (r.1 : ℂ))) t := by
  have h₁ : HasDerivAt (fun z : ℂ => z * ((r.1 : ℂ) * Complex.I))
      ((r.1 : ℂ) * Complex.I) (t : ℂ) := by
    simpa only [one_mul, id_eq] using
      (hasDerivAt_id (t : ℂ)).mul_const ((r.1 : ℂ) * Complex.I)
  have h₂ := (Complex.hasDerivAt_exp _).comp (t : ℂ) h₁
  have h₃ := h₂.comp_ofReal (z := t)
  simpa only [positionCharacter, zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_intCast,
    Function.comp_def, mul_assoc, mul_comm Complex.I (r.1 : ℂ)] using h₃

private theorem norm_horizontalCharacter (r : Position) (t : ℝ) :
    ‖positionCharacter (t, 0) r‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I (t * (r.1 : ℝ) + 0 * (r.2 : ℝ))

/-- The diagonal first moment is the derivative on the conserving
horizontal momentum line at the Fermi point. -/
theorem planeHorizontalDiagonalSymbol_hasDerivAt_of_summable (K : PlaneKernel) (γ : Fin 4)
    (h : PlaneReadoutsSummable K) :
    HasDerivAt (planeHorizontalDiagonalSymbol K γ) (planeKineticA K γ) 0 := by
  let b (r : Position) := fermiPhase γ r * planeRootedQuadratic K γ r
  let g (r : Position) (t : ℝ) := positionCharacter (t, 0) r * b r
  let g' (r : Position) (t : ℝ) := positionCharacter (t, 0) r * planeSineTerm K γ Prod.fst r
  have hd (r : Position) (t : ℝ) : HasDerivAt (g r) (g' r t) t := by
    have hp := (horizontalCharacter_hasDerivAt r t).mul_const (b r)
    simpa only [g, g', b, planeSineTerm, mul_assoc] using hp
  have hb (r : Position) (t : ℝ) : ‖g' r t‖ ≤ ‖planeSineTerm K γ Prod.fst r‖ := by
    simp only [g', norm_mul, norm_horizontalCharacter, one_mul, le_rfl]
  have hzero : Summable (fun r => g r 0) := by
    refine Summable.of_norm ((h.2 γ).1.norm.congr fun r => ?_)
    have hphase : ‖fermiPhase γ r‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    simp only [g, b, norm_mul, norm_horizontalCharacter, hphase, one_mul]
  have hv := hasDerivAt_tsum ((h.2 γ).2.1.norm) hd hb hzero (0 : ℝ)
  have he (r : Position) : g' r 0 = planeSineTerm K γ Prod.fst r := by
    simp [g', positionCharacter]
  rw [show (∑' n, g' n 0) = planeKineticA K γ from tsum_congr he] at hv
  exact hv

/-- Agreement of the two conserving Fourier germs gives equal
quartic and kinetic scalars for the summable plane extensions. -/
theorem planeReadouts_eq_of_conserving_germs {K H : PlaneKernel}
    (hK : PlaneReadoutsSummable K) (hH : PlaneReadoutsSummable H)
    (hquartic : planeConservingQuarticSymbol K =ᶠ[𝓝 (0 : Fin 3 → ℝ × ℝ)]
      planeConservingQuarticSymbol H)
    (hquadratic : planeHorizontalDiagonalSymbol K 0 =ᶠ[𝓝 (0 : ℝ)]
      planeHorizontalDiagonalSymbol H 0) :
    planeEll K = planeEll H ∧ planeRatio K = planeRatio H := by
  refine ⟨?_, ?_⟩
  · simpa only [planeConservingQuarticSymbol_zero] using
      hquartic.eq_of_nhds
  · have hK' := planeHorizontalDiagonalSymbol_hasDerivAt_of_summable K 0 hK
    have hH' := planeHorizontalDiagonalSymbol_hasDerivAt_of_summable H 0 hH
    have h := (hK'.congr_of_eventuallyEq hquadratic.symm).unique hH'
    rw [planeRatio, planeRatio, h]

end TiltedIsing.Impl.Reference.GMT17Native

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRelativeFourier
import all TiltedIsing.Impl.RG.RouteBReferenceProfileFourier
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Integrability for the finite exchange of neutral matching integrals -/

public section

open Filter MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap InnerProductSpace
open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- An absolutely summable lattice placement row has an integrable
neutral Fourier integrand against the Schwartz profiles. -/
theorem packet9RouteB_relativeFourier_integrable
    {I : Type*} [Countable I] {n : ℕ}
    (F : Fin (n+1) → 𝓢(ReferenceSamplingPlane, ℂ))
    (d : I → Fin (n+1) → Fin 2 → ℤ)
    (w : I → ℂ) (hw : Summable fun i => ‖w i‖) :
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    Integrable (fun p : Fin n → ReferenceSamplingPlane => (∏ l, F l (η p l)) *
      ∑' i, w i * ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l) (d i l))) := by
  intro η
  let P := ReferenceSamplingPlane
  let phase (i : I) (p : Fin n → P) :=
    ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l) (d i l))
  let W (p : Fin n → P) := ∏ l, F l (η p l)
  have hη (l : Fin (n+1)) : Continuous (fun p : Fin n → P => η p l) := by
    refine Fin.cases ?_ (fun i => continuous_apply i) l
    exact (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).neg
  have hphase (i : I) : Continuous (phase i) := by
    refine continuous_finsetProd _ fun l _ => ?_
    apply Complex.continuous_exp.comp
    have h : Continuous (fun p : P =>
        referenceLatticeFourierPairing p (d i l)) := by
      change Continuous (fun p : P =>
        ((-2 * Real.pi * ⟪p, referenceLatticePoint (d i l)⟫_ℝ : ℝ) : ℂ) * Complex.I)
      fun_prop
    exact h.comp (hη l)
  have hnorm (i : I) (p : Fin n → P) : ‖w i * phase i p‖ = ‖w i‖ := by
    simp [phase]
  have hsum : Continuous (fun p : Fin n → P => ∑' i, w i * phase i p) :=
    continuous_tsum (fun i => (hphase i).const_mul (w i)) hw (fun i p => (hnorm i p).le)
  have hW : Integrable W := by
    simpa only [W, Fin.prod_univ_succ, η, Fin.cons_zero, Fin.cons_succ] using
      spectralWeight_integrable (F 0) (fun l => F l.succ)
  change Integrable (fun p : Fin n → P => W p * ∑' i, w i * phase i p)
  refine (hW.norm.mul_const (∑' i, ‖w i‖)).mono'
    (hW.aestronglyMeasurable.mul hsum.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hMass : Summable (fun i => ‖w i * phase i p‖) := hw.congr (fun i => (hnorm i p).symm)
  simpa only [hnorm] using norm_tsum_le_tsum_norm hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

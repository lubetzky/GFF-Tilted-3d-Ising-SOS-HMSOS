-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksInterpolation
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickSignedConfiguration

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Signed Wick derivatives through the internal position exhaustion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Polynomial Grassmann

/-- A fixed finite interpolation grid controls the sum of polynomial
derivatives even when the configuration index is infinite. -/
theorem polynomial_hasDerivAt_tsum_of_node_summable
    {I J : Type*} [Fintype J] (v : J → ℂ) (hv : Function.Injective v)
    (P : I → Polynomial ℂ) (hdeg : ∀ i, (P i).degree < Fintype.card J)
    (hs : ∀ j, Summable (fun i => (P i).eval (v j))) :
    let D := fun i => (P i).derivative.eval 0
    Summable (fun i => ‖D i‖) ∧
      HasDerivAt (fun θ : ℂ => ∑' i, (P i).eval θ) (∑' i, D i) 0 := by
  classical
  let B := fun j : J => Lagrange.basis Finset.univ v j
  let Q := Lagrange.interpolate Finset.univ v (fun j => ∑' i, (P i).eval (v j))
  let D := fun i => (P i).derivative.eval 0
  have hP (i : I) : P i = Lagrange.interpolate Finset.univ v (fun j => (P i).eval (v j)) :=
    Lagrange.eq_interpolate hv.injOn (by simpa only [Finset.card_univ] using hdeg i)
  have h_eval (w : J → ℂ) (θ : ℂ) :
      (Lagrange.interpolate Finset.univ v w).eval θ = ∑ j, w j * (B j).eval θ := by
    simp only [B, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, eval_mul, eval_C]
  have h_derivative (w : J → ℂ) :
      (Lagrange.interpolate Finset.univ v w).derivative.eval 0 =
        ∑ j, w j * (B j).derivative.eval 0 := by
    simp only [B, Lagrange.interpolate_apply, map_sum, derivative_C_mul,
      Polynomial.eval_finsetSum, eval_mul, eval_C]
  have hD : D = fun i => ∑ j, (P i).eval (v j) * (B j).derivative.eval 0 := by
    funext i
    exact (congrArg (fun p : Polynomial ℂ => p.derivative.eval 0) (hP i)).trans (h_derivative _)
  have hsum : Summable D := by
    rw [hD]
    exact summable_sum (fun j _ => (hs j).mul_right _)
  have hDQ : (∑' i, D i) = Q.derivative.eval 0 := by
    rw [hD, Summable.tsum_finsetSum (fun j _ => (hs j).mul_right _), h_derivative]
    simp only [tsum_mul_right]
  have hQ (θ : ℂ) : (∑' i, (P i).eval θ) = Q.eval θ := by
    have he (i : I) : (P i).eval θ = ∑ j, (P i).eval (v j) * (B j).eval θ :=
      (congrArg (Polynomial.eval θ) (hP i)).trans (h_eval _ _)
    simp_rw [he]
    rw [Summable.tsum_finsetSum (fun j _ => (hs j).mul_right _), h_eval]
    simp only [tsum_mul_right]
  exact ⟨hsum.norm, hDQ ▸ (Q.hasDerivAt 0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hQ)⟩

/-- At a fixed connected vertex, finitely many unmarked summability tests
suffice to differentiate the full internal sum. The derivative is the
absolutely summable original signed line and cofactor series. -/
theorem wickContraction_hasDerivAt_signedMarks_of_node_summable
    {L X : Type*} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g dg : (L × X) → (L × X) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X)
    (v : Fin (q + 1) → ℂ) (hv : Function.Injective v) :
    let y := fun z : Fin (q + q) → L × X => jetKernelOneStepOccurrences z α x
    let G := fun (θ : ℂ) l m => g l m + θ * dg l m
    (∀ j, Summable (fun z => jetKernelOneStepInputProduct a K (y z) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance (G (v j)) z))) →
    Summable (fun z => ‖jetWickCompleteSignedMarks a g dg K (y z)‖) ∧
      HasDerivAt (fun θ : ℂ => jetKernelOneStepContraction a (G θ) K α x)
        (∑' z, jetWickCompleteSignedMarks a g dg K (y z)) 0 := by
  intro y G hnodes
  let P := fun z : Fin (q + q) → L × X =>
    Polynomial.C (jetKernelOneStepInputProduct a K (y z)) *
      jetPropagatorMarkVertexPolynomial a (jetKernelOneStepCovariance g z)
        (jetKernelOneStepCovariance dg z)
  have hP (z : Fin (q + q) → L × X) (θ : ℂ) :
      (P z).eval θ = jetKernelOneStepInputProduct a K (y z) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance (G θ) z) := by
    rw [show P z = _ from rfl, Polynomial.eval_mul, Polynomial.eval_C,
      jetPropagatorMark_vertex_polynomial a heven]
    rfl
  have hdegree (z : Fin (q + q) → L × X) : (P z).degree < Fintype.card (Fin (q + 1)) := by
    have hn : (P z).natDegree ≤ q :=
      (Polynomial.natDegree_C_mul_le _ _).trans (jetPropagatorMark_vertex_natDegree_le _ _ _)
    rw [Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hn))
  obtain ⟨hs, hd⟩ := polynomial_hasDerivAt_tsum_of_node_summable v hv P hdegree
    (fun j => by simpa only [hP] using hnodes j)
  have hz (z : Fin (q + q) → L × X) :
      (fun i => y z (Fin.castAdd n i)) = z := by
    funext i
    exact Fin.append_left _ _ _
  have hdP (z : Fin (q + q) → L × X) :
      (P z).derivative.eval 0 = jetWickCompleteSignedMarks a g dg K (y z) := by
    have hreal := jetWickComplete_hasDerivAt_signedMarks a heven g dg K (y z)
    dsimp only at hreal
    rw [hz z] at hreal
    have hpoly : HasDerivAt (fun θ : ℝ => (P z).eval (θ : ℂ)) ((P z).derivative.eval 0) 0 := by
      have hzero : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
      exact HasDerivAt.comp_ofReal (z := (0 : ℝ)) (hzero.symm ▸ (P z).hasDerivAt 0)
    exact (hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun θ => (hP z θ).symm))).unique hreal
  refine ⟨?_, ?_⟩
  · simpa only [hdP] using hs
  · simpa only [hP, hdP, jetKernelOneStepContraction] using hd

end TiltedIsing.Impl.RG.Packet3

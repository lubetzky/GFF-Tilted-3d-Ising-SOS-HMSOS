-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceJetCalculus
import Mathlib.Tactic

/-! # Coordinate jets and Fréchet derivatives

This connects the actual mixed coordinate derivatives to the Fréchet
Gevrey bounds supplied by the shell data (the proof of Lemma 5.18 [`lem:infrared-covariance`]).
-/

public section
open scoped ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- An ordered word of momentum derivatives, with no symmetry assumption. -/
@[expose] noncomputable def infraredWordJet : (n : ℕ) →
    (Fin n → ℝ × ℝ) → (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)
  | 0, _, f => f
  | n + 1, v, f => fun x => fderiv ℝ (infraredWordJet n (Fin.tail v) f) x (v 0)

/-- Ordered derivatives are evaluations of the actual iterated Fréchet derivative. -/
theorem infraredWordJet_eq_iteratedFDeriv
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) (v : Fin n → ℝ × ℝ) :
    ∀ x ∈ U, infraredWordJet n v f x = iteratedFDeriv ℝ n f x v := by
  induction n with
  | zero => intro x hx; simp [infraredWordJet, iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro x hx
    have heq : infraredWordJet n (Fin.tail v) f =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (Fin.tail v) y hy
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv (m := n) (by exact_mod_cast ENat.natCast_lt_top n)
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (infraredWordJet n (Fin.tail v) f) x (v 0) = _
    rw [heq.fderiv_eq]

/-- The word containing `a` first-axis and then `b` second-axis directions. -/
@[expose] def infraredCoordinateWord (a b : ℕ) : Fin (b + a) → ℝ × ℝ :=
  fun i => if i.val < a then (1, 0) else (0, 1)

/-- Coordinate-word derivatives agree with the mixed derivative. -/
theorem infraredWordJet_coordinateWord (a b : ℕ) (f : ℝ × ℝ → ℂ) :
    infraredWordJet (b + a) (infraredCoordinateWord a b) f =
      shellMultiPartial f (a, b) := by
  induction a with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ih =>
      simp only [Nat.add_zero] at ih
      unfold infraredWordJet
      change (fun x => fderiv ℝ (infraredWordJet b _ f) x _) =
        shellPartialY (shellPartialYIterate b f)
      have htail : Fin.tail (infraredCoordinateWord 0 (b + 1)) =
          infraredCoordinateWord 0 b := by funext i; simp [Fin.tail, infraredCoordinateWord]
      rw [htail, ih]
      rfl
  | succ a ih =>
    unfold infraredWordJet
    change (fun x => fderiv ℝ (infraredWordJet (b + a) _ f) x _) =
      shellPartialX (shellPartialXIterate a (shellPartialYIterate b f))
    have htail : Fin.tail (infraredCoordinateWord (a + 1) b) =
        infraredCoordinateWord a b := by
      funext i
      simp only [Fin.tail, infraredCoordinateWord, Fin.val_succ]
      simp
    rw [htail, ih]
    rfl

/-- Every mixed coordinate derivative is bounded by the corresponding
Fréchet derivative norm, in the product-norm convention. -/
theorem shellMultiPartial_norm_le_iteratedFDeriv
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (x : ℝ × ℝ) (hx : x ∈ U) (a b : ℕ) :
    ‖shellMultiPartial f (a, b) x‖ ≤ ‖iteratedFDeriv ℝ (a + b) f x‖ := by
  rw [← infraredWordJet_coordinateWord,
    infraredWordJet_eq_iteratedFDeriv hU hf (b + a) _ x hx]
  rw [Nat.add_comm a b]
  have hv : ∀ i, ‖infraredCoordinateWord a b i‖ = 1 := by
    intro i
    simp only [infraredCoordinateWord]
    split <;> norm_num [Prod.norm_def]
  have h := (iteratedFDeriv ℝ (b + a) f x).le_opNorm (infraredCoordinateWord a b)
  simpa only [hv, Finset.prod_const_one, mul_one] using h

end TiltedIsing.Impl.RG

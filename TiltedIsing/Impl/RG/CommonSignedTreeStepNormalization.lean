-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStep

import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
import Mathlib.Tactic

/-! # Field-unit conversion for the finite occurrence contraction -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem complete_halfDegree_sum {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) :
    (∑ i, (a.words i).length / 2) = q + n / 2 := by
  have hlen : ∀ i, (a.words i).length = 2 * ((a.words i).length / 2) := by
    intro i
    obtain ⟨k, hk⟩ := heven i
    omega
  have hsum : (∑ i, (a.words i).length) = q + q + n := by
    simpa using jetKernelOneStep_sum_occurrences a (fun _ => (1 : ℕ))
  have hs : 2 * (∑ i, (a.words i).length / 2) = q + q + n := calc
    _ = ∑ i, 2 * ((a.words i).length / 2) := Finset.mul_sum ..
    _ = ∑ i, (a.words i).length := Finset.sum_congr rfl (fun i _ => (hlen i).symm)
    _ = _ := hsum
  omega

/-- See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Rescaling only the external fields in the old units gives
the same finite coefficient as rescaling every complete occurrence and
using the new covariance `ζin G`. For zero external degree the coefficient
has no additional field normalization. -/
theorem finiteContraction_fieldUnits {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (G : (L × X) → (L × X) → ℂ) (F : Finset (Fin (q + q) → L × X))
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (ζin : ℂ) (hζ : ζin ≠ 0) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepFiniteContraction a (fun l m => ζin * G l m) F
      (fun i β y => ζin⁻¹ ^ ((a.words i).length / 2) * K i β y) α x =
      ζin⁻¹ ^ (n / 2) * jetKernelOneStepFiniteContraction a G F K α x := by
  simp only [jetKernelOneStepFiniteContraction_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hC :
      renormalizedVertexCumulant a (jetKernelOneStepCovariance (fun l m => ζin * G l m) z) =
        ζin ^ q * renormalizedVertexCumulant a (jetKernelOneStepCovariance G z) := by
    change renormalizedVertexCumulant a
      (fun i j => ζin * jetKernelOneStepCovariance G z i j) = _
    simpa only [one_mul, mul_one, one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      jetKernelOneStepCovariance] using jetKernelOneStep_cumulant_row_column a heven
        (jetKernelOneStepCovariance G z) (fun _ => ζin) (fun _ => 1)
  rw [hC]
  simp only [jetKernelOneStepInputProduct, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, complete_halfDegree_sum a heven, pow_add]
  have hzq : ζin⁻¹ ^ q * ζin ^ q = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hζ, one_pow]
  calc
    _ = (ζin⁻¹ ^ q * ζin ^ q) * (ζin⁻¹ ^ (n / 2) *
        ((∏ i, K i (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).1)
          (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).2)) *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance G z))) := by ring
    _ = _ := by rw [hzq, one_mul]

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProjectedBasisTaylor

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! # The norm of the symmetric finite-cutoff scalar series -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

private theorem symmetricMultilinear_norm_le_of_diag
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (p q : E [×n]→L[ℂ] ℂ)
    (hs : ∀ z (σ : Equiv.Perm (Fin n)), q (z ∘ σ) = q z)
    (hd : ∀ z : E, p (fun _ => z) = q (fun _ => z)) : ‖q‖ ≤ ‖p‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun z => ?_
  have hEq :=
    congrArg (fun F : E → ℂ => iteratedFDeriv ℂ n F 0 z) (funext hd)
  rw [p.iteratedFDeriv_comp_diagonal, q.iteratedFDeriv_comp_diagonal] at hEq
  simp only [show (fun (σ : Equiv.Perm (Fin n)) => q (fun i => z (σ i))) = fun _ => q z from
    funext (hs z), Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hEq
  have hnorm : (n.factorial : ℝ) * ‖q z‖ ≤
      (n.factorial : ℝ) * (‖p‖ * ∏ i, ‖z i‖) := calc
    _ = ‖∑ σ : Equiv.Perm (Fin n), p (fun i => z (σ i))‖ := by
      rw [hEq, norm_mul, Complex.norm_natCast]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p (fun i => z (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin n), ‖p‖ * ∏ i, ‖z i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      exact (p.le_opNorm _).trans_eq (congrArg (‖p‖ * ·) (Equiv.prod_comp σ fun i => ‖z i‖))
    _ = _ := by simp [nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
  exact le_of_mul_le_mul_left hnorm (by exact_mod_cast Nat.factorial_pos n)

/-- An operator-norm budget for the finite connected vacuum diagonal
also bounds the canonical symmetric series, with no change of radius
or increase of the coefficient bounds. -/
theorem packet9UV_projectedScalarSeries_norm_le_of_diagonal
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ) (δ : ℝ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let T : (ℂ × (Fin m → ℂ)) →L[ℂ] (ℂ × (Fin m → ℂ)) :=
      (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).prod
        ((δ : ℂ) • ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ))
    let A (n : ℕ) (z : ℂ × (Fin m → ℂ)) := (basis _).coord ∅
      (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
        (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
          (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
            gmt20SignedUVSourceTerm P packet7C3UVProfile L N J z.2)) n))
    (∀ n z, p n (fun _ => z) = A n (T z)) →
    ∀ q : FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ,
      (∀ n z, q n (fun _ => z) = A n z) →
      (∀ n z (σ : Equiv.Perm (Fin n)), q n (z ∘ σ) = q n z) →
      ∀ n, ‖(q n).compContinuousLinearMap (fun _ => T)‖ ≤ ‖p n‖ := by
  intro P c T A hp q hq hs n
  apply symmetricMultilinear_norm_le_of_diag
  · intro z σ
    exact hs n (fun i => T (z i)) σ
  · intro z
    rw [hp, ContinuousMultilinearMap.compContinuousLinearMap_apply, hq]

end TiltedIsing.Impl.RG.Weak51
end

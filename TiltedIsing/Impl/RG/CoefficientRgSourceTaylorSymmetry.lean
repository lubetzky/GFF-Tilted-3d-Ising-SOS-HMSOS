-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceFunctionalSeries
import Mathlib.Tactic

/-! # Symmetric labeled coefficients of the source Taylor expansions -/

public section

namespace TiltedIsing.Impl.RG

/-- Average a labeled kernel over source permutations. Coincident
edge labels still enter the average with their full multiplicity. -/
@[expose] noncomputable def coefficientRgSymmetricSourceKernel {m : ℕ} {E : Type*}
    (W : (Fin m → E) → ℂ) (e : Fin m → E) : ℂ :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), W (e ∘ σ)

/-- The symmetrized coefficient is invariant under every relabeling. -/
theorem coefficientRgSymmetricSourceKernel_comp {m : ℕ} {E : Type*}
    (W : (Fin m → E) → ℂ) (e : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    coefficientRgSymmetricSourceKernel W (e ∘ σ) = coefficientRgSymmetricSourceKernel W e := by
  unfold coefficientRgSymmetricSourceKernel
  congr 1
  simpa only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_assoc] using
    (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin m) => W (e ∘ τ)))

/-- Convex averaging preserves a shared bound on the coefficients of
every permutation of the specified tuple. -/
theorem norm_coefficientRgSymmetricSourceKernel_le {m : ℕ} {E : Type*}
    (W : (Fin m → E) → ℂ) (e : Fin m → E) {B : ℝ}
    (h : ∀ σ : Equiv.Perm (Fin m), ‖W (e ∘ σ)‖ ≤ B) :
    ‖coefficientRgSymmetricSourceKernel W e‖ ≤ B := by
  let k := Fintype.card (Equiv.Perm (Fin m))
  have hk : 0 < (k : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < k)
  have hs : ‖∑ σ : Equiv.Perm (Fin m), W (e ∘ σ)‖ ≤ (k : ℝ) * B :=
    (norm_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _σ : Equiv.Perm (Fin m), B := Finset.sum_le_sum fun σ _ => h σ
        _ = (k : ℝ) * B := by simp [k, nsmul_eq_mul])
  unfold coefficientRgSymmetricSourceKernel
  change ‖(k : ℂ)⁻¹ * _‖ ≤ B
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hk.le)).trans
    (by rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul])

/-- Symmetrizing a homogeneous coefficient leaves the polynomial on the
finite source space identical (§5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgSourceTaylorSum_symmetrize {F : Finset CoefficientRgEdge} (m : ℕ)
    (W : (Fin m → F) → ℂ) (A : CoefficientRgFiniteSource F) :
    coefficientRgSourceTaylorSum m (coefficientRgSymmetricSourceKernel W) A =
      coefficientRgSourceTaylorSum m W A := by
  classical
  let k := Fintype.card (Equiv.Perm (Fin m))
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos : 0 < k).ne'
  have hreindex (σ : Equiv.Perm (Fin m)) :
      (∑ e : Fin m → F, W (e ∘ σ) * ∏ i, A (e i)) =
        coefficientRgSourceTaylorSum m W A := by
    let p := Equiv.arrowCongr σ.symm (Equiv.refl (↥F))
    unfold coefficientRgSourceTaylorSum
    calc
      _ = ∑ e : Fin m → F, W (p e) * ∏ i, A (p e i) := by
        apply Finset.sum_congr rfl
        intro e _
        change W (e ∘ σ) * (∏ i, A (e i)) = W (e ∘ σ) * ∏ i, A (e (σ i))
        rw [Equiv.prod_comp σ (fun i => A (e i))]
      _ = _ := Equiv.sum_comp p (fun e : Fin m → F => W e * ∏ i, A (e i))
  conv_lhs => unfold coefficientRgSourceTaylorSum coefficientRgSymmetricSourceKernel
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hreindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]

/-- An expansion at zero of a source term vanishing at zero has zero
degree-zero coefficient. All positive-degree terms vanish at zero source
independently of their kernels (§5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgSourceTaylor_degreeZero_eq_zero_of_hasSum
    {F : Finset CoefficientRgEdge}
    (W : (m : ℕ) → (Fin m → F) → ℂ)
    (h : HasSum (fun m => coefficientRgSourceTaylorSum m (W m) 0) 0)
    (e : Fin 0 → F) : W 0 e = 0 := by
  classical
  have hz (m : ℕ) (hm : m ≠ 0) : coefficientRgSourceTaylorSum m (W m) 0 = 0 :=
    coefficientRgSourceTaylorSum_zero m (W m) (fun he => (hm he).elim)
  have ht : (fun m => coefficientRgSourceTaylorSum m (W m) 0) =
      Pi.single 0 (W 0 e) := by
    funext m
    by_cases hm : m = 0
    · subst m
      rw [Pi.single_eq_same]
      unfold coefficientRgSourceTaylorSum
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne
        exact (hne (Subsingleton.elim _ _)).elim
      · intro he
        exact (he (Finset.mem_univ _)).elim
    · rw [hz m hm, Pi.single_eq_of_ne hm]
  rw [ht] at h
  have hs : HasSum (Pi.single 0 (W 0 e) : ℕ → ℂ) (W 0 e) := by
    simpa only [Pi.single_eq_same] using
      (hasSum_single (f := (Pi.single 0 (W 0 e) : ℕ → ℂ)) 0
        (fun m hm => Pi.single_eq_of_ne hm _))
  exact hs.unique h

/-- The spatial bounds in the shell statement depend only on the set of
edge anchors, so they apply to the symmetrized coefficients with no loss. -/
theorem coefficientRgEdgeTupleDiameter_comp {m : ℕ} (e : Fin m → CoefficientRgEdge)
    (σ : Equiv.Perm (Fin m)) :
    coefficientRgEdgeTupleDiameter (e ∘ σ) = coefficientRgEdgeTupleDiameter e := by
  by_cases hm : m = 0
  · simp [coefficientRgEdgeTupleDiameter, hm]
  have hle (d : Fin m → CoefficientRgEdge) (τ : Equiv.Perm (Fin m)) :
      coefficientRgEdgeTupleDiameter (d ∘ τ) ≤ coefficientRgEdgeTupleDiameter d := by
    let dist (ij : Fin m × Fin m) : ℝ := Real.sqrt
      ((((d ij.1).1.1 - (d ij.2).1.1 : ℤ) : ℝ) ^ 2 +
       (((d ij.1).1.2 - (d ij.2).1.2 : ℤ) : ℝ) ^ 2)
    simp only [coefficientRgEdgeTupleDiameter, dite_eq_right hm, Function.comp_apply]
    refine Finset.sup'_le _ _ fun ij _ => ?_
    exact Finset.le_sup' dist (Finset.mem_univ (τ ij.1, τ ij.2))
  apply le_antisymm (hle e σ)
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hle (e ∘ σ) σ.symm

/-! ## Statement

The labels are the ordered finite lists used in the source expansions.
The exact source polynomial and any permutation-invariant bounds
survive symmetrization. A physical source-only term whose zero-source
value is zero has no constant term in any such expansion.
-/

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickLoopBound
public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-!
# Joint absolute mass after splitting internal Wick lines

The splitting sites of the same-vertex lines are additional summation
variables. Each row is summable over its site variable. Its total
absolute mass can replace the same-vertex matrix entry in the BBF
bound. Crossing lines retain their original masses.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Joint summability of split Wick terms follows from the original
positive BBF mass. For crossing lines the row is effectively a
singleton with the original covariance modulus. Same-vertex rows
may add an arbitrary countable splitting variable with bounded
absolute mass. -/
theorem jetWick_split_sites_joint_summable
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤)
    {V : Type*} (Z : Fin q → Type*)
    (C : V → Matrix (Fin q) (Fin q) ℂ) (K : V → ℂ)
    (R : ℝ) (hR : 0 < R) (hC : ∀ v i j, ‖C v i j‖ ≤ R ^ 2)
    (L : (v : V) → (i : Fin q) → Z i → ℂ)
    (hL : ∀ v i, Summable (fun z => ‖L v i z‖))
    (hloop : ∀ v i, a.blackVertex (σ i) = a.whiteVertex i →
      (∑' z, ‖L v i z‖) ≤ R ^ 2)
    (hcross : ∀ v i, a.blackVertex (σ i) ≠ a.whiteVertex i →
      (∑' z, ‖L v i z‖) = ‖C v (σ i) i‖)
    (hK : Summable (fun v => ‖K v‖ * jetKernelOneStepWickMajorant a (C v) R)) :
    Summable (fun v : V × ((i : Fin q) → Z i) =>
      ‖K v.1 * ∏ i, L v.1 i (v.2 i)‖) := by
  let mass (v : V) (i : Fin q) := ∑' z, ‖L v i z‖
  have hmass (v : V) (i : Fin q) : 0 ≤ mass v i :=
    tsum_nonneg (fun _ => norm_nonneg _)
  let term (v : V) (z : (i : Fin q) → Z i) := ‖K v * ∏ i, L v i (z i)‖
  have hfib (v : V) : Summable (term v) ∧ (∑' z, term v z) ≤ ‖K v‖ * ∏ i, mass v i := by
    obtain ⟨h₁, h₂⟩ := jetKernelOneStep_fintype_product_rows
      (fun i z => ‖L v i z‖) (mass v) (fun _ _ => norm_nonneg _)
      (hL v) (fun _ => le_rfl)
    refine ⟨?_, ?_⟩
    · simpa only [term, norm_mul, norm_prod] using h₁.mul_left ‖K v‖
    · simpa only [term, norm_mul, norm_prod, tsum_mul_left] using
        mul_le_mul_of_nonneg_left h₂ (norm_nonneg (K v))
  have hprod (v : V) : (∏ i, mass v i) ≤ jetKernelOneStepWickMajorant a (C v) R := by
    let D : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      if a.blackVertex i = a.whiteVertex j ∧ i = σ j then (mass v j : ℂ) else C v i j
    have hD (i j : Fin q) : ‖D i j‖ ≤ R ^ 2 := by
      by_cases h : a.blackVertex i = a.whiteVertex j ∧ i = σ j
      · rw [show D i j = (mass v j : ℂ) by simp only [D, ite_eq_left h],
          Complex.norm_real, Real.norm_of_nonneg (hmass v j)]
        exact hloop v j (h.2 ▸ h.1)
      · simpa [D, h] using hC v i j
    have hc (i j : Fin q) (hne : a.blackVertex i ≠ a.whiteVertex j) : D i j = C v i j := by
      simp [D, hne]
    have hdiag (i : Fin q) : ‖D (σ i) i‖ = mass v i := by
      by_cases h : a.blackVertex (σ i) = a.whiteVertex i
      · simp [D, h, Real.norm_of_nonneg (hmass v i)]
      · simpa [D, h] using (hcross v i h).symm
    have hh := jetKernelOneStep_wickPermutation_le_majorant_of_offVertex_eq
      a heven (C v) D R hR hD hc σ
    have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
      rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with hs | hs <;> simp [hs]
    simpa only [ite_eq_left hconn, gaussianMomentCoefficient, norm_mul, norm_prod,
      hsign, one_mul, hdiag] using hh
  have hout : Summable (fun v => ∑' z, term v z) :=
    hK.of_nonneg_of_le (fun v => tsum_nonneg (fun _ => norm_nonneg _))
      (fun v => (hfib v).2.trans (mul_le_mul_of_nonneg_left (hprod v) (norm_nonneg _)))
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun v => (hfib v).1, hout⟩

end TiltedIsing.Impl.RG

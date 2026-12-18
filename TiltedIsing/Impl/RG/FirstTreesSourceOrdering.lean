-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSourceExterior
import Mathlib.Tactic

/-! # Fermionic signs in the source's paired-edge order

Lemma 4.2 [`lem:pattern-algebra`]; Theorem 5.10 [`thm:truncated_expectation_bound`]. Reordering complete input words
contributes unit phases. These phases must be retained in the complex
coefficients, even though they disappear from their absolute bounds.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Reordering a list of exterior generators changes its product only
by a scalar of modulus one. This includes words with repeated labels.
-/
theorem firstTreeExteriorWord_perm_phase {X M : Type*} [AddCommGroup M] [Module ℂ M]
    {l₁ l₂ : List X} (h : l₁.Perm l₂) (v : X → M) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      (l₁.map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod =
        z • (l₂.map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod := by
  induction h with
  | nil => exact ⟨1,norm_one,by simp⟩
  | cons x h ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨z,hz,?_⟩
    simp only [List.map_cons,List.prod_cons]
    rw [he,mul_smul_comm]
  | swap x y l =>
    refine ⟨-1,by simp,?_⟩
    simp only [List.map_cons,List.prod_cons,neg_smul,one_smul]
    have he : ExteriorAlgebra.ι ℂ (v y)*ExteriorAlgebra.ι ℂ (v x) =
        -(ExteriorAlgebra.ι ℂ (v x)*ExteriorAlgebra.ι ℂ (v y)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (v y) (v x))
    rw [← mul_assoc,he,neg_mul,mul_assoc]
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨z,hz,h₁⟩ := ih₁
    obtain ⟨w,hw,h₂⟩ := ih₂
    refine ⟨z*w,by rw [norm_mul,hz,hw,mul_one],?_⟩
    rw [h₁,h₂,smul_smul]

/-- Unit phases at complete vertices change the actual Gaussian
cumulant by their product, and hence preserve every coefficient norm.
No phases are discarded in the equality of the complex expressions.
-/
theorem firstTreeCumulant_coordinate_norm_of_phases {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (X Y : V → GaussianExternalAlgebra n d)
    (hphase : ∀ v, ∃ z : ℂ, ‖z‖ = 1 ∧ X v = z • Y v)
    (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C X)‖ =
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C Y)‖ := by
  choose z hz he using hphase
  rw [show X = fun v => z v • Y v from funext he,
    firstTreeCovarianceCumulant_smul_inputs,map_smul,norm_smul,norm_prod]
  simp [hz]

end TiltedIsing.Impl.RG

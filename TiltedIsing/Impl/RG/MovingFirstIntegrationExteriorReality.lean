-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesOrderedSupport
import Mathlib.Tactic

/-! # Real coordinates in the ordered exterior basis

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. Products of ordered words have real structure
constants. This permits a real-covariance argument with the signed
Berezin coefficients, in place of a comparison of their magnitudes.
-/

public section
open Classical
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- Every coordinate in the induced ordered exterior basis is real. -/
@[expose] def ExteriorCoordinatesReal {X M : Type*} [LinearOrder X]
    [AddCommGroup M] [Module ℂ M] (b : Module.Basis X ℂ M) (v : ExteriorAlgebra ℂ M) : Prop :=
  ∀ U, conj (b.ExteriorAlgebra.coord U v) = b.ExteriorAlgebra.coord U v

namespace ExteriorCoordinatesReal
variable {X M : Type*} [LinearOrder X] [AddCommGroup M] [Module ℂ M]

private theorem basis_real (b : Module.Basis X ℂ M) (U : Finset X) :
    ExteriorCoordinatesReal b (b.ExteriorAlgebra U) := by
  intro V
  rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  split_ifs <;> simp

theorem zero (b : Module.Basis X ℂ M) : ExteriorCoordinatesReal b 0 := by
  intro U
  simp

theorem add {b : Module.Basis X ℂ M} {v w : ExteriorAlgebra ℂ M}
    (hv : ExteriorCoordinatesReal b v) (hw : ExteriorCoordinatesReal b w) :
    ExteriorCoordinatesReal b (v+w) := by
  intro U
  rw [map_add, map_add, hv U, hw U]

theorem smul {b : Module.Basis X ℂ M} {v : ExteriorAlgebra ℂ M} {c : ℂ}
    (hv : ExteriorCoordinatesReal b v) (hc : conj c = c) : ExteriorCoordinatesReal b (c • v) := by
  intro U
  simp only [map_smul, smul_eq_mul, map_mul, hc, hv U]

theorem sum {I : Type*} {b : Module.Basis X ℂ M} (s : Finset I) (f : I → ExteriorAlgebra ℂ M)
    (h : ∀ i ∈ s, ExteriorCoordinatesReal b (f i)) : ExteriorCoordinatesReal b (∑ i ∈ s, f i) := by
  intro U
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi U)

/-- A word of unit coordinate generators has real coefficients, including
the sign from its permutation into the exterior basis order. -/
theorem basis_word (b : Module.Basis X ℂ M) {n : ℕ} (v : Fin n → X) :
    ExteriorCoordinatesReal b (ExteriorAlgebra.ιMulti ℂ n (b ∘ v)) := by
  by_cases hv : Function.Injective v
  · let S := Finset.univ.image v
    have hc : S.card = n := by
      rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
    let σ : Equiv.Perm (Fin n) :=
      (Finset.orderIsoOfFin S hc).toEquiv.trans
        ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective v hv).symm)
    have hs : ExteriorAlgebra.ιMulti ℂ n (b ∘ v ∘ σ) = b.ExteriorAlgebra S := by
      rw [ExteriorAlgebra.basis_apply_ofCard _ hc, ExteriorAlgebra.ιMulti_family]
      apply congrArg (ExteriorAlgebra.ιMulti ℂ n)
      funext i
      apply congrArg b
      simp [σ, Equiv.apply_ofInjective_symm]
      rfl
    rw [show ExteriorAlgebra.ιMulti ℂ n (b ∘ v ∘ σ) =
        (σ.sign : ℂ) • ExteriorAlgebra.ιMulti ℂ n (b ∘ v) by
      rw [← Function.comp_assoc, AlternatingMap.map_perm]
      simp [Units.smul_def, Int.cast_smul_eq_zsmul]] at hs
    rcases Int.units_eq_one_or σ.sign with h | h
    · rw [h] at hs
      have h₁ : ExteriorAlgebra.ιMulti ℂ n (b ∘ v) = b.ExteriorAlgebra S := by simpa using hs
      rw [h₁]
      exact basis_real b S
    · rw [h] at hs
      have hreal := (basis_real b S).smul (show conj (-1 : ℂ) = -1 by simp)
      rw [← hs] at hreal
      simpa using hreal
  · rw [AlternatingMap.map_eq_zero_of_not_injective _ _
      (fun h => hv (Function.Injective.of_comp h))]
    exact zero b

/-- All exterior words whose input vectors have real coordinates have
real exterior coefficients. -/
theorem word [Fintype X] (b : Module.Basis X ℂ M) {n : ℕ} (v : Fin n → M)
    (hv : ∀ i x, conj (b.coord x (v i)) = b.coord x (v i)) :
    ExteriorCoordinatesReal b (ExteriorAlgebra.ιMulti ℂ n v) := by
  have h : v = fun i => ∑ x, b.coord x (v i) • b x := by
    funext i
    simpa only [Module.Basis.coord_apply] using (b.sum_repr (v i)).symm
  rw [h]
  change ExteriorCoordinatesReal b ((ExteriorAlgebra.ιMulti ℂ n).toMultilinearMap _)
  rw [MultilinearMap.map_sum]
  apply sum
  intro r _
  change ExteriorCoordinatesReal b (ExteriorAlgebra.ιMulti ℂ n (fun i => b.coord (r i) (v i) • b (r i)))
  rw [AlternatingMap.map_smul_univ]
  exact (basis_word b r).smul (by simp only [map_prod, hv])

/-- Reality is closed under exterior multiplication in the same ordered
basis. The basis products are concatenated words of unit vectors. -/
theorem mul [Fintype X] {b : Module.Basis X ℂ M} {v w : ExteriorAlgebra ℂ M}
    (hv : ExteriorCoordinatesReal b v) (hw : ExteriorCoordinatesReal b w) :
    ExteriorCoordinatesReal b (v*w) := by
  have hb (U V : Finset X) : ExteriorCoordinatesReal b (b.ExteriorAlgebra U * b.ExteriorAlgebra V) := by
    rw [ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card),
      ExteriorAlgebra.basis_apply_ofCard _ (rfl : V.card = V.card),
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_family,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
    convert basis_word b (Fin.append (U.orderEmbOfFin rfl) (V.orderEmbOfFin rfl)) using 2
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Function.comp_def] <;> rfl
  have he : v*w = ∑ U, ∑ V, b.ExteriorAlgebra.coord U v •
      (b.ExteriorAlgebra.coord V w • (b.ExteriorAlgebra U * b.ExteriorAlgebra V)) := by
    calc
      _ = (∑ U, b.ExteriorAlgebra.coord U v • b.ExteriorAlgebra U) *
          (∑ V, b.ExteriorAlgebra.coord V w • b.ExteriorAlgebra V) := by
        simpa only [Module.Basis.coord_apply] using congrArg₂ (· * ·)
          (b.ExteriorAlgebra.sum_repr v).symm (b.ExteriorAlgebra.sum_repr w).symm
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun U _ => Finset.sum_congr rfl (fun V _ =>
          smul_comm _ _ _))
  rw [he]
  apply sum
  intro U _
  apply sum
  intro V _
  exact ((hb U V).smul (hw V)).smul (hv U)

end ExteriorCoordinatesReal

end TiltedIsing.Impl.RG

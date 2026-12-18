-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Even
public import Mathlib.Analysis.Complex.Basic
import TiltedIsing.Impl.Grassmann.Relabel
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Extracting a multilinear source moment from scalar source circles -/

public section

open Classical TiltedIsing.Impl.Grassmann
open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.RG

/-- A real sign embedded in the coefficient ring for source polarization. -/
@[expose] def referenceLatticeSourceSign {A : Type*} [Ring A] (b : Bool) : A :=
  if b then 1 else -1

private theorem referenceLatticeSourceSign_mul_self {A : Type*} [Ring A] (b : Bool) :
    (referenceLatticeSourceSign b : A) * referenceLatticeSourceSign b = 1 := by
  cases b <;> simp [referenceLatticeSourceSign]

private theorem sum_signed_maps {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → Fin m) :
    (∑ ε : Fin m → Bool,
      (∏ i, (referenceLatticeSourceSign (ε i) : A)) * ∏ j, referenceLatticeSourceSign (ε (f j))) =
      if Function.Bijective f then (2 : A) ^ m else 0 := by
  split_ifs with hf
  · let e := Equiv.ofBijective f hf
    have h (ε : Fin m → Bool) : (∏ j, (referenceLatticeSourceSign (ε (f j)) : A)) = ∏ i, referenceLatticeSourceSign (ε i) :=
      Equiv.prod_comp e (fun i => referenceLatticeSourceSign (ε i))
    simp only [h, ← Finset.prod_mul_distrib, referenceLatticeSourceSign_mul_self, Finset.prod_const_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [Fintype.card_fun, Nat.cast_pow]
  · have hsurj : ¬ Function.Surjective f := fun h =>
      hf ⟨Finite.injective_iff_surjective.mpr h, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp hsurj
    let n (i : Fin m) := Fintype.card {j // f j = i}
    have hn : n i = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun j => hi ⟨j.val, j.property⟩⟩
    have h (ε : Fin m → Bool) :
        (∏ i, (referenceLatticeSourceSign (ε i) : A)) * (∏ j, referenceLatticeSourceSign (ε (f j))) =
          ∏ i, (referenceLatticeSourceSign (ε i) : A) ^ (n i + 1) := by
      rw [← Fintype.prod_fiberwise' f (fun i => (referenceLatticeSourceSign (ε i) : A)), ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      simp [n, pow_succ, mul_comm]
    simp_rw [h]
    calc
      _ = ∏ j, ∑ b : Bool, (referenceLatticeSourceSign b : A) ^ (n j + 1) :=
        (Fintype.prod_sum (fun j (b : Bool) => (referenceLatticeSourceSign b : A) ^ (n j + 1))).symm
      _ = 0 := by
        apply Finset.prod_eq_zero (i := i) (Finset.mem_univ _)
        simp [hn, Fintype.sum_bool, referenceLatticeSourceSign]

/-- Averaging signed diagonal powers gives the product of all the source
insertions with exactly the exponential factorial and sign-count factors. -/
theorem referenceLattice_signedSourcePower_sum
    {A : Type*} [CommRing A] {m : ℕ} (X : Fin m → A) :
    (∑ ε : Fin m → Bool, (∏ i, (referenceLatticeSourceSign (ε i) : A)) *
      (∑ i, referenceLatticeSourceSign (ε i) * X i) ^ m) =
      (2 : A) ^ m * (m.factorial : A) * ∏ i, X i := by
  simp_rw [Fintype.sum_pow, Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_signed_maps, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  let e : Equiv.Perm (Fin m) ≃ {f : Fin m → Fin m // f ∈ Finset.univ.filter Function.Bijective} :=
    { toFun := fun σ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩⟩
      invFun := fun f => Equiv.ofBijective f.val (Finset.mem_filter.mp f.property).2
      left_inv := fun σ => Equiv.ext fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Finset.sum_subtype (p := fun f => f ∈ Finset.univ.filter Function.Bijective)
    (Finset.univ.filter Function.Bijective) (fun _ => Iff.rfl)]
  calc
    (∑ f : {f : Fin m → Fin m // f ∈ Finset.univ.filter Function.Bijective},
        (2 : A) ^ m * ∏ i, X (f.val i)) =
        ∑ σ : Equiv.Perm (Fin m), (2 : A) ^ m * ∏ i, X i := by
      apply Fintype.sum_equiv e.symm
      intro f
      congr 1
      exact Equiv.prod_comp (e.symm f) X
    _ = _ := by
      simp [Fintype.card_perm, nsmul_eq_mul]
      <;> ring

private theorem diagonal_sourceMoment_norm_le
    {n : ℕ} (E : Algebra n →ₗ[ℂ] ℂ) (Y : Algebra n)
    (hY : GrassmannEven Y) (hY₀ : grassmannScalarPart n Y = 0)
    (m : ℕ) (M : ℝ)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖E (IsNilpotent.exp (z • Y))‖ ≤ M) :
    ‖E (Y ^ m)‖ ≤ (m.factorial : ℝ) * M := by
  let d := (grassmannEvenPositiveSupports n).card + 1 + m + 1
  have hm : m < d := by dsimp [d]; omega
  have hnil : Y ^ d = 0 := pow_eq_zero_of_le (by dsimp [d]; omega)
    (grassmannEven_zeroScalar_pow Y hY hY₀)
  let f : ℂ → ℂ := fun z => E (IsNilpotent.exp (z • Y))
  let a (j : ℕ) := (j.factorial : ℂ)⁻¹ * E (Y ^ j)
  have hf : f = fun z => ∑ j ∈ Finset.range d, a j * z ^ j := by
    funext z
    unfold f
    rw [isNilpotent_exp_eq_finiteExp _ (by rw [smul_pow, hnil, smul_zero])]
    simp only [finiteExp, map_sum, smul_pow, map_smul, smul_eq_mul, a]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hderiv : iteratedDeriv m f 0 = E (Y ^ m) := by
    rw [hf, iteratedDeriv_fun_sum (fun j _ => by fun_prop), Finset.sum_eq_single m]
    · rw [iteratedDeriv_const_mul_field (a m) (fun z : ℂ => z ^ m),
        iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
      change (m.factorial : ℂ)⁻¹ * E (Y ^ m) * (m.factorial : ℂ) = E (Y ^ m)
      have hmF : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      field_simp
    · intro j _ hj
      rw [iteratedDeriv_const_mul_field (a j) (fun z : ℂ => z ^ j),
        iteratedDeriv_fun_pow_zero, ite_eq_right (Ne.symm hj)]
      simp
    · simp [hm]
  have hdiff : Differentiable ℂ f := by rw [hf]; fun_prop
  rw [← hderiv]
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) m
    (show 0 < (1 : ℝ) by norm_num) hdiff.diffContOnCl
    (fun z hz => hbound z (by simpa [Metric.mem_sphere, dist_eq_norm] using hz))
  simpa using h

/-- Bounds on the signed scalar source circles control the moment with one
insertion of each source. The constant is independent of the number of sources
and of the rank of the finite Grassmann algebra. -/
theorem referenceLatticeHigherSourceMoment_norm_le_of_sourceCircles
    {n m : ℕ} (E : Algebra n →ₗ[ℂ] ℂ) (X : Fin m → Algebra.even n)
    (hX₀ : ∀ i, grassmannScalarPart n (X i : Algebra n) = 0) (M : ℝ)
    (hbound : ∀ (ε : Fin m → Bool) (z : ℂ), ‖z‖ = 1 →
      ‖E (IsNilpotent.exp (z • ∑ i, (referenceLatticeSourceSign (ε i) : ℂ) •
        (X i : Algebra n)))‖ ≤ M) :
    ‖E (∏ i, X i : Algebra.even n)‖ ≤ M := by
  let A := Algebra.even n
  let F : A →ₗ[ℂ] ℂ := E.comp (Algebra.even n).val.toLinearMap
  let s (ε : Fin m → Bool) : ℂ := ∏ i, referenceLatticeSourceSign (ε i)
  let Y (ε : Fin m → Bool) : A := ∑ i, (referenceLatticeSourceSign (ε i) : ℂ) • X i
  have hY (ε : Fin m → Bool) : ((Y ε : A) : Algebra n) =
      ∑ i, (referenceLatticeSourceSign (ε i) : ℂ) • (X i : Algebra n) := by
    simp [Y]
  have hnorm (ε : Fin m → Bool) : ‖F (Y ε ^ m)‖ ≤ (m.factorial : ℝ) * M := by
    change ‖E (((Y ε : A) : Algebra n) ^ m)‖ ≤ _
    apply diagonal_sourceMoment_norm_le E _ (Y ε).property
    · rw [hY]
      simp [hX₀]
    · intro z hz
      rw [hY]
      exact hbound ε z hz
  have hsign (b : Bool) :
      (referenceLatticeSourceSign b : A) =
        algebraMap ℂ A (referenceLatticeSourceSign b : ℂ) := by
    cases b <;> simp [referenceLatticeSourceSign]
  have hprod (ε : Fin m → Bool) : (∏ i, (referenceLatticeSourceSign (ε i) : A)) =
      algebraMap ℂ A (s ε) := by
    dsimp only [s]
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ => hsign (ε i))
  have hp (ε : Fin m → Bool) : (∑ i, (referenceLatticeSourceSign (ε i) : A) * X i) = Y ε := by
    simp only [hsign, ← Algebra.smul_def, Y]
  have hc : (2 : A) ^ m * (m.factorial : A) =
      algebraMap ℂ A ((2 : ℂ) ^ m * (m.factorial : ℂ)) := by
    have htwo : algebraMap ℂ A (2 : ℂ) = (2 : A) := calc
      _ = algebraMap ℂ A (1 + 1) := congrArg (algebraMap ℂ A) one_add_one_eq_two.symm
      _ = 1 + 1 := by simp only [map_add, map_one]
      _ = _ := one_add_one_eq_two
    rw [map_mul, map_pow, htwo, map_natCast]
  have hid := referenceLattice_signedSourcePower_sum X
  simp only [hprod, hp, hc] at hid
  have hmap (a : ℂ) (y : A) : F (algebraMap ℂ A a * y) = a * F y := by
    calc
      _ = F (a • y) := congrArg F (Algebra.smul_def a y).symm
      _ = _ := by rw [map_smul, smul_eq_mul]
  have hread := congrArg F hid
  simp only [map_sum, hmap] at hread
  have hs (ε : Fin m → Bool) : ‖s ε‖ = 1 := by
    dsimp only [s]
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro i _
    cases ε i <;> simp [referenceLatticeSourceSign]
  have hM : ‖∑ ε : Fin m → Bool, s ε * F (Y ε ^ m)‖ ≤
      (2 : ℝ) ^ m * (m.factorial : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ε : Fin m → Bool, (m.factorial : ℝ) * M := by
        apply Finset.sum_le_sum
        intro ε _
        simpa only [norm_mul, hs ε, one_mul] using hnorm ε
      _ = _ := by simp [Fintype.card_fun, Nat.cast_pow, nsmul_eq_mul, mul_assoc]
  rw [hread, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat] at hM
  apply (mul_le_mul_iff_of_pos_left (show 0 < (2 : ℝ) ^ m * (m.factorial : ℝ) by positivity)).mp
  exact hM

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeConjugateExterior
public import TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import TiltedIsing.Impl.Reference.GMT17NativeHorizontalStep
import all TiltedIsing.Impl.Reference.GMT17NativeHorizontalWick
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import Mathlib.Tactic

/-! # Conjugation in the two-block Fourier exterior algebra -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT17Native

/-- Conjugate the complex coefficients in the real Fourier generator basis. -/
noncomputable def packet7C3ConjugateGen (m : ℕ) : Gen m →ₛₗ[starRingEnd ℂ] Gen m where
  toFun x i := star (x i)
  map_add' x y := funext fun i => star_add (x i) (y i)
  map_smul' a x := by
    funext i
    change star (a * x i) = star a * star (x i)
    exact map_mul (starRingEnd ℂ) _ _

/-- Coefficient conjugation in the ordered exterior basis. -/
@[expose] noncomputable def packet7C3ConjugateAlg (m : ℕ) : Alg m →+* Alg m :=
  conjugateExterior (packet7C3ConjugateGen m)

private theorem conjugateGen_single {m : ℕ} (i : Fin (4*m)) :
    packet7C3ConjugateGen m (Pi.single i 1) = Pi.single i 1 := by
  classical
  funext j
  change star ((Pi.single i 1 : Gen m) j) = (Pi.single i 1 : Gen m) j
  by_cases h : j = i <;> simp [Pi.single_apply, h]

theorem packet7C3ConjugateAlg_gen {m : ℕ} (i : Fin (4*m)) :
    packet7C3ConjugateAlg m (gen i) = gen i := by
  rw [packet7C3ConjugateAlg, gen, conjugateExterior_ι, conjugateGen_single]

theorem packet7C3ConjugateAlg_smul {m : ℕ} (a : ℂ) (V : Alg m) :
    packet7C3ConjugateAlg m (a • V) = star a • packet7C3ConjugateAlg m V :=
  conjugateExterior_smul _ _ _

private theorem conjugateAlg_basis {m : ℕ} (S : Finset (Fin (4*m))) :
    packet7C3ConjugateAlg m (basis m S) = basis m S := by
  rw [packet7C3ConjugateAlg, basis_eq_ιMulti_self, conjugateExterior_ιMulti]
  congr 1
  funext i
  exact conjugateGen_single _

theorem packet7C3ConjugateAlg_coord {m : ℕ} (S : Finset (Fin (4*m))) (V : Alg m) :
    (basis m).coord S (packet7C3ConjugateAlg m V) = star ((basis m).coord S V) := by
  conv_lhs => rw [← (basis m).sum_repr V]
  simp only [map_sum, packet7C3ConjugateAlg_smul, conjugateAlg_basis, map_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp

theorem packet7C3ConjugateAlg_partialWick {m : ℕ} (C : Fin m → ℂ) (V : Alg m) :
    packet7C3ConjugateAlg m (partialWick C V) =
      partialWick (fun i => star (C i)) (packet7C3ConjugateAlg m V) := by
  rw [← (basis m).sum_repr V]
  simp only [map_sum, map_smul, packet7C3ConjugateAlg_smul, conjugateAlg_basis]
  apply Finset.sum_congr rfl
  intro S _
  unfold partialWick
  simp only [Module.Basis.constr_basis]
  split_ifs <;> simp [packet7C3ConjugateAlg_smul, conjugateAlg_basis]

theorem packet7C3ConjugateAlg_substitute {m : ℕ} (V : Alg m) :
    packet7C3ConjugateAlg m (substitute V) = substitute (packet7C3ConjugateAlg m V) := by
  unfold packet7C3ConjugateAlg substitute
  symm
  apply conjugateExterior_commute_of_generators
  intro x
  change (shiftGen ∘ₛₗ packet7C3ConjugateGen m) x = (packet7C3ConjugateGen m ∘ₛₗ shiftGen) x
  apply LinearMap.congr_fun
  apply (Pi.basisFun ℂ (Fin (4*m))).ext
  intro i
  simp only [LinearMap.comp_apply, Pi.basisFun_apply, conjugateGen_single]
  rw [single_eq_basisFun, shiftGen, Module.Basis.constr_basis]
  split_ifs <;> simp [map_add, conjugateGen_single]

theorem packet7C3ConjugateAlg_expTrunc {m : ℕ} (V : Alg m) :
    packet7C3ConjugateAlg m (expTrunc V) = expTrunc (packet7C3ConjugateAlg m V) :=
  conjugateExterior_expTrunc _ _

theorem packet7C3ConjugateAlg_logNormalized {m : ℕ} (V : Alg m) :
    packet7C3ConjugateAlg m (logNormalized V) = logNormalized (packet7C3ConjugateAlg m V) :=
  conjugateExterior_logNormalized _ _

theorem packet7C3ConjugateAlg_rescaleEven {m : ℕ} (z : ℂ) (V : Alg m) :
    packet7C3ConjugateAlg m (rescaleEven z V) =
      rescaleEven (star z) (packet7C3ConjugateAlg m V) :=
  conjugateExterior_rescaleEven _ _ _

end TiltedIsing.Impl.Reference

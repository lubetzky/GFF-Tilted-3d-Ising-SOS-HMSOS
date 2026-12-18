-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.ExpAdd
import Mathlib.Tactic

/-!
# Relabelling of the Grassmann generators and invariance of the Berezin integral

Packet. A bijection `σ : Fin n ≃ Fin m` of the index types of the black and white
generators acts simultaneously on both colours; this is the algebra homomorphism `relabel σ`
induced on the exterior algebra by a permutation of the coordinates of the generator space.
The Berezin integral is invariant (`berezin_relabel`): the permutation of the `2n` generators
induced on the top form is `σ ⊔ σ`, whose sign is `sign σ * sign σ = 1`. This is the sign
bookkeeping of the pair convention (the top form is `∏ ψ_{b_i} ψ_{w_i}`, a product
of even elements).
-/

@[expose] public section

namespace TiltedIsing.Impl.Grassmann

/-- The coordinates of the `2n` generators as black ⊕ white. -/
def colorSumEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

theorem colorSumEquiv_inl (n : ℕ) (i : Fin n) :
    colorSumEquiv n (Sum.inl i) = i.castLE (by omega) := by
  apply Fin.ext
  simp [colorSumEquiv]

theorem colorSumEquiv_inr (n : ℕ) (j : Fin n) :
    colorSumEquiv n (Sum.inr j) = ⟨n + j.val, by omega⟩ := by
  apply Fin.ext
  simp [colorSumEquiv]
  omega

/-- The simultaneous relabelling of both colours as a bijection of generator coordinates. -/
def relabelPerm {n m : ℕ} (σ : Fin n ≃ Fin m) : Fin (2 * n) ≃ Fin (2 * m) :=
  (colorSumEquiv n).symm.trans ((Equiv.sumCongr σ σ).trans (colorSumEquiv m))

theorem relabelPerm_black {n m : ℕ} (σ : Fin n ≃ Fin m) (i : Fin n) :
    relabelPerm σ (i.castLE (by omega)) = (σ i).castLE (by omega) := by
  have h1 : (colorSumEquiv n).symm (i.castLE (by omega)) = Sum.inl i := by
    rw [Equiv.symm_apply_eq, colorSumEquiv_inl]
  simp [relabelPerm, h1, colorSumEquiv_inl]

theorem relabelPerm_white {n m : ℕ} (σ : Fin n ≃ Fin m) (j : Fin n) :
    relabelPerm σ ⟨n + j.val, by omega⟩ = ⟨m + (σ j).val, by omega⟩ := by
  have h1 : (colorSumEquiv n).symm ⟨n + j.val, by omega⟩ = Sum.inr j := by
    rw [Equiv.symm_apply_eq, colorSumEquiv_inr]
  simp [relabelPerm, h1, colorSumEquiv_inr]

/-- The linear map on generator spaces moving the coordinate `a` to the coordinate
`relabelPerm σ a`. -/
noncomputable def relabelGen {n m : ℕ} (σ : Fin n ≃ Fin m) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
  (LinearEquiv.funCongrLeft ℂ ℂ (relabelPerm σ).symm).toLinearMap

theorem relabelGen_apply {n m : ℕ} (σ : Fin n ≃ Fin m) (x : GeneratorSpace n)
    (k : Fin (2 * m)) : relabelGen σ x k = x ((relabelPerm σ).symm k) := rfl

theorem relabelGen_single {n m : ℕ} (σ : Fin n ≃ Fin m) (a : Fin (2 * n)) :
    relabelGen σ (Pi.single a 1) = Pi.single (relabelPerm σ a) 1 := by
  funext k
  rw [relabelGen_apply]
  by_cases h : k = relabelPerm σ a
  · subst h
    simp
  · have h' : (relabelPerm σ).symm k ≠ a := by
      intro h2
      apply h
      rw [← h2]
      simp
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h]

/-- The algebra homomorphism induced by a simultaneous relabelling of both colours. -/
noncomputable def relabel {n m : ℕ} (σ : Fin n ≃ Fin m) : Algebra n →ₐ[ℂ] Algebra m :=
  ExteriorAlgebra.map (relabelGen σ)

theorem relabel_psiB {n m : ℕ} (σ : Fin n ≃ Fin m) (i : Fin n) :
    relabel σ (psiB i) = psiB (σ i) := by
  unfold relabel psiB
  rw [ExteriorAlgebra.map_apply_ι, relabelGen_single, relabelPerm_black]

theorem relabel_psiW {n m : ℕ} (σ : Fin n ≃ Fin m) (j : Fin n) :
    relabel σ (psiW j) = psiW (σ j) := by
  unfold relabel psiW
  rw [ExteriorAlgebra.map_apply_ι, relabelGen_single, relabelPerm_white]

theorem relabel_pair {n m : ℕ} (σ : Fin n ≃ Fin m) (i j : Fin n) :
    relabel σ (pair i j) = pair (σ i) (σ j) := by
  unfold pair
  rw [map_mul, relabel_psiB, relabel_psiW]

/-- The sign of the coordinate permutation induced by a simultaneous relabelling is `1`. -/
theorem relabelPerm_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (relabelPerm σ) = 1 := by
  have h : relabelPerm σ = (colorSumEquiv n).permCongr (Equiv.sumCongr σ σ) := by
    ext k
    rfl
  rw [h, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;> decide

/-- Berezin integral of a relabelled top-degree wedge, same index type. -/
theorem berezin_relabel_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Algebra n) :
    berezin n (relabel σ x) = berezin n x := by
  have hspan := ExteriorAlgebra.ιMulti_span (R := ℂ) (M := GeneratorSpace n)
  have key : (berezin n).comp (relabel σ).toLinearMap = berezin n := by
    apply LinearMap.ext_on_range hspan
    rintro ⟨k, v⟩
    change berezin n (relabel σ (ExteriorAlgebra.ιMulti ℂ k v)) =
      berezin n (ExteriorAlgebra.ιMulti ℂ k v)
    unfold relabel
    rw [ExteriorAlgebra.map_apply_ιMulti]
    by_cases hk : k = 2 * n
    · subst hk
      simp only [berezin, LinearMap.smul_apply, topCoefficient_ιMulti, smul_eq_mul]
      congr 1
      have hmat : Matrix.of (fun i => (relabelGen σ ∘ v) i) =
          (Matrix.of v).submatrix id (relabelPerm σ).symm := by
        ext i k
        rfl
      change Matrix.det (Matrix.of (fun i => (relabelGen σ ∘ v) i)) = Matrix.det (Matrix.of v)
      rw [hmat, Matrix.det_permute', Equiv.Perm.sign_symm, relabelPerm_sign]
      simp
    · rw [berezin_ιMulti_eq_zero _ hk, berezin_ιMulti_eq_zero _ hk]
  exact LinearMap.congr_fun key x

/-- The Berezin integral is invariant under a simultaneous relabelling of the black and white
generators by a bijection `σ : Fin n ≃ Fin m` of the index types. -/
theorem berezin_relabel {n m : ℕ} (σ : Fin n ≃ Fin m) (x : Algebra n) :
    berezin m (relabel σ x) = berezin n x := by
  have hnm : n = m := by simpa using Fintype.card_congr σ
  subst hnm
  exact berezin_relabel_perm σ x

/-- The relabelling commutes with the finite exponential series. -/
theorem relabel_finiteExp {n m : ℕ} (σ : Fin n ≃ Fin m) (d : ℕ) (x : Algebra n) :
    relabel σ (finiteExp d x) = finiteExp d (relabel σ x) := by
  unfold finiteExp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, map_pow]

/-- The nilpotent exponential agrees with every finite exponential series past the nilpotency
degree. -/
theorem isNilpotent_exp_eq_finiteExp {n : ℕ} (V : Algebra n) {d : ℕ} (h : V ^ d = 0) :
    IsNilpotent.exp V = finiteExp d V := by
  rw [IsNilpotent.exp_eq_sum h]
  unfold finiteExp
  apply Finset.sum_congr rfl
  intro k _
  have := grassmann_rat_smul ((k.factorial : ℚ)⁻¹) (V ^ k)
  push_cast at this
  exact this.symm

end TiltedIsing.Impl.Grassmann

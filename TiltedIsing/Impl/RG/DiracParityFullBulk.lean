-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityFullQuartic
import Mathlib.Tactic

/-! # Removing the box cutoff for the full source kernels

Ordered external positions are imposed on the actual
external coordinate of the full shifted-quartic cumulant. The bulk
kernel is its anchored spatial sum; reflection parity is a theorem.
-/

public section
open Classical Filter
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Physical vertex of a coordinate generator, for both field colors.
-/
@[expose] def diracFullExternalOwner {V : Type*} {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) : Fin (2 * n) → V :=
  fun j => if h : j.val < n then (E.symm ⟨j.val, h⟩).1
    else (E.symm ⟨j.val - n, by omega⟩).1

/-- The actual ordered-external-position constraint on a full quartic
coefficient. Coordinates not in the extracted monomial are unrestricted.
-/
@[expose] noncomputable def diracFullExternalIndicator
    {V : Type*} {n : ℕ} (E : (V × Fin 2) ≃ Fin n)
    (S : Finset (Fin (2 * n))) (u : Fin (2 * n) → ℤ × ℤ)
    (x : V → ℤ × ℤ) : ℂ :=
  if ∀ j ∈ S, x (diracFullExternalOwner E j) = u j then 1 else 0

/-- The full source's anchored, externally constrained Taylor coefficient.
The insertion in its actual cumulant is the entire `Q(ψ+ξ)` at each vertex.
-/
@[expose] noncomputable def diracFullKernelCoefficient
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (g : Fin 2 → ℤ × ℤ → ℂ)
    (S : Finset (Fin (2 * n))) (u : Fin (2 * n) → ℤ × ℤ)
    (x : V → ℤ × ℤ) : ℂ :=
  diracFullExternalIndicator E S u x * diracFullQuarticCoefficient E g S x

/-- Absolute convergence of every full source kernel, with its actual
external-position constraint retained.
-/
theorem diracFullKernelCoefficient_summable
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (S : Finset (Fin (2 * n))) (u : Fin (2 * n) → ℤ × ℤ) :
    Summable (fun x : DiracOccurrencePositions root =>
      ‖diracFullKernelCoefficient E g S u x.val‖) := by
  apply (diracFullQuarticCoefficient_summable root E g hg S).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro x
  unfold diracFullKernelCoefficient diracFullExternalIndicator
  split_ifs <;> simp

/-- The bulk coefficient is the actual anchored sum of the full cumulant.
-/
@[expose] noncomputable def diracFullBulkKernel
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n) (g : Fin 2 → ℤ × ℤ → ℂ)
    (S : Finset (Fin (2 * n))) (u : Fin (2 * n) → ℤ × ℤ) : ℂ :=
  ∑' x : DiracOccurrencePositions root, diracFullKernelCoefficient E g S u x.val

/-- The actual finite boxes converge to the full source bulk kernel.
This applies after summing all integrated/external choices in each vertex.
-/
theorem diracFullBulkKernel_box_limit
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (S : Finset (Fin (2 * n))) (u : Fin (2 * n) → ℤ × ℤ) :
    Tendsto (fun N : ℕ => ∑' x : DiracOccurrencePositions root,
      diracOccurrenceBoxCutoff root N x * diracFullKernelCoefficient E g S u x.val)
      atTop (nhds (diracFullBulkKernel root E g S u)) := by
  apply tendsto_tsum_of_dominated_convergence
    (diracFullKernelCoefficient_summable root E g hg S u)
  · intro x
    let B := ∑ v, ((x.val v).1.natAbs + (x.val v).2.natAbs)
    have he : ∀ᶠ N : ℕ in atTop, diracOccurrenceBoxCutoff root N x = 1 := by
      filter_upwards [eventually_ge_atTop B] with N hN
      apply if_pos
      intro v
      have hv := Finset.single_le_sum
        (f := fun v => (x.val v).1.natAbs + (x.val v).2.natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      change (x.val v).1.natAbs + (x.val v).2.natAbs ≤ B at hv
      omega
    apply Tendsto.congr' (f₁ := fun _ : ℕ => diracFullKernelCoefficient E g S u x.val)
      (he.mono (fun N hN => by rw [hN, one_mul])) tendsto_const_nhds
  · apply Eventually.of_forall
    intro N x
    unfold diracOccurrenceBoxCutoff
    split_ifs <;> simp

/-- Reflection acts on the actual full constrained coefficient by the
number of extracted external fields, including at coincident positions.
-/
theorem diracFullKernelCoefficient_reflection
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hodd : ∀ flavor z, g flavor (-z) = -g flavor z)
    (m : ℕ) (S : Finset (Fin (2 * n))) (hS : S.card = 2 * m)
    (u : Fin (2 * n) → ℤ × ℤ) (x : V → ℤ × ℤ) :
    diracFullKernelCoefficient E g S (-u) (-x) =
      (-1 : ℂ) ^ m * diracFullKernelCoefficient E g S u x := by
  have hi : diracFullExternalIndicator E S (-u) (-x) =
      diracFullExternalIndicator E S u x := by
    simp only [diracFullExternalIndicator, Pi.neg_apply, neg_inj]
  unfold diracFullKernelCoefficient
  rw [hi, diracFullQuarticCoefficient_reflection E g hodd m S hS]
  ring

/-- Reflection invariance passes to the full actual bulk kernels.
-/
theorem diracFullBulkKernel_reflection
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hodd : ∀ flavor z, g flavor (-z) = -g flavor z)
    (m : ℕ) (S : Finset (Fin (2 * n))) (hS : S.card = 2 * m)
    (u : Fin (2 * n) → ℤ × ℤ) :
    diracFullBulkKernel root E g S (-u) =
      (-1 : ℂ) ^ m * diracFullBulkKernel root E g S u := by
  unfold diracFullBulkKernel
  rw [← (diracOccurrenceReflection root).tsum_eq
    (fun x => diracFullKernelCoefficient E g S (-u) x.val)]
  have h (x : DiracOccurrencePositions root) :
      diracFullKernelCoefficient E g S (-u) (diracOccurrenceReflection root x).val =
        (-1 : ℂ) ^ m * diracFullKernelCoefficient E g S u x.val :=
    diracFullKernelCoefficient_reflection E g hodd m S hS u x.val
  simp_rw [h]
  exact tsum_mul_left

end TiltedIsing.Impl.RG

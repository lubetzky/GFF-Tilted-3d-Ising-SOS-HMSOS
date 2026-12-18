-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepMajorant
import Mathlib.Tactic

/-!
# Conservation laws of actual signed selected contractions

 A nonzero cumulant has an
actual perfect matching of its contracted occurrences. Consequently
any additive label charge canceled by each nonzero covariance is
conserved by the kernel contraction. This applies both to color charge
and to Fermi momentum; derivative labels are unrestricted.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Complete even words `a`, covariance `C`, and its
nonzero actual cumulant `h` imply a permutation pairing with nonzero
covariance at every contracted pair. No norm or conservation conclusion
is a hypothesis. -/
theorem jetKernelOneStep_cumulant_nonzero_matching
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin q) (Fin q) ℂ) (h : renormalizedVertexCumulant a C ≠ 0) :
    ∃ π : Equiv.Perm (Fin q), ∀ i, C i (π i) ≠ 0 := by
  have hr : gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex C ≠ 0 := by
    intro hz
    apply h
    unfold renormalizedVertexCumulant
    rw [a.physical_cumulant id id (renormalizedExternalVectors n) C heven]
    change (monomialBasis n).coord (renormalizedExternalMonomial n)
      ((a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex
        (C.submatrix id id)) • _) = 0
    rw [Matrix.submatrix_id_id, hz, mul_zero, zero_smul, map_zero]
  unfold gaussianReplicaConnectedMoment at hr
  obtain ⟨P, _, hP⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  have hd : (gaussianReplicaMatrix P a.blackVertex a.whiteVertex C).det ≠ 0 := by
    intro hz
    apply hP
    rw [hz, smul_zero]
  rw [Matrix.det_apply] at hd
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨π⁻¹, fun i hi => ?_⟩
  have hp : ∏ j, gaussianReplicaMatrix P a.blackVertex a.whiteVertex C (π j) j ≠ 0 := by
    intro hz
    apply hπ
    rw [hz, smul_zero]
  have hj := (Finset.prod_ne_zero_iff.mp hp) (π⁻¹ i) (Finset.mem_univ _)
  apply hj
  change C i (π.symm i) = 0 at hi
  change gaussianReplicaMatrix P a.blackVertex a.whiteVertex C
    (π (π.symm i)) (π.symm i) = 0
  rw [π.apply_symm_apply]
  unfold gaussianReplicaMatrix
  split_ifs
  · exact hi
  · rfl

/-- The occurrence partition preserves every additive sum, with no
multiplicity from input ordering. -/
theorem jetKernelOneStep_sum_occurrences
    {D : Type*} [AddCommMonoid D] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (f : Fin N → D) :
    (∑ i, ∑ j : Fin (a.words i).length, f ((a.words i).get j)) = ∑ j, f j := by
  have hs (l : List (Fin N)) :
      (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
    rfl
  have h := (a.partition.map f).sum_eq
  simpa only [List.map_flatten, List.sum_flatten, List.map_map,
    Fin.sort_univ, ← List.ofFn_eq_map, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, hs] using h

/-- The covariance cancels the additive `charge` at
every nonzero pairing; a nonzero cumulant therefore has zero total
contracted charge. This holds for every abstract additive charge group. -/
theorem jetKernelOneStep_cumulant_charge
    {L D : Type*} [AddCommGroup D] {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : L → L → ℂ) (charge : L → D)
    (hg : ∀ l m, g l m ≠ 0 → charge l + charge m = 0)
    (r c : Fin q → L)
    (h : renormalizedVertexCumulant a (fun i j => g (r i) (c j)) ≠ 0) :
    (∑ i, charge (r i)) + (∑ j, charge (c j)) = 0 := by
  obtain ⟨π, hπ⟩ := jetKernelOneStep_cumulant_nonzero_matching a heven _ h
  calc
    _ = (∑ i, charge (r i)) + ∑ i, charge (c (π i)) := by
      rw [Equiv.sum_comp π (fun j => charge (c j))]
    _ = ∑ i, (charge (r i) + charge (c (π i))) := Finset.sum_add_distrib.symm
    _ = 0 := Finset.sum_eq_zero (fun i _ => hg _ _ (hπ i))

/-- A selected signed contraction preserves every additive label charge.

Complete even inputs conserve `charge` by `hK`, and
nonzero covariance pairs cancel it by `hg`. The conclusion is exact
vanishing in every nonconserving external sector, before norms or
absolute values. Neither convergence nor output conservation is assumed.
Color charge and Fermi momentum are two instances of the same argument. -/
theorem jetKernelOneStepContraction_charge_support
    {L X D : Type*} [AddCommGroup D] {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ) (charge : L → D)
    (hg : ∀ l m, g l m ≠ 0 → charge l.1 + charge m.1 = 0)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hK : ∀ i α x, K i α x ≠ 0 → ∑ j, charge (α j) = 0)
    (α : Fin n → L) (x : Fin n → X) (hα : ∑ j, charge (α j) ≠ 0) :
    jetKernelOneStepContraction a g K α x = 0 := by
  unfold jetKernelOneStepContraction
  trans ∑' _z : Fin (q + q) → L × X, (0 : ℂ)
  swap
  · simp
  apply tsum_congr
  intro z
  by_contra hn
  obtain ⟨hp, hc⟩ := mul_ne_zero_iff.mp hn
  have hinput (i : Fin s) :
      ∑ j : Fin (a.words i).length,
        charge ((jetKernelOneStepOccurrences z α x ((a.words i).get j)).1) = 0 := by
    apply hK i _ _
    exact (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
  have hall : ∑ j : Fin (q + q + n),
      charge ((jetKernelOneStepOccurrences z α x j).1) = 0 := by
    rw [← jetKernelOneStep_sum_occurrences a]
    exact Finset.sum_eq_zero (fun i _ => hinput i)
  have hcontract := jetKernelOneStep_cumulant_charge a heven g (fun y => charge y.1)
    hg (fun i => z (Fin.castAdd q i)) (fun j => z (Fin.natAdd q j)) hc
  simp only [jetKernelOneStepOccurrences, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right] at hall
  apply hα
  rw [hcontract, zero_add] at hall
  exact hall

end TiltedIsing.Impl.RG

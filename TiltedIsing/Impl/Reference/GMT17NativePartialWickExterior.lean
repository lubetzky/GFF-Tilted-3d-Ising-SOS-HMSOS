-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeWickExterior
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Exterior realization of the finite native partial Wick map

At a basis word, all external generators precede the internal ones.
The change of form fixes those external spectators and its projection
takes the ordered Wick moment of the internal word. This identifies the
basis formula of (6.51) with the natural exterior contraction map. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- The matrix of the internal pairing, zero on every external generator. -/
noncomputable def internalPairing (n : ℕ) (C : Leg → Leg → ℂ) :
    LinearMap.BilinForm ℂ (Gen (pairCount n)) :=
  Matrix.toBilin' (Matrix.of fun i j =>
    if InPhiBlock i ∨ InPhiBlock j then 0 else C (internalLeg n i) (internalLeg n j))

theorem internalPairing_single (n : ℕ) (C : Leg → Leg → ℂ)
    (i j : Fin (4 * pairCount n)) :
    internalPairing n C (Pi.single i 1) (Pi.single j 1) =
      if InPhiBlock i ∨ InPhiBlock j then 0 else C (internalLeg n i) (internalLeg n j) := by
  rw [internalPairing, Matrix.toBilin'_single, Matrix.of_apply]

theorem internalPairing_alternating_of_skew (n : ℕ) (C : Leg → Leg → ℂ)
    (hC : ∀ a b, C b a = -C a b) (x : Gen (pairCount n)) :
    internalPairing n C x x = 0 := by
  let B := internalPairing n C
  let b := Pi.basisFun ℂ (Fin (4 * pairCount n))
  have hB : LinearMap.BilinForm.flipHom B = -B := by
    refine b.ext fun i => b.ext fun j => ?_
    change B (b j) (b i) = -(B (b i) (b j))
    simp only [B, b, Pi.basisFun_apply, internalPairing_single]
    by_cases h : InPhiBlock i ∨ InPhiBlock j
    · rw [ite_eq_left h, ite_eq_left (Or.comm.mp h), neg_zero]
    · rw [ite_eq_right h, ite_eq_right (fun hj => h (Or.comm.mp hj)), hC]
  have hh : B x x = - B x x := by
    calc
      _ = LinearMap.BilinForm.flipHom B x x := (LinearMap.BilinForm.flip_apply B x x).symm
      _ = _ := by rw [hB, LinearMap.neg_apply, LinearMap.neg_apply]
  change B x x = 0
  linear_combination hh / 2

/-- The projection from both blocks to their external subalgebra. -/
@[expose] noncomputable def dropInternal (n : ℕ) : Alg (pairCount n) →ₐ[ℂ] Alg (pairCount n) :=
  torus fun i => if InPhiBlock i then 1 else 0

private theorem dropInternal_gen_of_internal (n : ℕ) {i : Fin (4 * pairCount n)}
    (hi : ¬ InPhiBlock i) : dropInternal n (gen i) = 0 := by
  rw [dropInternal, torus_gen, ite_eq_right hi, zero_smul]

private theorem dropInternal_basis_of_external (n : ℕ)
    (S : Finset (Fin (4 * pairCount n))) (hS : ∀ i ∈ S, InPhiBlock i) :
    dropInternal n (basis (pairCount n) S) = basis (pairCount n) S := by
  rw [dropInternal, torus_basis, Finset.prod_eq_one fun i hi => ite_eq_left (hS i hi), one_smul]

private theorem internalPairing_single_of_external (n : ℕ) (C : Leg → Leg → ℂ)
    {i : Fin (4 * pairCount n)} (hi : InPhiBlock i) :
    internalPairing n C (Pi.single i 1 : Gen (pairCount n)) = 0 := by
  refine (Pi.basisFun ℂ (Fin (4 * pairCount n))).ext fun j => ?_
  simp only [Pi.basisFun_apply, LinearMap.zero_apply, internalPairing_single, ite_eq_left (Or.inl hi)]

private theorem basis_eq_sortedWord {m : ℕ} (S : Finset (Fin (4 * m))) :
    basis m S = exteriorWord (S.sort.map (fun i => (Pi.single i 1 : Gen m))) := by
  have hsort : (List.ofFn fun i : Fin S.card => S.orderEmbOfFin rfl i) = S.sort := by
    apply (List.sortedLT_ofFn_iff.mpr (S.orderEmbOfFin rfl).strictMono).eq_of_mem_iff
      S.sortedLT_sort
    intro i
    simpa only [List.mem_ofFn, Finset.mem_sort, Set.mem_range] using
      (show i ∈ Set.range (S.orderEmbOfFin rfl) ↔ i ∈ S by rw [Finset.range_orderEmbOfFin]; rfl)
  rw [basis_eq_ιMulti_self, ExteriorAlgebra.ιMulti_apply, exteriorWord, ← hsort,
    List.map_map, List.map_ofFn]
  rfl

private theorem sort_split_blocks {m : ℕ} (S : Finset (Fin (4 * m))) :
    S.sort = (S.filter InPhiBlock).sort ++ (S.filter fun i => ¬ InPhiBlock i).sort := by
  apply S.sortedLT_sort.eq_of_mem_iff
  · apply List.sortedLT_append.mpr
    refine ⟨Finset.sortedLT_sort _, Finset.sortedLT_sort _, ?_⟩
    intro i hi j hj
    have hi' : i ∈ S.filter InPhiBlock := by simpa only [Finset.mem_sort] using hi
    have hj' : j ∈ S.filter (fun i => ¬ InPhiBlock i) := by simpa only [Finset.mem_sort] using hj
    have hp := (Finset.mem_filter.mp hi').2
    have hn := (Finset.mem_filter.mp hj').2
    exact Fin.lt_def.mpr (hp.trans_le (Nat.le_of_not_gt hn))
  · intro i
    simp only [List.mem_append, Finset.mem_sort, Finset.mem_filter]
    tauto

/-- The exterior form of the actual partial Wick integration over the
internal block in (6.51). The sorted basis gives the same signed moment. -/
theorem majoranaPartialWick_eq_exteriorWick_of_skew (n : ℕ) (C : Leg → Leg → ℂ)
    (hC : ∀ a b, C b a = -C a b) (U : Alg (pairCount n)) :
    majoranaPartialWick n C U =
      dropInternal n
        (exteriorWick (internalPairing n C) (internalPairing_alternating_of_skew n C hC) U) := by
  let B := internalPairing n C
  let hB := internalPairing_alternating_of_skew n C hC
  let F := dropInternal n
  have hmap : majoranaPartialWick n C = F.toLinearMap.comp (exteriorWick B hB) := by
    refine (basis (pairCount n)).ext fun S => ?_
    let P := S.filter InPhiBlock
    let I := S.filter fun i => ¬ InPhiBlock i
    let e := fun i => (Pi.single i 1 : Gen (pairCount n))
    have hS : basis (pairCount n) S =
        exteriorWord (P.sort.map e) * exteriorWord (I.sort.map e) := by
      rw [basis_eq_sortedWord, sort_split_blocks]
      simp only [P, I, e, List.map_append, exteriorWord, List.prod_append]
    have hP : exteriorWord (P.sort.map e) = basis (pairCount n) P :=
      (basis_eq_sortedWord P).symm
    have hprod : ∀ x ∈ P.sort.map e, B x = 0 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' : i ∈ P := by simpa only [Finset.mem_sort] using hi
      exact internalPairing_single_of_external n C (Finset.mem_filter.mp hi').2
    have hI : ∀ i ∈ I.sort, ¬ InPhiBlock i := by
      intro i hi
      have hi' : i ∈ I := by simpa only [Finset.mem_sort] using hi
      exact (Finset.mem_filter.mp hi').2
    have hk (i : Fin (4 * pairCount n)) (hi : i ∈ I.sort) :
        F (ExteriorAlgebra.ι ℂ (e i)) = 0 :=
      dropInternal_gen_of_internal n (hI i hi)
    have hp (i : Fin (4 * pairCount n)) (hi : i ∈ I.sort)
        (j : Fin (4 * pairCount n)) (hj : j ∈ I.sort) :
        B (e i) (e j) = C (internalLeg n i) (internalLeg n j) := by
      change internalPairing n C (Pi.single i 1) (Pi.single j 1) = _
      rw [internalPairing_single, ite_eq_right (not_or.mpr ⟨hI i hi, hI j hj⟩)]
    simp only [majoranaPartialWick, Module.Basis.constr_basis, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    change wickMoment C I.sort.length (I.sort.map (internalLeg n)) • basis (pairCount n) P =
      F (exteriorWick B hB (basis (pairCount n) S))
    have hW : F (exteriorWick B hB (exteriorWord (I.sort.map e))) =
        algebraMap ℂ (Alg (pairCount n)) (wickMoment C I.sort.length (I.sort.map (internalLeg n))) :=
      exteriorWick_word_project_of_kill F B hB e (internalLeg n) C I.sort hk hp
    rw [hS, exteriorWick_spectators_of_pairing_zero B hB _ hprod, map_mul, hP]
    rw [hW]
    change _ = dropInternal n (basis (pairCount n) P) * _
    rw [dropInternal_basis_of_external n P (fun _ hi => (Finset.mem_filter.mp hi).2),
      ← Algebra.commutes, ← Algebra.smul_def]
  exact LinearMap.congr_fun hmap U

end TiltedIsing.Impl.Reference.GMT17Native

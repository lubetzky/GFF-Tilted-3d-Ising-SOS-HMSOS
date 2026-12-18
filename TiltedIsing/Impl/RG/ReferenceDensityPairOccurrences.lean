-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusCoefficient
import Mathlib.Tactic

/-! # Occurrence indexing of complete current vertices

Each current occupies one black slot and one white slot. Within each vertex the
two generators of a current are consecutive (§5.7.3 [`sec:height-gaussianity`]).
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private def blackSlot {q : ℕ} (i : Fin q) : Fin (q + q + 0) :=
  Fin.castAdd 0 (Fin.castAdd q i)

private def whiteSlot {q : ℕ} (i : Fin q) : Fin (q + q + 0) :=
  Fin.castAdd 0 (Fin.natAdd q i)

private def pairSlots {q : ℕ} (i : Fin q) : List (Fin (q + q + 0)) :=
  [blackSlot i, whiteSlot i]

private def currentVertex {V : Type*} {q : ℕ} (owner : Fin q → V) :
    Fin (q + q + 0) → V :=
  Fin.addCases (Fin.addCases owner owner) Fin.elim0

private theorem currentVertex_eq_of_mem_pairSlots {V : Type*} {q : ℕ}
    (owner : Fin q → V) {i : Fin q} {j : Fin (q + q + 0)}
    (hj : j ∈ pairSlots i) : currentVertex owner j = owner i := by
  simp [pairSlots] at hj
  rcases hj with rfl | rfl <;>
    simp only [currentVertex, blackSlot, whiteSlot, Fin.addCases_left, Fin.addCases_right]

private theorem pairSlots_nodup {q : ℕ} (i : Fin q) : (pairSlots i).Nodup := by
  simp [pairSlots, List.nodup_cons]
  intro h
  have hv := congrArg Fin.val h
  dsimp [blackSlot, whiteSlot] at hv
  omega

private theorem pairSlots_disjoint {q : ℕ} {i j : Fin q} (h : i ≠ j) :
    (pairSlots i).Disjoint (pairSlots j) := by
  intro a hi hj
  simp [pairSlots] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    have hv := congrArg Fin.val (hi.symm.trans hj) <;>
    dsimp [blackSlot, whiteSlot] at hv
  · exact h (Fin.ext hv)
  · omega
  · omega
  · exact h (Fin.ext (by omega))

/-- The currents belonging to one complete vertex, in increasing current order. -/
@[expose] noncomputable def referenceDensityCurrentSlots {V : Type*} [DecidableEq V] {q : ℕ}
    (owner : Fin q → V) (v : V) : List (Fin q) :=
  (Finset.univ.filter (fun i => owner i = v)).sort (· ≤ ·)

private theorem mem_referenceDensityCurrentSlots {V : Type*} [DecidableEq V] {q : ℕ}
    (owner : Fin q → V) (v : V) (i : Fin q) :
    i ∈ referenceDensityCurrentSlots owner v ↔ owner i = v := by
  simp [referenceDensityCurrentSlots]

/-- Assemble the complete words of a current ownership map, keeping distinct occurrences
even when two currents select identical physical Fourier labels. -/
noncomputable def referenceDensityPairedOccurrenceFamily
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ} (owner : Fin q → V) :
    GaussianOccurrenceFamily V (q + q + 0) where
  words v := (referenceDensityCurrentSlots owner v).flatMap pairSlots
  owner := currentVertex owner
  support := by
    intro v j hj
    obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp hj
    exact (currentVertex_eq_of_mem_pairSlots owner hj).trans ((mem_referenceDensityCurrentSlots owner v i).mp hi)
  partition := by
    let word := fun v => (referenceDensityCurrentSlots owner v).flatMap pairSlots
    have hword (v : V) : (word v).Nodup := by
      apply List.nodup_flatMap.mpr
      refine ⟨fun i _ => pairSlots_nodup i, ?_⟩
      exact (Finset.sort_nodup _ _).imp (fun h => pairSlots_disjoint h)
    have hsupp (v : V) (j : Fin (q + q + 0)) (hj : j ∈ word v) :
        currentVertex owner j = v := by
      obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp hj
      exact (currentVertex_eq_of_mem_pairSlots owner hj).trans ((mem_referenceDensityCurrentSlots owner v i).mp hi)
    have hdisj (u v : V) (huv : u ≠ v) : (word u).Disjoint (word v) := by
      intro a hu hv
      exact huv ((hsupp u a hu).symm.trans (hsupp v a hv))
    have hn : (((Finset.univ.sort (· ≤ ·)).map word).flatten).Nodup := by
      rw [List.nodup_flatten, List.pairwise_map]
      refine ⟨?_, (Finset.sort_nodup _ _).imp (fun h => hdisj _ _ h)⟩
      intro l hl
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      exact hword v
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).mpr
    intro j
    simp only [List.mem_finRange, iff_true, List.mem_flatten, List.mem_map, Finset.mem_sort,
      Finset.mem_univ, true_and]
    have hall : ∃ i : Fin q, j ∈ pairSlots i := by
      refine Fin.addCases (fun a : Fin (q+q) => ?_) (fun z : Fin 0 => z.elim0) j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · exact ⟨i, by simp [pairSlots, blackSlot]⟩
      · exact ⟨i, by simp [pairSlots, whiteSlot]⟩
    obtain ⟨i, hi⟩ := hall
    exact ⟨word (owner i), ⟨owner i, rfl⟩,
      List.mem_flatMap.mpr ⟨i, (mem_referenceDensityCurrentSlots owner (owner i) i).mpr rfl, hi⟩⟩

/-- Both generator occurrences of a current belong to its original complete vertex. -/
theorem referenceDensityPairedOccurrenceFamily_owners
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ} (owner : Fin q → V) :
    (fun i : Fin q => (referenceDensityPairedOccurrenceFamily owner).owner
        (Fin.castAdd 0 (Fin.castAdd q i))) = owner ∧
      (fun i : Fin q => (referenceDensityPairedOccurrenceFamily owner).owner
        (Fin.castAdd 0 (Fin.natAdd q i))) = owner := by
  constructor
  · funext i
    change currentVertex owner (blackSlot i) = owner i
    exact currentVertex_eq_of_mem_pairSlots owner (by simp [pairSlots])
  · funext i
    change currentVertex owner (whiteSlot i) = owner i
    exact currentVertex_eq_of_mem_pairSlots owner (by simp [pairSlots])

/-- Each complete word has even generator length. -/
theorem referenceDensityPairedOccurrenceFamily_even
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ} (owner : Fin q → V) (v : V) :
    Even ((referenceDensityPairedOccurrenceFamily owner).words v).length := by
  change Even ((referenceDensityCurrentSlots owner v).flatMap pairSlots).length
  induction referenceDensityCurrentSlots owner v with
  | nil => simp
  | cons i l ih =>
      change Even ((pairSlots i ++ l.flatMap pairSlots).length)
      rw [List.length_append, show (pairSlots i).length = 2 by rfl]
      exact even_two.add ih

theorem pairedOccurrence_insertion
    {V : Type*} [Fintype V] [LinearOrder V] {q d : ℕ} (owner : Fin q → V)
    (b w : Fin q → Fin d) (v : V) :
    (referenceDensityPairedOccurrenceFamily owner).insertion
        (gaussianPhysicalSourceVectors b w (fun _ : Fin 0 => (0 : GeneratorSpace 0))) v =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace 0))
        (((referenceDensityCurrentSlots owner v).map (fun i => pair (b i) (w i))).prod) := by
  unfold GaussianOccurrenceFamily.insertion referenceDensityPairedOccurrenceFamily
  dsimp only
  induction referenceDensityCurrentSlots owner v with
  | nil => simp
  | cons i l ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      rw [ih, map_mul]
      congr 1
      simp only [pairSlots, pair, psiB, psiW, map_mul, ExteriorAlgebra.map_apply_ι,
        gaussianPhysicalSourceVectors, blackSlot, whiteSlot, Fin.append_left, Fin.append_right,
        LinearMap.inl_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl

/-- The scalar cutoff logarithm of complete pair words is the finite signed Wick sum on the
current ownership graph. Physical labels may repeat, while occurrence indices stay distinct. -/
theorem referenceDensityTorusPairWordLog_eq_connectedWick
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q : ℕ}
    (owner : Fin q → V)
    (b w : Fin q → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    let K := referenceDensityTorusFullKernel L hL N
    let E := gaussianExpectationLinearMap K (referenceDensityTorusFullKernelDet_ne_zero L hL N)
    let X := fun v => ((referenceDensityCurrentSlots owner v).map (fun i => pair (b i) (w i))).prod
    (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
      E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      (referenceDensityPairedOccurrenceFamily owner).wickSign *
        ∑ σ : Equiv.Perm (Fin q),
          if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
            gaussianMomentCoefficient (K⁻¹.transpose.submatrix b w) σ else 0 := by
  intro K E X
  apply FaithfulSMul.algebraMap_injective ℂ (Grassmann.Algebra 0)
  rw [referenceDensityScalarLog_eq_externalLog K
    (referenceDensityTorusFullKernelDet_ne_zero L hL N) X]
  have hX : (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) ∘ X) =
      (referenceDensityPairedOccurrenceFamily owner).insertion
        (gaussianPhysicalSourceVectors b w (fun _ : Fin 0 => (0 : GeneratorSpace 0))) := by
    funext v
    exact (pairedOccurrence_insertion owner b w v).symm
  rw [hX]
  have hWick := referenceDensityTorusOccurrenceLog_eq_connectedWick L hL N
    (referenceDensityPairedOccurrenceFamily owner) b w (referenceDensityPairedOccurrenceFamily_even owner)
  dsimp only at hWick
  rw [hWick]
  obtain ⟨hb, hw⟩ := referenceDensityPairedOccurrenceFamily_owners owner
  rw [hb, hw, ExteriorAlgebra.ιMulti_zero_apply, Algebra.algebraMap_eq_smul_one]

/-- Assemble the signed Wick expansion of a selected family of Fourier density vertices.
Each retained Fourier label is summed independently, and all original vertex densities are
kept together when connectedness is tested (§5.7.3 [`sec:height-gaussianity`]). -/
theorem referenceDensityTorusSelectedDensityLog_eq_connectedWick
    (L : ℝ) (hL : 0 < L) (N : ℕ) {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (degree : V → ℕ) (χ : (v : V) → Fin (degree v) → Bool)
    (p : (v : V) → Fin (degree v) → ℤ × ℤ) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let K := referenceDensityTorusFullKernel L hL N
    let E := gaussianExpectationLinearMap K (referenceDensityTorusFullKernelDet_ne_zero L hL N)
    let X := fun v => (List.ofFn fun i =>
      referenceDensityTorusDensityFourier L hL N (χ v i) (p v i)).prod
    let q := Fintype.card (Σ v, Fin (degree v))
    let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
    let owner (i : Fin q) := (e.symm i).1
    (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
      E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ a : (v : V) → Fin (degree v) → Fin d × Fin d,
        let b (i : Fin q) := (a (e.symm i).1 (e.symm i).2).1
        let w (i : Fin q) := (a (e.symm i).1 (e.symm i).2).2
        (∏ v, ∏ j, referenceDensityTorusDensityMatrix L hL N (χ v j) (p v j) (a v j).1 (a v j).2) *
          ((referenceDensityPairedOccurrenceFamily owner).wickSign *
            ∑ σ : Equiv.Perm (Fin q),
              if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
                gaussianMomentCoefficient (K⁻¹.transpose.submatrix b w) σ else 0) := by
  intro d K E X q e owner
  have hword (v : V) :
      (List.ofFn fun j : Fin (degree v) => e ⟨v, j⟩).Perm
        (referenceDensityCurrentSlots owner v) := by
    have h₁ : (List.ofFn fun j : Fin (degree v) => e ⟨v, j⟩).Nodup := by
      apply List.nodup_ofFn.mpr
      intro j k h
      exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
    have h₂ : (referenceDensityCurrentSlots owner v).Nodup := Finset.sort_nodup _ _
    apply (List.perm_ext_iff_of_nodup h₁ h₂).mpr
    intro i
    rw [List.mem_ofFn, mem_referenceDensityCurrentSlots]
    constructor
    · rintro ⟨j, rfl⟩
      simp [owner]
    · intro hi
      rcases h : e.symm i with ⟨v', j⟩
      have hv : v' = v := by simpa [owner, h] using hi
      subst v'
      refine ⟨j, ?_⟩
      rw [← h, e.apply_symm_apply]
  rw [referenceDensityTorusSelectedDensityLog_eq_pairWordSum L hL N degree χ p]
  apply Finset.sum_congr rfl
  intro a _
  let b (i : Fin q) := (a (e.symm i).1 (e.symm i).2).1
  let w (i : Fin q) := (a (e.symm i).1 (e.symm i).2).2
  have hY :
      (fun v => (List.ofFn fun j => pair (a v j).1 (a v j).2).prod) =
        (fun v => ((referenceDensityCurrentSlots owner v).map (fun i => pair (b i) (w i))).prod) := by
    funext v
    have h := (hword v).map (fun i => pair (b i) (w i))
    have hc : ((List.ofFn fun j : Fin (degree v) => e ⟨v, j⟩).map
        (fun i => pair (b i) (w i))).Pairwise Commute :=
      List.pairwise_map.mpr (List.pairwise_of_forall_mem_list fun i _ j _ =>
        pair_commute (b i) (w i) (pair (b j) (w j)))
    have hj (j : Fin (degree v)) :
        pair (b (e ⟨v, j⟩)) (w (e ⟨v, j⟩)) = pair (a v j).1 (a v j).2 := by
      dsimp only [b, w]
      rw [e.symm_apply_apply]
    simpa only [List.map_ofFn, Function.comp_def, hj] using h.prod_eq' hc
  dsimp only
  rw [hY]
  rw [referenceDensityTorusPairWordLog_eq_connectedWick L hL N owner b w]

/-- The full mixed polarized coefficient of the reference torus is the finite weighted
connected Wick sum. Every interaction has two currents and every source has one. The
coefficient includes the exponential factor `1/r!` and all choices of the Fourier labels. -/
theorem referenceDensityTorusPolarizedCoefficient_eq_connectedWick
    (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    {m : ℕ} (hm : 0 < m) (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    let A : (i : Fin m ⊕ₗ Fin r) → Type := fun i =>
      match i with
      | .inl j => {a // a ∈ J j}
      | .inr _ => {p // p ∈ referenceDensityTorusDifferenceSet L hL N}
    letI : (i : Fin m ⊕ₗ Fin r) → Fintype (A i) := fun i =>
      match i with
      | .inl j => inferInstanceAs (Fintype {a // a ∈ J j})
      | .inr _ => inferInstanceAs (Fintype {p // p ∈ referenceDensityTorusDifferenceSet L hL N})
    let c (i : Fin m ⊕ₗ Fin r) : A i → ℂ :=
      match i with
      | .inl _ => fun a => a.val.coefficient
      | .inr _ => fun p => (L : ℂ)^2 * vHat p.val
    let degree : (Fin m ⊕ₗ Fin r) → ℕ := fun i =>
      match i with
      | .inl _ => 1
      | .inr _ => 2
    let χ (a : (i : Fin m ⊕ₗ Fin r) → A i) (i : Fin m ⊕ₗ Fin r) : Fin (degree i) → Bool :=
      match i with
      | .inl j => fun _ => (a (Sum.inl j)).val.chirality
      | .inr _ => fun k => decide (k.val = 0)
    let p (a : (i : Fin m ⊕ₗ Fin r) → A i) (i : Fin m ⊕ₗ Fin r) : Fin (degree i) → ℤ × ℤ :=
      match i with
      | .inl j => fun _ => (a (Sum.inl j)).val.momentum
      | .inr j => fun k => if k.val = 0 then (a (Sum.inr j)).val else -(a (Sum.inr j)).val
    let q := Fintype.card (Σ v, Fin (degree v))
    let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
    let owner (i : Fin q) := (e.symm i).1
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let K := referenceDensityTorusFullKernel L hL N
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      (r.factorial : ℂ)⁻¹ * ∑ a : (i : Fin m ⊕ₗ Fin r) → A i,
        (∏ i, c i (a i)) * ∑ u : (v : Fin m ⊕ₗ Fin r) → Fin (degree v) → Fin d × Fin d,
          let b (i : Fin q) := (u (e.symm i).1 (e.symm i).2).1
          let w (i : Fin q) := (u (e.symm i).1 (e.symm i).2).2
          (∏ v, ∏ j, referenceDensityTorusDensityMatrix L hL N
              (χ a v j) (p a v j) (u v j).1 (u v j).2) *
            ((referenceDensityPairedOccurrenceFamily owner).wickSign *
              ∑ σ : Equiv.Perm (Fin q),
                if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
                  gaussianMomentCoefficient (K⁻¹.transpose.submatrix b w) σ else 0) := by
  intro A c degree χ p q e owner d K
  letI : Nonempty (Fin m ⊕ₗ Fin r) := ⟨Sum.inl ⟨0, hm⟩⟩
  rw [referenceDensityTorusPolarizedCoefficient_eq_sum L hL N vHat J r]
  congr 1
  refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
  congr 1
  have hX : (fun v : Fin m ⊕ₗ Fin r =>
      (match (motive := (v : Fin m ⊕ₗ Fin r) → A v → Grassmann.Algebra d) v with
      | Sum.inl _ => fun a =>
          referenceDensityTorusDensityFourier L hL N a.val.chirality a.val.momentum
      | Sum.inr _ => fun p => referenceDensityTorusDensityFourier L hL N true p.val *
          referenceDensityTorusDensityFourier L hL N false (-p.val)) (a v)) =
      (fun v : Fin m ⊕ₗ Fin r => (List.ofFn fun i =>
        referenceDensityTorusDensityFourier L hL N (χ a v i) (p a v i)).prod) := by
    funext v
    change Fin m ⊕ Fin r at v
    cases v with
    | inl j => simp [degree, χ, p, List.ofFn_succ]
    | inr j => simp [degree, χ, p, List.ofFn_succ]
  refine Eq.trans ?_
    (referenceDensityTorusSelectedDensityLog_eq_connectedWick L hL N degree (χ a) (p a))
  apply congrArg (fun M : Finset (Fin m ⊕ₗ Fin r) → ℂ =>
    (firstSourceExternalLogMomentPolynomial M).coeff
      (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))))
  funext S
  apply congrArg (gaussianExpectationLinearMap (referenceDensityTorusFullKernel L hL N)
    (referenceDensityTorusFullKernelDet_ne_zero L hL N))
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  exact congrFun hX v

end TiltedIsing.Impl.RG

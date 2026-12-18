-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeGroupedWick
import Mathlib.Tactic

/-! # Connected cycle grouping on a general carrier -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Expand the selected Fourier densities into complete Grassmann pair words,
at all vertices of their scalar logarithmic coefficient simultaneously (§5.7.3 [`sec:height-gaussianity`]).
The local degree can be one for a source and two for an interaction. -/
theorem referenceLatticeCarrierSelectedDensityLog_eq_pairWordSum
    (C : ReferenceLatticeCarrierDatum) {V : Type*} [Fintype V] [LinearOrder V]
    (degree : V → ℕ) (χ : (v : V) → Fin (degree v) → Bool)
    (p : (v : V) → Fin (degree v) → ℤ × ℤ) :
    let d := Fintype.card (ReferenceLatticeCarrierFieldMode C)
    let K := referenceLatticeCarrierFullKernel C
    let E := gaussianExpectationLinearMap K (referenceLatticeCarrierFullKernelDet_ne_zero C)
    let X := fun v => (List.ofFn fun i =>
      referenceLatticeCarrierDensityFourier C (χ v i) (p v i)).prod
    let W (v : V) (a : Fin (degree v) → Fin d × Fin d) :=
      (List.ofFn fun i => pair (a i).1 (a i).2).prod
    let c (v : V) (a : Fin (degree v) → Fin d × Fin d) :=
      ∏ i, referenceLatticeCarrierDensityMatrix C (χ v i) (p v i) (a i).1 (a i).2
    (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
      E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ a : (v : V) → Fin (degree v) → Fin d × Fin d,
        (∏ v, c v (a v)) *
          (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
            E ((S.sort (· ≤ ·)).map (fun v => W v (a v))).prod)).coeff
              (firstSourceLabelDegree (Finset.univ : Finset V)) := by
  intro d K E X W c
  have hE : E 1 = 1 := by
    dsimp only [E]
    rw [gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hexpand (v : V) : X v =
      ∑ a : Fin (degree v) → Fin d × Fin d, c v a • W v a := by
    let F := MultilinearMap.mkPiAlgebraFin ℂ (degree v) (Grassmann.Algebra d)
    let M := fun i => referenceLatticeCarrierDensityMatrix C (χ v i) (p v i)
    have hρ (i : Fin (degree v)) :
        referenceLatticeCarrierDensityFourier C (χ v i) (p v i) =
          ∑ a : Fin d × Fin d, M i a.1 a.2 • pair a.1 a.2 := by
      rw [Fintype.sum_prod_type]
      rfl
    change F (fun i => referenceLatticeCarrierDensityFourier C (χ v i) (p v i)) = _
    simp_rw [hρ]
    rw [F.map_sum]
    exact Finset.sum_congr rfl fun a _ => F.map_smul_univ _ _
  simp_rw [referenceDensityLog_apply E hE]
  let M := firstSourceCumulantMultilinear (V := V) E
  change M X = _
  rw [show X = (fun v => ∑ a, c v a • W v a) from funext hexpand, M.map_sum]
  exact Finset.sum_congr rfl fun a _ => M.map_smul_univ _ _

/-- The scalar cutoff logarithm of complete pair words is the finite signed Wick sum on the
current ownership graph. Physical labels may repeat, while occurrence indices stay distinct. -/
theorem referenceLatticeCarrierPairWordLog_eq_connectedWick
    (C : ReferenceLatticeCarrierDatum)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q : ℕ}
    (owner : Fin q → V)
    (b w : Fin q → Fin (Fintype.card (ReferenceLatticeCarrierFieldMode C))) :
    let K := referenceLatticeCarrierFullKernel C
    let E := gaussianExpectationLinearMap K (referenceLatticeCarrierFullKernelDet_ne_zero C)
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
    (referenceLatticeCarrierFullKernelDet_ne_zero C) X]
  have hX : (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) ∘ X) =
      (referenceDensityPairedOccurrenceFamily owner).insertion
        (gaussianPhysicalSourceVectors b w (fun _ : Fin 0 => (0 : GeneratorSpace 0))) := by
    funext v
    exact (pairedOccurrence_insertion owner b w v).symm
  rw [hX]
  have hWick := referenceLatticeCarrierOccurrenceLog_eq_connectedWick C
    (referenceDensityPairedOccurrenceFamily owner) b w (referenceDensityPairedOccurrenceFamily_even owner)
  dsimp only at hWick
  rw [hWick]
  obtain ⟨hb, hw⟩ := referenceDensityPairedOccurrenceFamily_owners owner
  rw [hb, hw, ExteriorAlgebra.ιMulti_zero_apply, Algebra.algebraMap_eq_smul_one]

/-- Assemble the signed Wick expansion of a selected family of Fourier density vertices.
Each retained Fourier label is summed independently, and all original vertex densities are
kept together when connectedness is tested (§5.7.3 [`sec:height-gaussianity`]). -/
theorem referenceLatticeCarrierSelectedDensityLog_eq_connectedWick
    (C : ReferenceLatticeCarrierDatum) {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (degree : V → ℕ) (χ : (v : V) → Fin (degree v) → Bool)
    (p : (v : V) → Fin (degree v) → ℤ × ℤ) :
    let d := Fintype.card (ReferenceLatticeCarrierFieldMode C)
    let K := referenceLatticeCarrierFullKernel C
    let E := gaussianExpectationLinearMap K (referenceLatticeCarrierFullKernelDet_ne_zero C)
    let X := fun v => (List.ofFn fun i =>
      referenceLatticeCarrierDensityFourier C (χ v i) (p v i)).prod
    let q := Fintype.card (Σ v, Fin (degree v))
    let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
    let owner (i : Fin q) := (e.symm i).1
    (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
      E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ a : (v : V) → Fin (degree v) → Fin d × Fin d,
        let b (i : Fin q) := (a (e.symm i).1 (e.symm i).2).1
        let w (i : Fin q) := (a (e.symm i).1 (e.symm i).2).2
        (∏ v, ∏ j, referenceLatticeCarrierDensityMatrix C (χ v j) (p v j) (a v j).1 (a v j).2) *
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
    rw [List.mem_ofFn]
    simp only [referenceDensityCurrentSlots, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      simp [owner]
    · intro hi
      rcases h : e.symm i with ⟨v', j⟩
      have hv : v' = v := by simpa [owner, h] using hi
      subst v'
      refine ⟨j, ?_⟩
      rw [← h, e.apply_symm_apply]
  rw [referenceLatticeCarrierSelectedDensityLog_eq_pairWordSum C degree χ p]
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
  rw [referenceLatticeCarrierPairWordLog_eq_connectedWick C owner b w]

/-- A selected complete Fourier word is the sum over its connected free-cycle
partitions. Each factor uses the diagonal covariance and the density matrix
on the exact cutoff carrier. -/
theorem referenceLatticeCarrierSelectedDensityLog_eq_grouped
    (C : ReferenceLatticeCarrierDatum) {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (degree : V → ℕ) (χ : (v : V) → Fin (degree v) → Bool)
    (p : (v : V) → Fin (degree v) → ℤ × ℤ) :
    let K := referenceLatticeCarrierFullKernel C
    let E := gaussianExpectationLinearMap K (referenceLatticeCarrierFullKernelDet_ne_zero C)
    let X := fun v => (List.ofFn fun i =>
      referenceLatticeCarrierDensityFourier C (χ v i) (p v i)).prod
    (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
      E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      referenceLatticeCarrierGroupedWickWeight C degree χ p := by
  intro K E X
  unfold referenceLatticeCarrierGroupedWickWeight
  dsimp only
  let q := Fintype.card (Σ v, Fin (degree v))
  let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
  let owner (i : Fin q) := (e.symm i).1
  let D (i : Fin q) := referenceLatticeCarrierDensityMatrix C
    (χ (e.symm i).1 (e.symm i).2) (p (e.symm i).1 (e.symm i).2)
  let G i := C.volume * C.multiplier
    (referenceLatticeCarrierDecode C i).1 (referenceLatticeCarrierDecode C i).2
  rw [referenceLatticeCarrierSelectedDensityLog_eq_connectedWick C degree χ p]
  have hK : (K⁻¹).transpose = Matrix.diagonal G :=
    referenceLatticeCarrierFullKernel_inv_transpose C
  rw [hK, ← referenceDensityConnectedWick_eq_grouped owner D G]
  rw [Finset.mul_sum]
  let d := Fintype.card (ReferenceLatticeCarrierFieldMode C)
  let F := fun (b : Fin q → Fin d × Fin d) =>
    ∑ σ : Equiv.Perm (Fin q),
      if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
        gaussianMomentCoefficient ((Matrix.diagonal G).submatrix
          (fun i => (b i).1) (fun i => (b i).2)) σ else 0
  let reindex : ((v : V) → Fin (degree v) → Fin d × Fin d) ≃ (Fin q → Fin d × Fin d) :=
    { toFun := fun a i => a (e.symm i).1 (e.symm i).2
      invFun := fun b v j => b (e ⟨v, j⟩)
      left_inv := by
        intro a
        funext v j
        let B := fun (i : Σ v, Fin (degree v)) => a i.1 i.2
        change B (e.symm (e ⟨v, j⟩)) = B ⟨v, j⟩
        rw [e.symm_apply_apply]
      right_inv := by intro b; funext i; simp }
  apply Fintype.sum_equiv reindex
  intro a
  have hpair (i : Fin q) : reindex a i = a (e.symm i).1 (e.symm i).2 := by
    rfl
  have hprod : (∏ v, ∏ j,
      referenceLatticeCarrierDensityMatrix C (χ v j) (p v j) (a v j).1 (a v j).2) =
      ∏ i : Fin q, D i (reindex a i).1 (reindex a i).2 := by
    rw [← Fintype.prod_sigma']
    apply Fintype.prod_equiv e
    intro i
    rw [hpair]
    dsimp only [D]
    rw [e.symm_apply_apply]
  change (∏ v, ∏ j,
    referenceLatticeCarrierDensityMatrix C (χ v j) (p v j) (a v j).1 (a v j).2) *
      ((referenceDensityPairedOccurrenceFamily owner).wickSign *
        F (fun i => a (e.symm i).1 (e.symm i).2)) = _
  rw [hprod, ← funext hpair]
  rw [mul_left_comm]
  congr 1
  congr 1
  unfold F
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤
  · simp only [h, ite_true, gaussianMomentCoefficient, Matrix.submatrix_apply, Matrix.diagonal, Matrix.of_apply]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  · simp only [h, ite_false]

end TiltedIsing.Impl.RG

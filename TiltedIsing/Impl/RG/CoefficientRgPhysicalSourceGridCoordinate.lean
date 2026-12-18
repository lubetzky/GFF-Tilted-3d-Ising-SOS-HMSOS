-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBasis
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFClassReadout
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # The finite connected coefficient at any tested shifted-grid word -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped BigOperators

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem gridSupportWord_exists_perm {M J : Type*} [DecidableEq J] {m : ℕ}
    (e : M ≃ J) (a f : Fin m → M) (ha : Function.Injective a)
    (hf : Function.Injective f) (hS : Finset.univ.image (e ∘ a) = Finset.univ.image (e ∘ f)) :
    ∃ π : Equiv.Perm (Fin m), a = f ∘ π := by
  classical
  have hr : Set.range (e ∘ a) = Set.range (e ∘ f) := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      congrArg (fun T : Finset J => (T : Set J)) hS
  have hrange : Set.range a = Set.range f := by
    apply Set.image_injective.mpr e.injective
    simpa only [Set.range_comp] using hr
  let π := (Equiv.ofInjective a ha).trans
    ((Set.equivOfEq hrange).trans (Equiv.ofInjective f hf).symm)
  exact ⟨π, funext fun i => (congrArg Subtype.val ((Equiv.ofInjective f hf).apply_symm_apply
    ((Set.equivOfEq hrange) (Equiv.ofInjective a ha i)))).symm⟩

/-- The actual shifted-grid chart coordinate has exactly one field degree.
It is a sum over the orderings of its support, retaining the signed wedge
and the inverse volume for each black field. No symmetry of the decoded
chart rows is needed (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteVolumeBBFGridChartPolynomial_coord_eq_supportSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d n : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    (U : FiniteVolumeJetChart Γ) (f : Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ)
    (hf : Function.Injective f) (hn : n < 2 * d)
    (hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p
      (Prod.fst ∘ f) (fun i => finiteVolumeBBFGridMomentum Γ τ
        (infraredLabelFlavor (f i).1, (f i).2)) i)) :
    let e := finiteVolumeBBFGridBasisEquiv Γ grid
    let S := Finset.univ.image (e ∘ f)
    let read := (monomialBasis d).coord S
    let b := Pi.basisFun ℂ (Fin (2 * d))
    let q (a : Fin 4 × AddChar Q[Γ] ℂ) :=
      finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2)
    let coeff (a : Fin 4 × AddChar Q[Γ] ℂ) :=
      if a.1.val % 2 = 0 then (Fintype.card Q[Γ] : ℂ)⁻¹ else 1
    let words := (Finset.univ : Finset (Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ)).filter
      (fun a => Function.Injective a ∧ Finset.univ.image (e ∘ a) = S)
    read (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) =
      ((Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ) * ∏ i, coeff (f i)) *
        ∑ a ∈ words, finiteVolumeJetChartSymbolCLM Γ κ ρ s n (Prod.fst ∘ a) (q ∘ a) U *
          read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ a)) := by
  classical
  intro e S read b q coeff words
  let ψ (a : Fin 4 × AddChar Q[Γ] ℂ) := finiteVolumeBBFGridField Γ grid a.1 a.2
  have hψ (a) : ψ a = coeff a • b (e a) := finiteVolumeBBFGridField_eq_basis Γ grid a
  have hcard : S.card = n + 2 := by
    simp [S, Finset.card_image_of_injective _ (e.injective.comp hf)]
  have hwedge (k : ℕ) (a : Fin (k + 2) → Fin 4 × AddChar Q[Γ] ℂ) :
      ExteriorAlgebra.ιMulti ℂ (k + 2) (ψ ∘ a) =
        (∏ i, coeff (a i)) • ExteriorAlgebra.ιMulti ℂ (k + 2) (b ∘ e ∘ a) := by
    rw [show ψ ∘ a = fun i => coeff (a i) • (b ∘ e ∘ a) i from
      funext fun i => hψ (a i)]
    exact (ExteriorAlgebra.ιMulti ℂ (k + 2)).map_smul_univ _ _
  have hzero (k : ℕ) (a : Fin (k + 2) → Fin 4 × AddChar Q[Γ] ℂ)
      (ha : ¬ (Function.Injective a ∧ Finset.univ.image (e ∘ a) = S)) :
      read (ExteriorAlgebra.ιMulti ℂ (k + 2) (ψ ∘ a)) = 0 := by
    rw [hwedge, map_smul]
    by_cases hi : Function.Injective a
    · have hn' : S ≠ Finset.univ.image (e ∘ a) := fun h => ha ⟨hi, h.symm⟩
      have hz := firstTreeExternalBasisWord_coord_norm (e ∘ a) S
      have hread : read (ExteriorAlgebra.ιMulti ℂ (k + 2) (b ∘ e ∘ a)) = 0 := by
        apply norm_le_zero_iff.mp
        simpa only [hn', ite_false] using hz
      rw [hread, smul_zero]
    · have hz : ExteriorAlgebra.ιMulti ℂ (k + 2) (b ∘ e ∘ a) = 0 :=
        (ExteriorAlgebra.ιMulti ℂ (k + 2)).map_eq_zero_of_not_injective _
          (fun h => hi (show Function.Injective ((b ∘ e) ∘ a) from h).of_comp)
      rw [hz, map_zero, smul_zero]
  unfold finiteVolumeBBFGridChartPolynomial finiteVolumeJetRowPolynomial
  simp only [map_sum]
  rw [Finset.sum_eq_single n]
  · rw [Finset.mul_sum]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm.trans
      (Finset.sum_congr rfl ?_)
    · intro a _ ha
      have hz := hzero n a (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      split_ifs
      · rw [map_smul, show read (ExteriorAlgebra.ιMulti ℂ (n + 2)
          ((fun a => finiteVolumeBBFGridField Γ grid a.1 a.2) ∘ a)) = 0 from hz, smul_zero]
      · exact map_zero _
    · intro a ha
      obtain ⟨hInjective, hSupport⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨π, rfl⟩ := gridSupportWord_exists_perm e a f hInjective hf hSupport
      have hr : InfraredReciprocalMomentum
          (∑ i, infraredPhysicalMomenta p (Prod.fst ∘ (f ∘ π)) (q ∘ (f ∘ π)) i) := by
        change InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (Prod.fst ∘ f)
          (q ∘ f) (π i))
        rwa [Equiv.sum_comp]
      have hp : (∏ i, coeff ((f ∘ π) i)) = ∏ i, coeff (f i) :=
        Equiv.prod_comp π (fun i => coeff (f i))
      rw [ite_eq_left hr, ← finiteVolumeJetChartSymbolCLM_apply, map_smul, hwedge, map_smul, hp]
      simp only [smul_eq_mul]
      ring
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro a _
    have hz := hzero k a (by
      rintro ⟨ha, he⟩
      have hc := Finset.card_image_of_injective Finset.univ (e.injective.comp ha)
      rw [he, hcard, Finset.card_fin] at hc
      omega)
    split_ifs
    · rw [map_smul, show read (ExteriorAlgebra.ιMulti ℂ (k + 2)
        ((fun a => finiteVolumeBBFGridField Γ grid a.1 a.2) ∘ a)) = 0 from hz, smul_zero]
    · exact map_zero _
  · exact fun h => (h (Finset.mem_range.mpr hn)).elim

/-- The support coefficient is the signed average of the ordered row
symbols, times the physical volume and the inverse volume of each black
field. The wedge coordinate specifies the orientation of the test. -/
theorem finiteVolumeBBFGridChartPolynomial_coord_eq_permAverage
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d n : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    (U : FiniteVolumeJetChart Γ) (f : Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ)
    (hf : Function.Injective f) (hn : n < 2 * d)
    (hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p
      (Prod.fst ∘ f) (fun i => finiteVolumeBBFGridMomentum Γ τ
        (infraredLabelFlavor (f i).1, (f i).2)) i)) :
    let e := finiteVolumeBBFGridBasisEquiv Γ grid
    let read := (monomialBasis d).coord (Finset.univ.image (e ∘ f))
    let b := Pi.basisFun ℂ (Fin (2 * d))
    let q (a : Fin 4 × AddChar Q[Γ] ℂ) :=
      finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2)
    let coeff (a : Fin 4 × AddChar Q[Γ] ℂ) :=
      if a.1.val % 2 = 0 then (Fintype.card Q[Γ] : ℂ)⁻¹ else 1
    let N := (Fintype.card Q[Γ] : ℂ) * (∏ i, coeff (f i)) *
      read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ f))
    read (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) =
      N * ((∑ π : Equiv.Perm (Fin (n + 2)), (π.sign : ℂ) *
        finiteVolumeJetChartSymbolCLM Γ κ ρ s n ((Prod.fst ∘ f) ∘ π) ((q ∘ f) ∘ π) U) /
          ((n + 2).factorial : ℂ)) := by
  classical
  intro e read b q coeff N
  rw [finiteVolumeBBFGridChartPolynomial_coord_eq_supportSum Γ p τ grid κ ρ s U f hf hn hrec]
  let W := (Finset.univ : Finset (Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ)).filter
    (fun a => Function.Injective a ∧ Finset.univ.image (e ∘ a) = Finset.univ.image (e ∘ f))
  let R (a : Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ) :=
    finiteVolumeJetChartSymbolCLM Γ κ ρ s n (Prod.fst ∘ a) (q ∘ a) U *
      read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ a))
  have hreindex : (∑ a ∈ W, R a) = ∑ π : Equiv.Perm (Fin (n + 2)), R (f ∘ π) := by
    symm
    refine Finset.sum_bij (fun π _ => f ∘ π) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro π _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hf.comp π.injective, ?_⟩
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨π i, hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨π.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩
    · intro π _ σ _ h
      apply Equiv.ext
      intro i
      exact hf (congrFun h i)
    · intro a ha
      obtain ⟨hi, hS⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨π, he⟩ := gridSupportWord_exists_perm e a f hi hf hS
      exact ⟨π, Finset.mem_univ _, he.symm⟩
  change ((Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ) * ∏ i, coeff (f i)) *
    (∑ a ∈ W, R a) = _
  rw [hreindex]
  let c := read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ f))
  have hsign (π : Equiv.Perm (Fin (n + 2))) :
      R (f ∘ π) =
        ((π.sign : ℂ) *
          finiteVolumeJetChartSymbolCLM Γ κ ρ s n ((Prod.fst ∘ f) ∘ π) ((q ∘ f) ∘ π) U) * c := by
    unfold R
    change _ * read (ExteriorAlgebra.ιMulti ℂ (n + 2) ((b ∘ e ∘ f) ∘ π)) = _
    rw [AlternatingMap.map_perm]
    simp only [Units.smul_def]
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h, c, Function.comp_assoc]
  simp_rw [hsign, ← Finset.sum_mul]
  unfold N
  change _ = ((Fintype.card Q[Γ] : ℂ) * (∏ i, coeff (f i)) * c) * _
  ring

end TiltedIsing.Impl.RG

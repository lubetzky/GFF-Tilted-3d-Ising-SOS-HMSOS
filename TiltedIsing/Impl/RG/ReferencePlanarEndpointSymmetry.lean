-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusMarkKernelSymmetry
import Mathlib.Tactic

/-! # Root-fixing symmetry of planar ultraviolet limits -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The planar Steiner weight is invariant under a permutation of its sites. -/
theorem referencePlanar_steinerWeight_comp_equiv {I : Type*} [Fintype I]
    (κ : ℝ) (e : I ≃ I) (x : I → ℝ × ℝ) :
    referencePlanar_steinerWeight κ (x ∘ e) = referencePlanar_steinerWeight κ x := by
  classical
  unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
  congr 2
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨e.symm i, by simpa using hi⟩

/-- Geometric planar ultraviolet limits inherit every permutation fixing the pin.
The hypothesis is the cutoff-limit clause, with a finite order-dependent bound. -/
theorem referencePlanar_uvLimit_perm_of_limit
    (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (bound : ℕ → ℕ → ℝ≥0∞) (hbound : ∀ f r, bound f r ≠ ⊤)
    (hlim : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (μ f α r - referencePlanar_coefficient (r := r+1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
        bound f r * (3 / 4 : ℝ≥0∞)^N)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r : ℕ)
    (σ : Equiv.Perm (Fin f)) (hσ : σ ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    μ f (α ∘ σ.symm) r = (σ.sign : ℂ) • (μ f α r).map
      (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm) := by
  classical
  have : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl ⟨0, by omega⟩⟩
  let e : (Fin f ⊕ Fin 0) ≃ (Fin f ⊕ Fin 0) := (σ.sumCongr (Equiv.refl (Fin 0))).symm
  let R : ((Fin f ⊕ Fin 0) → ℝ × ℝ) ≃ᵐ ((Fin f ⊕ Fin 0) → ℝ × ℝ) :=
    { toEquiv := e.arrowCongr (Equiv.refl _) |>.symm.trans (Equiv.refl _)
      measurable_toFun := by
        apply Measurable.of_eval; intro i; exact measurable_pi_apply _
      measurable_invFun := by
        apply Measurable.of_eval; intro i; exact measurable_pi_apply _ }
  have hRapply (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : R x = x ∘ e := by
    funext i; simp [R, e, Equiv.arrowCongr]
  have h0 : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) : Fin f ⊕ Fin 0) =
      Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
  have hj : (σ.sumCongr (Equiv.refl (Fin 0))) (finSumFinEquiv.symm ⟨0, by omega⟩) =
      finSumFinEquiv.symm ⟨0, by omega⟩ := by
    rw [h0, Equiv.sumCongr_apply, Sum.map_inl, hσ]
  have key := referenceUV_limit_perm_of_geometric
    (referencePlanar_steinerWeight κ) (referencePlanar_steinerWeight_measurable κ)
    (referencePlanar_steinerWeight_one_le κ hκ) R
    (fun x => by rw [hRapply]; exact referencePlanar_steinerWeight_comp_equiv κ e x)
    (σ.sign : ℂ) (by rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h])
    (fun N => referencePlanar_coefficient (r := r+1) (Fin.elim0 : Fin 0 → Bool) α 0 N
        (finSumFinEquiv.symm ⟨0, by omega⟩))
    (fun N => referencePlanar_coefficient (r := r+1) (Fin.elim0 : Fin 0 → Bool)
        (α ∘ σ.symm) 0 N (finSumFinEquiv.symm ⟨0, by omega⟩))
    (fun N => by
      have h := referencePlanar_coefficient_perm (r := r+1)
        (Fin.elim0 : Fin 0 → Bool) α 0 N σ (finSumFinEquiv.symm ⟨0, by omega⟩)
      rw [hj] at h
      rw [h]
      congr 1)
    (μ f α r) (μ f (α ∘ σ.symm) r) (bound f r) (bound f r) (hbound f r) (hbound f r)
    (fun N => hlim f hf α r N) (fun N => hlim f hf (α ∘ σ.symm) r N)
  rw [key]
  congr 1

/-- Root-fixing antisymmetry persists after summation in the coupling. -/
theorem referencePlanar_uvLimitSum_perm_of_limit
    (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (bound : ℕ → ℕ → ℝ≥0∞) (hbound : ∀ f r, bound f r ≠ ⊤)
    (hlim : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (μ f α r - referencePlanar_coefficient (r := r+1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
        bound f r * (3 / 4 : ℝ≥0∞)^N)
    (g : ℂ) (hs : ∀ f α, (∑' r, ((g ^ (r + 1)) • μ f α r).variation Set.univ) ≠ ⊤)
    (n : ℕ) (α : Fin (n + 2) → Bool × Bool) (σ : Equiv.Perm (Fin (n + 2)))
    (hev : Even (n + 2)) (hσ : σ 0 = 0) :
    referenceUV_sumCoefficients (fun r => (g ^ (r + 1)) • μ (n + 2) (α ∘ σ.symm) r)
        (hs _ _) =
      (σ.sign : ℂ) • (referenceUV_sumCoefficients (fun r => (g ^ (r + 1)) • μ (n + 2) α r)
        (hs _ _)).map (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm) := by
  have hE : Measurable fun x : (Fin (n + 2) ⊕ Fin 0) → ℝ × ℝ =>
      x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm :=
    Measurable.of_eval fun i => measurable_pi_apply _
  refine referenceUV_sumCoefficients_smul_map _ _ _ _ _ _ hE (fun r => ?_)
  have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := hσ
  rw [referencePlanar_uvLimit_perm_of_limit κ hκ μ bound hbound hlim (n + 2)
    ⟨by omega, hev⟩ α r σ hσ0, VectorMeasure.map_smul, smul_comm]

/-- The label conversion preserves the root-fixing symmetry of the
summed planar endpoint on the mark chart. -/
theorem referencePlanar_uvLimitMarkMeasure_perm_of_limit
    (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (bound : ℕ → ℕ → ℝ≥0∞) (hbound : ∀ f r, bound f r ≠ ⊤)
    (hlim : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (μ f α r - referencePlanar_coefficient (r := r+1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
        bound f r * (3 / 4 : ℝ≥0∞)^N)
    (g : ℂ) (hs : ∀ f α, (∑' r, ((g ^ (r + 1)) • μ f α r).variation Set.univ) ≠ ⊤)
    (n : ℕ) (a : Fin (n + 2) → Fin 4) (σ : Equiv.Perm (Fin (n + 2))) (hσ : σ 0 = 0) :
    let ν := fun f α => referenceUV_sumCoefficients (fun r => (g ^ (r + 1)) • μ f α r) (hs f α)
    referenceTorus_uvLimitMarkMeasure ν n (a ∘ σ.symm) =
      (σ.sign : ℂ) • (referenceTorus_uvLimitMarkMeasure ν n a).map (fun x => x ∘ σ.symm) := by
  intro ν
  apply referenceTorus_uvLimitMarkMeasure_perm ν
  intro m α τ hev hτ
  exact referencePlanar_uvLimitSum_perm_of_limit κ hκ μ bound hbound hlim g hs m α τ hev hτ
  exact hσ

end TiltedIsing.Impl.RG

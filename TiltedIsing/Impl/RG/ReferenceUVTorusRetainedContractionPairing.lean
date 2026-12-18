-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFiniteContractionPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedShellStep
import Mathlib.Tactic

/-! # Test transfer through retained slots of restored torus coefficients

The incoming measures use the signed full-cell restoration. A
contraction projects surviving slots on that common cell. The two
disjoint enumerations say exactly where the output fermions and
sources occur in the independent incoming measures.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Project the selected fermions and all sources of the independent
incoming blocks onto their specified output slots. -/
@[expose] def referenceUV_torusRetainedSlots
    {b f q : ℕ} {f' q' : Fin b → ℕ}
    (s : ∀ i, Finset (Fin (f' i)))
    (e : Fin f ≃ Σ i, ↥(s i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :
    (Fin f ⊕ Fin q) → ℝ × ℝ :=
  Sum.elim (fun j => x (e j).1 (.inl (e j).2.val)) (fun j => x (t j).1 (.inr (t j).2))

theorem referenceUV_torusRetainedSlots_measurable
    {b f q : ℕ} {f' q' : Fin b → ℕ}
    (s : ∀ i, Finset (Fin (f' i)))
    (e : Fin f ≃ Σ i, ↥(s i)) (t : Fin q ≃ Σ i, Fin (q' i)) :
    Measurable (referenceUV_torusRetainedSlots s e t) :=
  Measurable.of_eval fun j => by
    rcases j with j | j
    · exact (measurable_pi_apply (Sum.inl (e j).2.val : Fin (f' (e j).1) ⊕ Fin (q' (e j).1))).comp (measurable_pi_apply (e j).1)
    · exact (measurable_pi_apply (Sum.inr (t j).2 : Fin (f' (t j).1) ⊕ Fin (q' (t j).1))).comp (measurable_pi_apply (t j).1)

/-- Every labeled output test enters exactly one incoming block. -/
theorem referenceUV_torusRetainedSlots_productTests
    {b f q : ℕ} {f' q' : Fin b → ℕ}
    (s : ∀ i, Finset (Fin (f' i))) (e : Fin f ≃ Σ i, ↥(s i))
    (t : Fin q ≃ Σ i, Fin (q' i))
    (ψ : Fin f → ℝ × ℝ → ℂ) (φ : Fin q → ℝ × ℝ → ℂ)
    (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :
    let y := referenceUV_torusRetainedSlots s e t x
    ((∏ j, ψ j (y (.inl j))) * ∏ j, φ j (y (.inr j))) =
      ∏ i, (∏ j : ↥(s i), ψ (e.symm ⟨i, j⟩) (x i (.inl j.val))) *
        ∏ j : Fin (q' i), φ (t.symm ⟨i, j⟩) (x i (.inr j)) := by
  classical
  intro y
  have he : (∏ j, ψ j (y (.inl j))) =
      ∏ i, ∏ j : ↥(s i), ψ (e.symm ⟨i,j⟩) (x i (.inl j.val)) := by
    rw [← Fintype.prod_sigma']
    exact Fintype.prod_equiv e _ _ (fun j => by simp [y, referenceUV_torusRetainedSlots])
  have ht : (∏ j, φ j (y (.inr j))) =
      ∏ i, ∏ j : Fin (q' i), φ (t.symm ⟨i,j⟩) (x i (.inr j)) := by
    rw [← Fintype.prod_sigma']
    exact Fintype.prod_equiv t _ _ (fun j => by simp [y, referenceUV_torusRetainedSlots])
  rw [Finset.prod_mul_distrib, he, ht]

/-- A finite family of compatible retained-slot choices transfers from
the weighted pushforwards of actual restored upper-band coefficients to
the connected cumulants of separately paired block insertions. Each
choice can have its own number of blocks and its own slot counts. -/
theorem referenceUV_torusRetainedContractions_pair_of_integrable
    {A : Type*} {f q n d : ℕ} (s : Finset A) (w : A → ℝ) (b : A → ℕ)
    (r' q' f' : ∀ a, Fin (b a) → ℕ) [∀ a i, Nonempty (Fin (r' a i+q' a i))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ∀ a i, Fin (q' a i) → Bool) (α : ∀ a i, Fin (f' a i) → Bool × Bool)
    (j : ∀ a i, Fin (f' a i) ⊕ Fin (q' a i))
    (R : ∀ a i, Finset (Fin (f' a i))) (e : ∀ a, Fin f ≃ Σ i, ↥(R a i))
    (t : ∀ a, Fin q ≃ Σ i, Fin (q' a i))
    (C : Matrix (Fin n) (Fin n) ℂ)
    (V : ∀ a i, ((Fin (f' a i) ⊕ Fin (q' a i)) → ℝ × ℝ) → GaussianExternalAlgebra n d)
    (read : A → Algebra d →ₗ[ℂ] ℂ)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ (GaussianExternalAlgebra n d))
    (ψ : Fin f → ℝ × ℝ → ℂ) (φ : Fin q → ℝ × ℝ → ℂ)
    (hψ : ∀ l, Measurable (ψ l)) (hφ : ∀ l, Measurable (φ l))
    (bψ : ∀ l x, ‖ψ l x‖ ≤ 1) (bφ : ∀ l x, ‖φ l x‖ ≤ 1) :
    let μ := fun a i => referenceUV_torusRestoredCoefficient (r := r' a i)
      L hL v (χ a i) (α a i) M h N (j a i)
    let keep := fun a => referenceUV_torusRetainedSlots (R a) (e a) (t a)
    let g := fun y : (Fin f ⊕ Fin q) → ℝ × ℝ =>
      (∏ l, ψ l (y (.inl l))) * ∏ l, φ l (y (.inr l))
    let F := fun a i (x : (Fin (f' a i) ⊕ Fin (q' a i)) → ℝ × ℝ) =>
      (∏ l : ↥(R a i), ψ ((e a).symm ⟨i, l⟩) (x (.inl l.val))) *
        ∏ l : Fin (q' a i), φ ((t a).symm ⟨i, l⟩) (x (.inr l))
    let τ := fun a => referenceUV_coefficientProduct (μ a)
    let D := fun a x => read a (gaussianCovarianceJointCumulant C (fun i => V a i (x i)))
    (∀ a ∈ s, ∀ i l, (μ a i).Integrable (fun x => F a i x • basis.coord l (V a i x))) →
    (∀ a ∈ s, (τ a).Integrable (D a)) →
    (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ a ∈ s, w a •
      ((τ a).withDensity (D a) (ContinuousLinearMap.mul ℝ ℂ)).map (keep a)]) =
      ∑ a ∈ s, (w a : ℂ) * read a (gaussianCovarianceJointCumulant C (fun i =>
        ∑ l, (∫ᵛ x, F a i x • basis.coord l (V a i x)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ a i]) • basis l)) := by
  classical
  intro μ keep g F τ D hV hD
  have (a : A) (i : Fin (b a)) : IsFiniteMeasure (μ a i).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv (χ a i) (α a i) M h N (j a i)
  have hg : Measurable g :=
    (Finset.measurable_prod _ fun l _ => (hψ l).comp
      (measurable_pi_apply (Sum.inl l : Fin f ⊕ Fin q))).mul
      (Finset.measurable_prod _ fun l _ => (hφ l).comp
        (measurable_pi_apply (Sum.inr l : Fin f ⊕ Fin q)))
  have hbound (y) : ‖g y‖ ≤ 1 := by
    simp only [g, norm_mul, norm_prod]
    exact mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => bψ l _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => bφ l _)
  exact referenceUV_finiteContractions_complexPair_cumulant s w b μ C V read basis keep
    (fun a _ => referenceUV_torusRetainedSlots_measurable (R a) (e a) (t a))
    g hg 1 hbound F
    (fun a _ x => referenceUV_torusRetainedSlots_productTests (R a) (e a) (t a) ψ φ x) hV hD

end TiltedIsing.Impl.RG

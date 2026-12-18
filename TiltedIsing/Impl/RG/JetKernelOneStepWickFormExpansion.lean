-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickAbsolute
import Mathlib.Tactic

/-!
# Exact signed expansion of the full ordered form

The occurrence reindexing retains all output field labels, all
derivative labels and all integrated positions. Absolute convergence
of the individual connected matchings justifies every exchange.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- External words and internal labelled positions are independent
coordinates of the unrestricted complete occurrence configuration. -/
@[expose] def jetWickExternalEquiv {L X : Type*} {q n : ℕ} :
    (((Fin n → L) × (Fin n → X)) × (Fin (q + q) → L × X)) ≃
      (Fin (q + q + n) → L × X) where
  toFun v := jetKernelOneStepOccurrences v.2 v.1.1 v.1.2
  invFun v := ((fun i => (v (Fin.natAdd (q + q) i)).1,
    fun i => (v (Fin.natAdd (q + q) i)).2),
    fun i => v (Fin.castAdd n i))
  left_inv v := by
    rcases v with ⟨⟨α, x⟩, z⟩
    simp [jetKernelOneStepOccurrences]
  right_inv v := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [jetKernelOneStepOccurrences]
    · simp [jetKernelOneStepOccurrences]

private theorem summable_outer_slice {A X Z : Type*} (T : A → X → Z → ℂ)
    (h : Summable (fun v : (A × X) × Z => T v.1.1 v.1.2 v.2)) (α : A) :
    Summable (fun v : X × Z => T α v.1 v.2) := by
  let e : X × Z → (A × X) × Z := fun v => ((α, v.1), v.2)
  have he : Function.Injective e := fun _ _ hv =>
    Prod.ext (congrArg (fun u : (A × X) × Z => u.1.2) hv)
      (congrArg (fun u : (A × X) × Z => u.2) hv)
  exact h.comp_injective he

private theorem tsum_occurrence_coordinates {A X Z : Type*} [Fintype A] (T : A → X → Z → ℂ)
    (h : Summable (fun v : (A × X) × Z => T v.1.1 v.1.2 v.2)) :
    (∑ α, ∑' x, ∑' z, T α x z) = ∑' v : (A × X) × Z, T v.1.1 v.1.2 v.2 := by
  let e := Equiv.prodAssoc A X Z
  rw [← e.symm.tsum_eq]
  have hh := h.comp_injective e.symm.injective
  change Summable (fun v : A × X × Z => T v.1 v.2.1 v.2.2) at hh
  change (∑ α, ∑' x, ∑' z, T α x z) = ∑' v : A × X × Z, T v.1 v.2.1 v.2.2
  rw [hh.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro α _
  exact (summable_outer_slice T h α).tsum_prod.symm

/-- The unalternated ordered contraction, tested against all external
jet labels, equals its finite signed Wick sum in complete occurrence
coordinates. The normalization here is the external factorial of the
low form and the exact datum factorial conversion. -/
theorem jetWickOrderedForm_summable_and_eq_matching_sum
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {R : ℝ} (φ : JetLowFamily R (n + 2))
    (h : ∀ σ, Summable (fun v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ) =>
      ‖jetWickMatchingTerm a g K σ v * ∏ i : Fin (n + 2), φ.jetValue i
         (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2‖)) :
    (∀ α : Fin (n + 2) → JetLeg,
      Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
        jetKernelOneStepNormalizedContraction a g K α x * ∏ i, φ.jetValue i (α i) (x i))) ∧
    (((Nat.factorial (n + 2) : ℂ)⁻¹ *
      ∑ α : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → ℤ × ℤ,
        jetKernelOneStepNormalizedContraction a g K α x *
          ∏ i, φ.jetValue i (α i) (x i)) =
      ((Nat.factorial (n + 2) : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a * a.wickSign) *
        ∑ σ : Equiv.Perm (Fin q),
          ∑' v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ),
            jetWickMatchingTerm a g K σ v * ∏ i : Fin (n + 2), φ.jetValue i
              (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2) := by
  let F (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :=
    ∏ i, φ.jetValue i (α i) (x i)
  let T σ α x z := jetWickMatchingTerm a g K σ (jetKernelOneStepOccurrences z α x) * F α x
  let e := jetWickExternalEquiv (L := JetLeg) (X := ℤ × ℤ) (q := q) (n := n + 2)
  have hs (σ : Equiv.Perm (Fin q)) : Summable (fun v :
      (((Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)) × (Fin (q + q) → JetLeg × (ℤ × ℤ))) =>
        T σ v.1.1 v.1.2 v.2) := by
    have hh := (h σ).of_norm.comp_injective e.injective
    simpa only [T, F, e, Function.comp_def, jetWickExternalEquiv, Equiv.coe_fn_mk,
      jetKernelOneStepOccurrences, Fin.append_right] using hh
  have hα (σ : Equiv.Perm (Fin q)) (α : Fin (n + 2) → JetLeg) :=
    summable_outer_slice (T σ) (hs σ) α
  have heq (σ : Equiv.Perm (Fin q)) :
      (∑ α : Fin (n + 2) → JetLeg, ∑' x, ∑' z, T σ α x z) =
        ∑' v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ),
          jetWickMatchingTerm a g K σ v * ∏ i : Fin (n + 2), φ.jetValue i
            (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2 := by
    rw [← e.tsum_eq]
    simpa only [e, jetWickExternalEquiv, Equiv.coe_fn_mk, T, F,
      jetKernelOneStepOccurrences, Fin.append_right] using tsum_occurrence_coordinates (T σ) (hs σ)
  have hterm (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
      jetKernelOneStepNormalizedContraction a g K α x * F α x =
        (jetKernelOneStepDatumNormalization a * a.wickSign) *
          ∑ σ : Equiv.Perm (Fin q), ∑' z, T σ α x z := by
    unfold jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
    rw [mul_assoc, ← tsum_mul_right]
    have ht (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
        jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) * F α x =
          a.wickSign * ∑ σ : Equiv.Perm (Fin q), T σ α x z := by
      simp only [jetKernelOneStep_cumulant_eq_wick_graph_sum a heven,
        T, jetWickMatchingTerm, jetKernelOneStepOccurrences, Fin.append_left,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    simp_rw [ht, tsum_mul_left]
    rw [Summable.tsum_finsetSum (fun σ _ => (hα σ α).prod_factor x), mul_assoc]
  refine ⟨?_, ?_⟩
  · intro α
    change Summable (fun x => jetKernelOneStepNormalizedContraction a g K α x * F α x)
    simp_rw [hterm]
    have hsumm : Summable (fun x => ∑ σ : Equiv.Perm (Fin q), ∑' z, T σ α x z) :=
      summable_sum (fun σ _ => (hα σ α).prod)
    exact hsumm.mul_left _
  · change ((Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ α, ∑' x,
      jetKernelOneStepNormalizedContraction a g K α x * F α x) = _
    simp_rw [hterm, tsum_mul_left, ← Finset.mul_sum]
    have hsum (α : Fin (n + 2) → JetLeg) :
        (∑' x, ∑ σ : Equiv.Perm (Fin q), ∑' z, T σ α x z) =
          ∑ σ : Equiv.Perm (Fin q), ∑' x, ∑' z, T σ α x z :=
      Summable.tsum_finsetSum (fun σ _ => (hα σ α).prod)
    simp_rw [hsum]
    rw [Finset.sum_comm]
    simp_rw [heq]
    ring

end TiltedIsing.Impl.RG

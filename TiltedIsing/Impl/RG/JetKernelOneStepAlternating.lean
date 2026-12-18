-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCovariance
public import TiltedIsing.Impl.RG.JetKernelOneStepLocal
import Mathlib.Tactic

/-!
# Alternating output kernels and abstract carrier preservation

 Antisymmetrization is performed on the
signed ordered kernel, before any norms. The charge and translation
laws proved for the actual contraction pass through this projection.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The normalized alternating projection of an ordered kernel. -/
@[expose] noncomputable def jetKernelOneStepAlternating {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
    (Equiv.Perm.sign π : ℂ) * K (α ∘ π) (x ∘ π)

/-- The normalized projection has the exact exterior permutation sign. -/
theorem jetKernelOneStepAlternating_comp {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    jetKernelOneStepAlternating K (α ∘ σ) (x ∘ σ) =
      (Equiv.Perm.sign σ : ℂ) * jetKernelOneStepAlternating K α x := by
  unfold jetKernelOneStepAlternating
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Int.cast_mul, Units.val_mul,
    Equiv.Perm.coe_mul, Function.comp_def]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]

/-- Projection preserves zero on nonconserving label sectors. -/
theorem jetKernelOneStepAlternating_charge_support
    {L X D : Type*} [AddCommGroup D] {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ) (charge : L → D)
    (hK : ∀ α x, (∑ i, charge (α i)) ≠ 0 → K α x = 0)
    (α : Fin n → L) (x : Fin n → X) (hα : ∑ i, charge (α i) ≠ 0) :
    jetKernelOneStepAlternating K α x = 0 := by
  unfold jetKernelOneStepAlternating
  have hz (π : Equiv.Perm (Fin n)) : K (α ∘ π) (x ∘ π) = 0 := by
    apply hK
    simpa only [Function.comp_apply, Equiv.sum_comp π (fun j => charge (α j))] using hα
  simp only [hz, mul_zero, Finset.sum_const_zero]

/-- Projection preserves the complete external character exactly. -/
theorem jetKernelOneStepAlternating_translate
    {L X : Type*} [AddCommGroup X] {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ) (t : X) (phase : L → ℂ)
    (hK : ∀ α x, K α (fun i => x i + t) = K α x * ∏ i, phase (α i))
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating K α (fun i => x i + t) =
      jetKernelOneStepAlternating K α x * ∏ i, phase (α i) := by
  unfold jetKernelOneStepAlternating
  have hh (π : Equiv.Perm (Fin n)) :
      K (α ∘ π) ((fun i => x i + t) ∘ π) =
        K (α ∘ π) (x ∘ π) * ∏ i, phase (α i) := by
    simpa only [Function.comp_def, Equiv.prod_comp π (fun i => phase (α i))] using
      hK (α ∘ π) (x ∘ π)
  simp only [hh, ← mul_assoc, ← Finset.sum_mul]

/-- Even complete inputs leave an even external word after paired
contraction. This is derived from the actual occurrence partition. -/
theorem jetKernelOneStep_output_even {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) : Even n := by
  let k : Fin s → ℕ := fun i => (heven i).choose
  have hk (i : Fin s) : (a.words i).length = k i + k i := (heven i).choose_spec
  have hsum : (∑ i, (a.words i).length) = q + q + n := by
    simpa using jetKernelOneStep_sum_occurrences a (fun _ => (1 : ℕ))
  simp_rw [hk, Finset.sum_add_distrib] at hsum
  exact ⟨(∑ i, k i) - q, by omega⟩

/-- Normalized and alternating signed selected kernel. Branching `1/s!`
and field normalization are scalar factors and can be inserted afterwards. -/
@[expose] noncomputable def jetKernelOneStepAlternatingContraction
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) :=
  jetKernelOneStepAlternating (jetKernelOneStepNormalizedContraction a g K)

/-- The abstract statement for an actual selected datum, followed by
normalized antisymmetrization. The four conclusions are evenness,
antisymmetry (C1), additive charge support (C2), and the translation
character (C3). `hKc`, `hKt` are input carrier laws, while `hgc`, `hgt`,
`hgp` are the pairing's charge and translation laws. No output property
is supplied as a premise. The character is stated for each translation,
so arbitrary Fermi characters and abstract derivative labels are allowed. -/
theorem jetKernelOneStep_algebraic_preservation
    {L X D : Type*} [AddCommGroup X] [AddCommGroup D]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (charge : L → D) (phase : X → L → ℂ)
    (hgc : ∀ l m, g l m ≠ 0 → charge l.1 + charge m.1 = 0)
    (hgt : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (hgp : ∀ t l m, g l m ≠ 0 → phase t l.1 * phase t m.1 = 1)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hKc : ∀ i α x, K i α x ≠ 0 → ∑ j, charge (α j) = 0)
    (hKt : ∀ t i α x, K i α (fun j => x j + t) = K i α x * ∏ j, phase t (α j)) :
    let C := jetKernelOneStepAlternatingContraction a g K
    Even n ∧
      (∀ α x (π : Equiv.Perm (Fin n)),
        C (α ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * C α x) ∧
      (∀ α x, (∑ j, charge (α j)) ≠ 0 → C α x = 0) ∧
      (∀ t α x, C α (fun j => x j + t) = C α x * ∏ j, phase t (α j)) := by
  refine ⟨jetKernelOneStep_output_even a heven,
    jetKernelOneStepAlternating_comp _, ?_, ?_⟩
  · apply jetKernelOneStepAlternating_charge_support
    intro α x hα
    unfold jetKernelOneStepNormalizedContraction
    rw [jetKernelOneStepContraction_charge_support a heven g charge hgc K hKc α x hα,
      mul_zero]
  · intro t
    apply jetKernelOneStepAlternating_translate
    intro α x
    unfold jetKernelOneStepNormalizedContraction
    rw [jetKernelOneStepContraction_translate a heven g t (phase t)
      (hgt t) (hgp t) K (hKt t)]
    ring

/-- Exact carrier laws survive the datum sum. This is the abstract
passage from the selected contractions to `T_g`: the same signed sum
is used on each side, and multiplication by its external character
commutes with that sum. Absolute convergence is supplied separately; it is not needed for these algebraic identities. -/
theorem jetKernelOneStep_algebraic_tsum
    {L X D I : Type*} [AddCommGroup X] [AddCommGroup D] {n : ℕ}
    (C : I → (Fin n → L) → (Fin n → X) → ℂ)
    (charge : L → D) (phase : X → L → ℂ)
    (ha : ∀ i α x (π : Equiv.Perm (Fin n)),
      C i (α ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * C i α x)
    (hc : ∀ i α x, (∑ j, charge (α j)) ≠ 0 → C i α x = 0)
    (ht : ∀ i t α x, C i α (fun j => x j + t) = C i α x * ∏ j, phase t (α j)) :
    let K := fun α x => ∑' i, C i α x
    (∀ α x (π : Equiv.Perm (Fin n)),
      K (α ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * K α x) ∧
      (∀ α x, (∑ j, charge (α j)) ≠ 0 → K α x = 0) ∧
      (∀ t α x, K α (fun j => x j + t) = K α x * ∏ j, phase t (α j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α x π
    simp only [ha, tsum_mul_left]
  · intro α x hα
    simp only [hc _ _ _ hα, tsum_zero]
  · intro t α x
    simp only [ht, tsum_mul_right]

/-- Antisymmetrization preserves on-site support exactly, so the local
self-contraction support theorem also applies to the alternating output. -/
theorem jetKernelOneStepAlternating_onSite {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ)
    (hK : JetKernelOneStepOnSite K) :
    JetKernelOneStepOnSite (jetKernelOneStepAlternating K) := by
  intro α x hx
  obtain ⟨i, j, hij⟩ := hx
  unfold jetKernelOneStepAlternating
  have hz (π : Equiv.Perm (Fin n)) : K (α ∘ π) (x ∘ π) = 0 := by
    apply hK
    refine ⟨π.symm i, π.symm j, ?_⟩
    simpa only [Function.comp_apply, π.apply_symm_apply] using hij
  simp only [hz, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG

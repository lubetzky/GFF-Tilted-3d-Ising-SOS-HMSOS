-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointMoments
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic

/-! # From support coefficients to alternating ordered coefficients

The ordered expansion uses the signed coefficient of
an exterior word, rather than the unsigned coefficient of its support.
The construction below keeps that sign and kills repeated occurrences.
These are algebraic helpers; they are not the endpoint-verification node.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {X : Type*} [LinearOrder X]

/-- Coordinate basis of the free exterior algebra on occurrences. Its
order must be the order used for the support coefficients. -/
@[expose] noncomputable def initialEndpoint_exteriorBasis :
    Module.Basis (Finset X) ℂ (ExteriorAlgebra ℂ (X →₀ ℂ)) :=
  (Finsupp.basisSingleOne : Module.Basis X ℂ (X →₀ ℂ)).ExteriorAlgebra

/-- The exterior word of an ordered occurrence tuple. -/
@[expose] noncomputable def initialEndpoint_word {n : ℕ} (v : Fin n → X) :
    ExteriorAlgebra ℂ (X →₀ ℂ) :=
  ExteriorAlgebra.ιMulti ℂ n ((Finsupp.basisSingleOne : Module.Basis X ℂ (X →₀ ℂ)) ∘ v)

/-- The exact fermionic ordering sign. It is zero on repeated occurrences. -/
@[expose] noncomputable def initialEndpoint_orderingSign {n : ℕ} (v : Fin n → X) : ℂ :=
  initialEndpoint_exteriorBasis.repr (initialEndpoint_word v) (Finset.univ.image v)

/-- Lift an exterior support coefficient to its ordered coefficient.
No factorial is inserted: the ordered expansion itself has `1/n!`. -/
@[expose] noncomputable def initialEndpoint_orderedSupport
    (K : Finset X → ℂ) {n : ℕ} (v : Fin n → X) : ℂ :=
  initialEndpoint_orderingSign v * K (Finset.univ.image v)

/-- Reindexing a tuple leaves its occurrence support unchanged. -/
theorem initialEndpoint_support_reindex {n : ℕ} (v : Fin n → X)
    (σ : Equiv.Perm (Fin n)) :
    Finset.univ.image (v ∘ σ) = Finset.univ.image v := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σ.symm i, by simp⟩

/-- The signed support lift is alternating under every permutation. -/
theorem initialEndpoint_orderedSupport_reindex (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    initialEndpoint_orderedSupport K (v ∘ σ) =
      (σ.sign : ℂ) * initialEndpoint_orderedSupport K v := by
  have hw : initialEndpoint_word (v ∘ σ) =
      (σ.sign : ℂ) • initialEndpoint_word v := by
    unfold initialEndpoint_word
    rw [← Function.comp_assoc, AlternatingMap.map_perm]
    simp only [Units.smul_def, Int.cast_smul_eq_zsmul]
  simp only [initialEndpoint_orderedSupport, initialEndpoint_orderingSign,
    initialEndpoint_support_reindex, hw, map_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_assoc]

/-- In particular, simultaneous exchange of labels and positions changes
only the fermionic sign. -/
theorem initialEndpoint_orderedSupport_swap (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (i j : Fin n) (hij : i ≠ j) :
    initialEndpoint_orderedSupport K (v ∘ Equiv.swap i j) =
      -initialEndpoint_orderedSupport K v := by
  rw [initialEndpoint_orderedSupport_reindex, Equiv.Perm.sign_swap hij]
  simp

/-- Repeated occurrences vanish, including distinct tuple slots at the
same physical field occurrence. -/
theorem initialEndpoint_orderedSupport_repeated (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (hv : ¬ Function.Injective v) :
    initialEndpoint_orderedSupport K v = 0 := by
  have hw : initialEndpoint_word v = 0 :=
    AlternatingMap.map_eq_zero_of_not_injective _ _
      (fun h => hv (Function.Injective.of_comp h))
  simp [initialEndpoint_orderedSupport, initialEndpoint_orderingSign, hw]

/-- For distinct occurrences the ordering factor is an actual permutation
sign, with no loss depending on degree or range. -/
theorem initialEndpoint_orderingSign_isSign {n : ℕ} (v : Fin n → X)
    (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin n),
      initialEndpoint_orderingSign v = (σ.sign : ℂ) := by
  have hcard : (Finset.univ.image v).card = n := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
  let σ : Equiv.Perm (Fin n) :=
    (Finset.orderIsoOfFin (Finset.univ.image v) hcard).toEquiv.trans
      ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective v hv).symm)
  have hs : initialEndpoint_word (v ∘ σ) =
      initialEndpoint_exteriorBasis (Finset.univ.image v) := by
    rw [initialEndpoint_exteriorBasis, ExteriorAlgebra.basis_apply_ofCard _ hcard,
      ExteriorAlgebra.ιMulti_family]
    unfold initialEndpoint_word
    apply congrArg (fun w : Fin n → (X →₀ ℂ) => ExteriorAlgebra.ιMulti ℂ n w)
    funext i
    apply congrArg ((Finsupp.basisSingleOne : Module.Basis X ℂ (X →₀ ℂ)) : X → (X →₀ ℂ))
    simp [σ, Equiv.apply_ofInjective_symm]
    rfl
  have hw : initialEndpoint_word (v ∘ σ) =
      (σ.sign : ℂ) • initialEndpoint_word v := by
    unfold initialEndpoint_word
    rw [← Function.comp_assoc, AlternatingMap.map_perm]
    simp only [Units.smul_def, Int.cast_smul_eq_zsmul]
  have he := congrArg (fun z => initialEndpoint_exteriorBasis.repr z
    (Finset.univ.image v)) (hw.symm.trans hs)
  have he' : (σ.sign : ℂ) * initialEndpoint_orderingSign v = 1 := by
    simpa [initialEndpoint_orderingSign] using he
  refine ⟨σ, ?_⟩
  have hsq : (σ.sign : ℂ) * (σ.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or (σ.sign) with h | h <;> simp [h]
  calc
    initialEndpoint_orderingSign v =
        ((σ.sign : ℂ) * (σ.sign : ℂ)) * initialEndpoint_orderingSign v := by rw [hsq, one_mul]
    _ = (σ.sign : ℂ) := by rw [mul_assoc, he', mul_one]

/-- Taking absolute values removes precisely the ordering sign, and
nothing else. This is the pointwise support-to-ordered norm conversion. -/
theorem initialEndpoint_orderedSupport_norm (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) :
    ‖initialEndpoint_orderedSupport K v‖ =
      if Function.Injective v then ‖K (Finset.univ.image v)‖ else 0 := by
  split_ifs with hv
  · obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign v hv
    have hn : ‖(σ.sign : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (σ.sign) with h | h <;> simp [h]
    unfold initialEndpoint_orderedSupport
    rw [norm_mul, hσ, hn, one_mul]
  · rw [initialEndpoint_orderedSupport_repeated K v hv, norm_zero]

/-- On distinct occurrences, multiplying the signed ordered coefficient
by its word gives the original support monomial with its original sign. -/
theorem initialEndpoint_orderedSupport_word (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (hv : Function.Injective v) :
    initialEndpoint_orderedSupport K v • initialEndpoint_word v =
      K (Finset.univ.image v) • initialEndpoint_exteriorBasis (Finset.univ.image v) := by
  have hcard : (Finset.univ.image v).card = n := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
  let σ : Equiv.Perm (Fin n) :=
    (Finset.orderIsoOfFin (Finset.univ.image v) hcard).toEquiv.trans
      ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective v hv).symm)
  have hs : initialEndpoint_word (v ∘ σ) =
      initialEndpoint_exteriorBasis (Finset.univ.image v) := by
    rw [initialEndpoint_exteriorBasis, ExteriorAlgebra.basis_apply_ofCard _ hcard,
      ExteriorAlgebra.ιMulti_family]
    unfold initialEndpoint_word
    apply congrArg (fun w : Fin n → (X →₀ ℂ) => ExteriorAlgebra.ιMulti ℂ n w)
    funext i
    apply congrArg ((Finsupp.basisSingleOne : Module.Basis X ℂ (X →₀ ℂ)) : X → (X →₀ ℂ))
    simp [σ, Equiv.apply_ofInjective_symm]
    rfl
  have hw : initialEndpoint_word (v ∘ σ) =
      (σ.sign : ℂ) • initialEndpoint_word v := by
    unfold initialEndpoint_word
    rw [← Function.comp_assoc, AlternatingMap.map_perm]
    simp only [Units.smul_def, Int.cast_smul_eq_zsmul]
  have he : initialEndpoint_orderingSign v = (σ.sign : ℂ) := by
    have h := congrArg (fun z => initialEndpoint_exteriorBasis.repr z
      (Finset.univ.image v)) (hw.symm.trans hs)
    have h' : (σ.sign : ℂ) * initialEndpoint_orderingSign v = 1 := by
      simpa [initialEndpoint_orderingSign] using h
    rcases Int.units_eq_one_or (σ.sign) with hσ | hσ
    · simpa [hσ] using h'
    · simpa [hσ] using congrArg Neg.neg h'
  rw [initialEndpoint_orderedSupport, he, mul_comm, mul_smul, ← hw, hs]

/-- Summing all orderings and dividing by `n!` recovers one copy of the
original monomial. This verifies the normalization. -/
theorem initialEndpoint_orderedSupport_factorial (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (hv : Function.Injective v) :
    ((Nat.factorial n : ℂ)⁻¹) •
        (∑ σ : Equiv.Perm (Fin n),
          initialEndpoint_orderedSupport K (v ∘ σ) • initialEndpoint_word (v ∘ σ)) =
      K (Finset.univ.image v) • initialEndpoint_exteriorBasis (Finset.univ.image v) := by
  have hterm (σ : Equiv.Perm (Fin n)) :
      initialEndpoint_orderedSupport K (v ∘ σ) • initialEndpoint_word (v ∘ σ) =
        K (Finset.univ.image v) • initialEndpoint_exteriorBasis (Finset.univ.image v) := by
    rw [initialEndpoint_orderedSupport_word K (v ∘ σ) (hv.comp σ.injective),
      initialEndpoint_support_reindex]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hf : (Nat.factorial n : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]

/-- Extend a permutation of nonroot slots by fixing the root. -/
@[expose] def initialEndpoint_tailPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv k).trans ((Equiv.optionCongr σ).trans (finSuccEquiv k).symm)

/-- The nonroot factorial removes precisely the nonroot orderings in the
absolute spatial sum, without any degree or range loss. -/
theorem initialEndpoint_orderedSupport_rootFactorial (K : Finset X → ℂ)
    {k : ℕ} (v : Fin (k + 1) → X) (hv : Function.Injective v) :
    (∑ σ : Equiv.Perm (Fin k),
      ‖initialEndpoint_orderedSupport K (v ∘ initialEndpoint_tailPerm σ)‖) /
          (Nat.factorial k : ℝ) = ‖K (Finset.univ.image v)‖ := by
  have hterm (σ : Equiv.Perm (Fin k)) :
      ‖initialEndpoint_orderedSupport K (v ∘ initialEndpoint_tailPerm σ)‖ =
        ‖K (Finset.univ.image v)‖ := by
    rw [initialEndpoint_orderedSupport_norm,
      if_pos (hv.comp (initialEndpoint_tailPerm σ).injective), initialEndpoint_support_reindex]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  exact mul_div_cancel_left₀ _ hf

end TiltedIsing.Impl.RG

/-!
## Statement — internal OrderedSupport helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_support_reindex {n : ℕ} (v : Fin n → X)
    (σ : Equiv.Perm (Fin n)) :
    Finset.univ.image (v ∘ σ) = Finset.univ.image v

theorem initialEndpoint_orderedSupport_reindex (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    initialEndpoint_orderedSupport K (v ∘ σ) =
      (σ.sign : ℂ) * initialEndpoint_orderedSupport K v

theorem initialEndpoint_orderedSupport_swap (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (i j : Fin n) (hij : i ≠ j) :
    initialEndpoint_orderedSupport K (v ∘ Equiv.swap i j) =
      -initialEndpoint_orderedSupport K v

theorem initialEndpoint_orderedSupport_repeated (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (hv : ¬ Function.Injective v) :
    initialEndpoint_orderedSupport K v = 0

theorem initialEndpoint_orderingSign_isSign {n : ℕ} (v : Fin n → X)
    (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin n),
      initialEndpoint_orderingSign v = (σ.sign : ℂ)

theorem initialEndpoint_orderedSupport_norm (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) :
    ‖initialEndpoint_orderedSupport K v‖ =
      if Function.Injective v then ‖K (Finset.univ.image v)‖ else 0

theorem initialEndpoint_orderedSupport_word (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (hv : Function.Injective v) :
    initialEndpoint_orderedSupport K v • initialEndpoint_word v =
      K (Finset.univ.image v) • initialEndpoint_exteriorBasis (Finset.univ.image v)

theorem initialEndpoint_orderedSupport_factorial (K : Finset X → ℂ)
    {n : ℕ} (v : Fin n → X) (hv : Function.Injective v) :
    ((Nat.factorial n : ℂ)⁻¹) •
        (∑ σ : Equiv.Perm (Fin n),
          initialEndpoint_orderedSupport K (v ∘ σ) • initialEndpoint_word (v ∘ σ)) =
      K (Finset.univ.image v) • initialEndpoint_exteriorBasis (Finset.univ.image v)

theorem initialEndpoint_orderedSupport_rootFactorial (K : Finset X → ℂ)
    {k : ℕ} (v : Fin (k + 1) → X) (hv : Function.Injective v) :
    (∑ σ : Equiv.Perm (Fin k),
      ‖initialEndpoint_orderedSupport K (v ∘ initialEndpoint_tailPerm σ)‖) /
          (Nat.factorial k : ℝ) = ‖K (Finset.univ.image v)‖
```

- K is a coefficient in the fixed exterior basis on X; the ambient assumptions are `X : Type*` and `[LinearOrder X]`.
- The actual fermionic signs, exterior repetitions, permutation multiplicity and both factorials are retained.
-/

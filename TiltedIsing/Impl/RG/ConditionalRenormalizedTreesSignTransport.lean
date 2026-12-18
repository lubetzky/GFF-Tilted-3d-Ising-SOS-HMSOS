-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedNorm
import Mathlib.Tactic

/-! # Exterior sign cancellation under physical bijections

A bijection of physical sites changes both the basis
coordinate and the ordered word by the same exterior sign.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
variable [LinearOrder FieldOccurrence]

/-- Generator transport induced by an occurrence bijection. -/
@[expose] noncomputable def initialEndpoint_occurrenceMap (f : FieldOccurrence ≃ FieldOccurrence) :
    (FieldOccurrence →₀ ℂ) →ₗ[ℂ] (FieldOccurrence →₀ ℂ) :=
  (Finsupp.basisSingleOne : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ)).constr ℂ
    (fun x => Finsupp.single (f x) 1)

/-- The actual word transports without changing its slot order. -/
theorem initialEndpoint_occurrenceMap_word (f : FieldOccurrence ≃ FieldOccurrence) {n : ℕ} (v : Fin n → FieldOccurrence) :
    ExteriorAlgebra.map (initialEndpoint_occurrenceMap f) (initialEndpoint_word v) =
      initialEndpoint_word (f ∘ v) := by
  rw [initialEndpoint_word, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  exact Module.Basis.constr_basis _ _ _ (v i)

/-- Canonical increasing tuple of one physical support. -/
@[expose] noncomputable def initialEndpoint_supportTuple (S : Finset FieldOccurrence) : Fin S.card → FieldOccurrence :=
  S.orderEmbOfFin rfl

theorem initialEndpoint_supportTuple_image (S : Finset FieldOccurrence) :
    Finset.univ.image (initialEndpoint_supportTuple S) = S := by
  have h := Finset.image_orderEmbOfFin_univ S rfl
  ext x
  have he := congrArg (fun U : Finset FieldOccurrence => x ∈ U) h
  simp only [initialEndpoint_supportTuple, Finset.mem_image, Finset.mem_univ, true_and] at he ⊢
  exact Eq.to_iff he

/-- Exact sign of transporting a basis support by a physical bijection. -/
@[expose] noncomputable def initialEndpoint_transportSign (f : FieldOccurrence ≃ FieldOccurrence) (S : Finset FieldOccurrence) : ℂ :=
  initialEndpoint_orderingSign (f ∘ initialEndpoint_supportTuple S)

/-- Transport of a basis monomial, with its complete exterior sign. -/
theorem initialEndpoint_occurrenceMap_basis (f : FieldOccurrence ≃ FieldOccurrence) (S : Finset FieldOccurrence) :
    ExteriorAlgebra.map (initialEndpoint_occurrenceMap f) (initialEndpoint_exteriorBasis S) =
      initialEndpoint_transportSign f S • initialEndpoint_exteriorBasis (S.image f) := by
  have hw : initialEndpoint_exteriorBasis S = initialEndpoint_word (initialEndpoint_supportTuple S) := by
    rw [initialEndpoint_exteriorBasis, ExteriorAlgebra.basis_apply_ofCard _
      (rfl : S.card = S.card), ExteriorAlgebra.ιMulti_family]
    unfold initialEndpoint_word initialEndpoint_supportTuple
    congr 1
  rw [hw, initialEndpoint_occurrenceMap_word, initialEndpoint_word_eq_signedBasis]
  · rw [show Finset.univ.image (f ∘ initialEndpoint_supportTuple S) = S.image f by
      rw [← Finset.image_image, initialEndpoint_supportTuple_image]]
    rfl
  · exact f.injective.comp (S.orderEmbOfFin rfl).injective

/-- Transport changes the ordering factor of any word by precisely the
same sign as its support coordinate. -/
theorem initialEndpoint_orderingSign_transport (f : FieldOccurrence ≃ FieldOccurrence) {n : ℕ} (v : Fin n → FieldOccurrence)
    (hv : Function.Injective v) :
    initialEndpoint_orderingSign (f ∘ v) =
      initialEndpoint_orderingSign v * initialEndpoint_transportSign f (Finset.univ.image v) := by
  have he := congrArg (fun z => initialEndpoint_exteriorBasis.repr z
    ((Finset.univ.image v).image f))
    (congrArg (ExteriorAlgebra.map (initialEndpoint_occurrenceMap f))
      (initialEndpoint_word_eq_signedBasis v hv))
  rw [initialEndpoint_occurrenceMap_word, map_smul, initialEndpoint_occurrenceMap_basis,
    smul_smul, map_smul, Module.Basis.repr_self] at he
  have him : (Finset.univ.image v).image f = Finset.univ.image (f ∘ v) :=
    by rw [Finset.image_image]
  rw [him] at he
  have hdec : @Finset.image (Fin n) FieldOccurrence
      (fun a b => LinearOrder.toDecidableEq a b) (f ∘ v) Finset.univ =
      Finset.univ.image (f ∘ v) := by ext x; simp
  simpa only [initialEndpoint_orderingSign, hdec, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] using he

/-- The support transport sign squares to one in every degree. -/
theorem initialEndpoint_transportSign_sq (f : FieldOccurrence ≃ FieldOccurrence) (S : Finset FieldOccurrence) :
    initialEndpoint_transportSign f S * initialEndpoint_transportSign f S = 1 := by
  obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign
    (f ∘ initialEndpoint_supportTuple S) (f.injective.comp (S.orderEmbOfFin rfl).injective)
  unfold initialEndpoint_transportSign
  rw [hσ]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

end TiltedIsing.Impl.RG

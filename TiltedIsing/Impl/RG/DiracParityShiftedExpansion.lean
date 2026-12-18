-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityOccurrenceReflection
public import TiltedIsing.Impl.RG.DiracParityReferenceFinite
import Mathlib.Tactic

/-! # Expanding the actual shifted occurrence cumulant

The complete vertices are even, but their integrated
parts need not be. The covariance-mask bridge makes the cumulant a linear
functional of the reassembled complete word. Consequently expansion in
integrated versus external generators is ordinary alternating
multilinearity, including all the unbalanced terms.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The connected covariance-mask functional on the actual joint exterior
algebra. Its identification with a cumulant requires complete-vertex support
and evenness, proved in `diracOccurrenceCumulant_eq_connectedFunctional`.
-/
@[expose] noncomputable def diracConnectedFunctional
    {V : Type*} [Fintype V] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (owner : Fin n → V) :
    GaussianExternalAlgebra n d →ₗ[ℂ] Algebra d :=
  ∑ P : Setoid V, (wickPartitionCoefficient P : ℂ) •
    externalCovarianceFunctional
      (gaussianBlockMatrix (fun i => Quotient.mk P (owner i))
        (fun i => Quotient.mk P (owner i)) C)

/-- Reassembly of supported complete even words identifies the actual
Berezin cumulant with a linear functional of the full exterior word.
This is valid also for shifted generators and for singular covariance.
-/
theorem diracOccurrenceCumulant_eq_connectedFunctional
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {N n d : ℕ}
    (a : GaussianOccurrenceFamily V N)
    (C : Matrix (Fin n) (Fin n) ℂ) (owner : Fin n → V)
    (v : Fin N → (GeneratorSpace n × GeneratorSpace d))
    (heven : ∀ i, Even (a.words i).length)
    (hsupport : ∀ i, a.insertion v i ∈
      Submodule.span ℂ (gaussianExternalWordsOn {j | owner j = i})) :
    gaussianCovarianceJointCumulant C (a.insertion v) =
      ((gaussianOccurrencePermutation _ a.partition).sign : ℂ) •
        diracConnectedFunctional C owner (ExteriorAlgebra.ιMulti ℂ N v) := by
  have h := gaussianCovarianceJointCumulant_eq_replica_of_supported C owner
    (fun i => (a.words i).length) (fun i => v ∘ (a.words i).get) heven
    (fun i => by rw [← a.insertion_eq]; exact hsupport i)
  simp_rw [← a.insertion_eq] at h
  rw [h, a.product]
  simp only [map_smul, diracConnectedFunctional, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro P _
  simp only [mul_comm]

/-- Expansion of an actual complete-vertex cumulant in every generator
slot. All choices are present; no balance selection is built into the sum.
The sole support hypothesis concerns the original complete insertions.
-/
theorem diracOccurrenceCumulant_expand
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {N n d : ℕ}
    {A : Fin N → Type*} [∀ i, Fintype (A i)]
    (a : GaussianOccurrenceFamily V N)
    (C : Matrix (Fin n) (Fin n) ℂ) (owner : Fin n → V)
    (v : (i : Fin N) → A i → (GeneratorSpace n × GeneratorSpace d))
    (heven : ∀ i, Even (a.words i).length)
    (hsupport : ∀ i, a.insertion (fun j => ∑ b, v j b) i ∈
      Submodule.span ℂ (gaussianExternalWordsOn {j | owner j = i})) :
    gaussianCovarianceJointCumulant C (a.insertion (fun j => ∑ b, v j b)) =
      ∑ b : ∀ i, A i,
        ((gaussianOccurrencePermutation _ a.partition).sign : ℂ) •
          diracConnectedFunctional C owner
            (ExteriorAlgebra.ιMulti ℂ N (fun i => v i (b i))) := by
  rw [diracOccurrenceCumulant_eq_connectedFunctional a C owner _ heven hsupport]
  have h := (ExteriorAlgebra.ιMulti ℂ N).toMultilinearMap.map_sum v
  change ExteriorAlgebra.ιMulti ℂ N (fun i => ∑ b, v i b) =
    ∑ b : ∀ i, A i, ExteriorAlgebra.ιMulti ℂ N (fun i => v i (b i)) at h
  rw [h]
  simp only [map_sum, Finset.smul_sum]

/-- If each selected insertion is supported, the expansion consists of
the actual pure-word cumulants, with their original ordering and signs.
-/
theorem diracOccurrenceCumulant_eq_sum_pure
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {N n d : ℕ}
    {A : Fin N → Type*} [∀ i, Fintype (A i)]
    (a : GaussianOccurrenceFamily V N)
    (C : Matrix (Fin n) (Fin n) ℂ) (owner : Fin n → V)
    (v : (i : Fin N) → A i → (GeneratorSpace n × GeneratorSpace d))
    (heven : ∀ i, Even (a.words i).length)
    (hsum : ∀ i, a.insertion (fun j => ∑ b, v j b) i ∈
      Submodule.span ℂ (gaussianExternalWordsOn {j | owner j = i}))
    (hpure : ∀ b : ∀ i, A i, ∀ i, a.insertion (fun j => v j (b j)) i ∈
      Submodule.span ℂ (gaussianExternalWordsOn {j | owner j = i})) :
    gaussianCovarianceJointCumulant C (a.insertion (fun j => ∑ b, v j b)) =
      ∑ b : ∀ i, A i, gaussianCovarianceJointCumulant C
        (a.insertion (fun j => v j (b j))) := by
  rw [diracOccurrenceCumulant_expand a C owner v heven hsum]
  apply Finset.sum_congr rfl
  intro b _
  exact (diracOccurrenceCumulant_eq_connectedFunctional a C owner _ heven (hpure b)).symm

end TiltedIsing.Impl.RG

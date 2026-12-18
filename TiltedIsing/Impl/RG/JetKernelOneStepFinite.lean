-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic

/-!
# Multilinear field-selected contractions on finite internal windows

The finite windows here exhaust internal labelled
positions; external positions are unrestricted. The finite map is an
actual multilinear map, constructed from evaluations, multiplication
and the exact Berezin coefficient. Its limit is the kernel contraction
whenever the latter's internal sum is absolutely convergent.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Evaluation of a complete child kernel at its selected occurrences. -/
@[expose] noncomputable def jetKernelOneStepEvaluation
    {L X : Type*} {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N)
    (y : Fin N → L × X) (i : Fin s) :
    ((Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ) →ₗ[ℂ] ℂ where
  toFun K := K (fun j => (y ((a.words i).get j)).1)
    (fun j => (y ((a.words i).get j)).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The finite internal-window operator is multilinear in the actual
child kernels. It includes every fermionic sign in the selected cumulant. -/
@[expose] noncomputable def jetKernelOneStepFiniteContraction
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (S : Finset (Fin (q + q) → L × X)) :
    MultilinearMap ℂ (fun i : Fin s =>
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
      ((Fin n → L) → (Fin n → X) → ℂ) :=
  MultilinearMap.pi fun α => MultilinearMap.pi fun x =>
    ∑ z ∈ S, renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) •
      (MultilinearMap.mkPiAlgebra ℂ (Fin s) ℂ).compLinearMap
        (jetKernelOneStepEvaluation a (jetKernelOneStepOccurrences z α x))

/-- Evaluation of the constructed multilinear operator is exactly the
finite labelled-position sum.

`a`, `g`, `K`, `α`, `x` are the same field-selection,
covariance, input kernels and external data as in the forest statement;
`S` is any finite set of internal labelled positions. The conclusion
identifies the multilinear map with that literal finite contraction.
-/
theorem jetKernelOneStepFiniteContraction_apply
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (S : Finset (Fin (q + q) → L × X))
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepFiniteContraction a g S K α x =
      ∑ z ∈ S, jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) := by
  simp [jetKernelOneStepFiniteContraction, MultilinearMap.pi,
    jetKernelOneStepEvaluation, jetKernelOneStepInputProduct, mul_comm]

/-- Absolute convergence identifies the infinite kernel contraction with
the directed limit of its genuine finite multilinear operators.

`h` is absolute convergence of the unsummed internal
integrand. The conclusion is convergence over all finite internal
windows. This helper does not assume the desired bound on the summed
kernel or claim to establish `h`.
-/
theorem jetKernelOneStepFiniteContraction_tendsto_of_summable
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (α : Fin n → L) (x : Fin n → X)
    (h : Summable (fun z : Fin (q + q) → L × X =>
      ‖jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)‖)) :
    Filter.Tendsto (fun S : Finset (Fin (q + q) → L × X) =>
      jetKernelOneStepFiniteContraction a g S K α x) Filter.atTop
      (nhds (jetKernelOneStepContraction a g K α x)) := by
  simp_rw [jetKernelOneStepFiniteContraction_apply]
  exact h.of_norm.hasSum

end TiltedIsing.Impl.RG

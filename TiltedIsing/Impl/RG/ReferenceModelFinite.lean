-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffEstimates
public import TiltedIsing.Impl.RG.DiracParitySuccessiveSource
public import TiltedIsing.Impl.RG.DiracParityFourier
public import TiltedIsing.Impl.RG.RunningCurvatureAbsorption

/-!
# Concrete finite reference-model kernels

The definitions in this file assemble the manuscript's adapted linear shells,
finite Gaussian integrations, connected kernels and ordered local quartic
coefficient. They use the actual cutoff and covariance constructions, rather
than a user-supplied kernel (§5.4.1 [`sec:infrared-scales`]).

This is the finite-shell, coefficientwise reference model. It does not define
the all-scale, history-dependent renormalized tree sum.
-/

@[expose] public section

open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-! ## Adapted linear propagators -/

/-- The unphased adapted linear propagator, summed over the source shell
selection for one chirality (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def concreteReferencePropagator (D : AdaptedInfraredCutoffData)
    (shells : Fin 2 → Finset ℕ) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  ∑ j ∈ shells flavor, adaptedLinearInfraredShellCovariance D j flavor x

/-- The actual finite Gaussian covariance on the site/chirality carrier,
diagonal in chirality as required by the source reference model. -/
noncomputable def concreteReferenceCovariance {Site : Type*} {n : ℕ}
    (D : AdaptedInfraredCutoffData) (shells : Fin 2 → Finset ℕ)
    (position : Site → ℤ × ℤ) (E : (Site × Fin 2) ≃ Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if (E.symm i).2 = (E.symm j).2 then
      concreteReferencePropagator D shells (E.symm i).2
        (position (E.symm i).1 - position (E.symm j).1)
    else 0

/-- Finite reference-model input data. Every covariance and interaction is
generated below from the manuscript's adapted shell, site embedding and
ordered local quartic vertex; the record contains no user-supplied kernels
or beta-function functions (§5.4.1 [`sec:infrared-scales`]). -/
structure ConcreteFiniteReferenceModel where
  Site : Type
  fintypeSite : Fintype Site
  n : ℕ
  index : (Site × Fin 2) ≃ Fin n
  cutoff : AdaptedInfraredCutoffData
  position : Site → ℤ × ℤ
  shellSelections : List (Fin 2 → Finset ℕ)

attribute [instance] ConcreteFiniteReferenceModel.fintypeSite

/-- The covariance at one actual shell selection of the finite reference
model. -/
noncomputable def ConcreteFiniteReferenceModel.covariance
    (M : ConcreteFiniteReferenceModel) (shells : Fin 2 → Finset ℕ) :
    Matrix (Fin M.n) (Fin M.n) ℂ :=
  concreteReferenceCovariance M.cutoff shells M.position M.index

/-- The actual list of Gaussian covariances integrated by the finite
reference model. -/
noncomputable def ConcreteFiniteReferenceModel.covarianceSequence
    (M : ConcreteFiniteReferenceModel) : List (Matrix (Fin M.n) (Fin M.n) ℂ) :=
  M.shellSelections.map M.covariance

/-- The bare local quartic interaction on the model's finite site carrier. -/
noncomputable def ConcreteFiniteReferenceModel.interaction
    (M : ConcreteFiniteReferenceModel) : Algebra M.n :=
  diracBareInteraction M.index

/-- The actual connected effective coefficient of this finite reference
model after its listed integrations. -/
noncomputable def ConcreteFiniteReferenceModel.connectedCoefficient
    (M : ConcreteFiniteReferenceModel) (order : ℕ) : Algebra M.n :=
  diracSuccessiveConnectedCoefficient M.covarianceSequence M.interaction order

/-- The actual ordered local quartic coefficient extracted from the
model's connected kernel (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def ConcreteFiniteReferenceModel.localQuarticCoefficient
    (M : ConcreteFiniteReferenceModel) (order : ℕ) : ℂ :=
  diracLocalQuarticCoordinate (fun i => (M.index.symm i).2)
    (M.connectedCoefficient order)

/-- One actual finite-dimensional Berezin Gaussian integration of a
polynomial with the concrete reference covariance. -/
noncomputable def concreteReferenceGaussianIntegration {n : ℕ}
    (D : AdaptedInfraredCutoffData) (shells : Fin 2 → Finset ℕ)
    {Site : Type*} (position : Site → ℤ × ℤ) (E : (Site × Fin 2) ≃ Fin n) :
    Algebra n →ₗ[ℂ] Algebra n :=
  diracGaussianIntegration (concreteReferenceCovariance D shells position E)

/-- The source local quartic vertex with its prescribed black/white and
plus/minus ordering. -/
noncomputable def concreteReferenceQuarticVertex {n : ℕ} (i j : Fin n) : Algebra n :=
  diracBareQuartic i j

/-- The source finite-volume interaction, summed over the actual finite
site carrier. -/
noncomputable def concreteReferenceInteraction {Site : Type*} [Fintype Site] {n : ℕ}
    (E : (Site × Fin 2) ≃ Fin n) : Algebra n :=
  diracBareInteraction E

/-- The source adapted cutoff-dependent scalar absorption multiplier
`1 + z χ_j(q)` (§5.4.2 [`sec:critical-flow`]). -/
noncomputable def concreteReferenceAbsorptionMultiplier
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  runningScalarAbsorptionMultiplier (fun q => (adaptedInfraredCutoff D j q : ℂ)) z q

/-! ## Exact identification with the actual source kernels -/

/-- A one-step finite reference model is the actual Berezin logarithmic
coefficient of its shifted source interaction. -/
theorem ConcreteFiniteReferenceModel.connectedCoefficient_singleStep
    (M : ConcreteFiniteReferenceModel) (shells : Fin 2 → Finset ℕ)
    (hsteps : M.shellSelections = [shells]) (order : ℕ) :
    M.connectedCoefficient order =
      diracConnectedCoefficient (M.covariance shells)
        (diracShiftedInteraction (fun x flavor => M.index (x, flavor))) order := by
  rw [ConcreteFiniteReferenceModel.connectedCoefficient,
    ConcreteFiniteReferenceModel.covarianceSequence, hsteps]
  exact diracSuccessiveConnectedCoefficient_singleton (M.covariance shells) M.index order

/-- Inverse-covariance scalar absorption retains the cutoff factor in
the Gaussian denominator (§5.4.2 [`sec:critical-flow`]). -/
theorem concreteReferenceAbsorption_covariance (D : AdaptedInfraredCutoffData)
    (j : ℕ) (q : ℝ × ℝ) (L z : ℂ) :
    (adaptedInfraredCutoff D j q : ℂ) /
        (L + z * (adaptedInfraredCutoff D j q : ℂ) * L) =
      ((adaptedInfraredCutoff D j q : ℂ) / L) /
        (1 + z * (adaptedInfraredCutoff D j q : ℂ)) := by
  exact runningScalarAbsorption_covariance _ L z

/-!
## Scope boundary

The source's beta recursion (§5.4.1 [`sec:infrared-scales`]) needs, at every scale and every
real pair of truncated histories, a real scalar linear-quadratic jet and a
real quartic correction extracted from the all-order normalized effective
kernels. The definitions above provide actual finite-shell connected
coefficients, but not that history-indexed analytic tree sum. The missing
bridge is the uniform-in-scale tree estimate stated in
`thm:conditional-renormalized-trees` (Theorem 5.17 [`thm:conditional-renormalized-trees`]): analyticity on a
smaller history polydisc, the initial-remainder bound
`C δ 2^(-ϑ j)`, and the marked local-endpoint/propagator bound
`C 2^(-ϑ (j-k))` times its marked norm and the other endpoint activities.
Its cutoff-removal step (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]) must also show uniform convergence
as endpoint degree and spatial range are truncated, so the limits define the
scalar jet and quartic contribution as functions on the history domain.
Without those bounds the finite coefficients do not instantiate the
all-scale `ReferenceNormalizationJet` or `referenceBetaAtHistories`.
-/

end TiltedIsing.Impl.RG

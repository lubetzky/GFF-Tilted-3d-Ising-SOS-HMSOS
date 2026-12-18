-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTerminalMoments
public import TiltedIsing.Impl.RG.ReferenceLatticeSquareInstance
import Mathlib.Tactic

/-!
# Terminal moments of the finite reference model on a general carrier

The shape-generic part of `UVRemovedReferenceTorusTerminalMoments.lean` (section `Actual`) on an
arbitrary carrier datum (`ReferenceLatticeCarrier.lean`), hence on `ℝ²/Bℤ²` for every invertible
`B` and for GMT20's datum: the terminal weight `exp(g V₁)`, the terminal moments and partition
function as polynomials in the coupling, their analyticity, and the nonvanishing of the partition
function near `g = 0`. The conditional cutoff-limit helper of that file (outside section `Actual`)
is not transferred here. The scalar lemmas of that file
(`referenceTorus_terminalCoefficient*`, `referenceTorus_powerSum_analyticOnNhd`) do not involve the
torus and are used from it unchanged. Each declaration is the square one with `(L hL N)` replaced
by a carrier datum `D`; the square objects are the carrier objects at `referenceLatticeSquareDatum`
by `rfl` (`referenceLatticeCarrier_terminalPartition_square`).
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

open Classical MvPowerSeries

section Actual

variable (D : ReferenceLatticeCarrierDatum) (vHat : (ℤ × ℤ) → ℂ)

/-- The finite interaction is the bare coupling times the unit-coupling interaction. -/
theorem referenceLatticeCarrierInteraction_eq_smul (g : ℂ) :
    referenceLatticeCarrierInteraction D g vHat =
      g • referenceLatticeCarrierInteraction D 1 vHat := by
  unfold referenceLatticeCarrierInteraction
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul]
  congr 1
  ring

/-- The Boltzmann weight of the finite reference torus. The truncation keeps more terms than
there are generators, so this is the complete exponential of the interaction. -/
noncomputable def referenceLatticeCarrier_terminalWeight (g : ℂ) :
    Grassmann.Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  Grassmann.finiteExp (Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1)
    (referenceLatticeCarrierInteraction D g vHat)

/-- The normalized Gaussian expectation of the full finite reference torus. -/
noncomputable def referenceLatticeCarrier_terminalExpectation :
    Grassmann.Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) →ₗ[ℂ] ℂ :=
  gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)

/-- The unnormalized terminal moment of a set of labeled sources: the Gaussian expectation of
the ordered source product times the interaction weight. -/
noncomputable def referenceLatticeCarrier_terminalMoment {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (S : Finset (Fin m)) (g : ℂ) : ℂ :=
  referenceLatticeCarrier_terminalExpectation D
    (((S.sort (· ≤ ·)).map fun i => referenceLatticeCarrierSourceInsertion D (J i)).prod *
      referenceLatticeCarrier_terminalWeight D vHat g)

/-- The zero-source denominator, the normalized partition function. -/
noncomputable def referenceLatticeCarrier_terminalPartition (g : ℂ) : ℂ :=
  referenceLatticeCarrier_terminalExpectation D (referenceLatticeCarrier_terminalWeight D vHat g)

theorem referenceLatticeCarrier_terminalMoment_empty {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (g : ℂ) :
    referenceLatticeCarrier_terminalMoment D vHat J ∅ g =
      referenceLatticeCarrier_terminalPartition D vHat g := by
  simp [referenceLatticeCarrier_terminalMoment, referenceLatticeCarrier_terminalPartition]

/-- Expansion of an expectation against the weight in powers of the bare coupling. -/
theorem referenceLatticeCarrier_expectation_mul_terminalWeight_eq_sum
    (X : Grassmann.Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) (g : ℂ) :
    referenceLatticeCarrier_terminalExpectation D (X * referenceLatticeCarrier_terminalWeight D vHat g) =
      ∑ k ∈ Finset.range (Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1),
        g ^ k * (((Nat.factorial k : ℂ)⁻¹) * referenceLatticeCarrier_terminalExpectation D
          (X * referenceLatticeCarrierInteraction D 1 vHat ^ k)) := by
  rw [referenceLatticeCarrier_terminalWeight, Grassmann.finiteExp,
    referenceLatticeCarrierInteraction_eq_smul D vHat g, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, smul_smul, mul_smul_comm, map_smul, smul_eq_mul]
  ring

/-- Every terminal moment is a polynomial in the bare coupling, hence analytic on `ℂ`. -/
theorem referenceLatticeCarrier_terminalMoment_analyticOnNhd {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (S : Finset (Fin m)) :
    AnalyticOnNhd ℂ (referenceLatticeCarrier_terminalMoment D vHat J S) univ := by
  have h : referenceLatticeCarrier_terminalMoment D vHat J S = fun g =>
      ∑ k ∈ Finset.range (Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1),
        g ^ k * (((Nat.factorial k : ℂ)⁻¹) * referenceLatticeCarrier_terminalExpectation D
          (((S.sort (· ≤ ·)).map fun i =>
              referenceLatticeCarrierSourceInsertion D (J i)).prod *
            referenceLatticeCarrierInteraction D 1 vHat ^ k)) := by
    funext g
    exact referenceLatticeCarrier_expectation_mul_terminalWeight_eq_sum D vHat _ g
  rw [h]
  exact referenceTorus_powerSum_analyticOnNhd _ _

/-- The denominator is a polynomial in the bare coupling, hence analytic on `ℂ`. -/
theorem referenceLatticeCarrier_terminalPartition_analyticOnNhd :
    AnalyticOnNhd ℂ (referenceLatticeCarrier_terminalPartition D vHat) univ := by
  have h := referenceLatticeCarrier_terminalMoment_analyticOnNhd D vHat
    (Fin.elim0 : Fin 0 → ReferenceDensityTorusSource) ∅
  have he : referenceLatticeCarrier_terminalMoment D vHat
      (Fin.elim0 : Fin 0 → ReferenceDensityTorusSource) ∅ =
        referenceLatticeCarrier_terminalPartition D vHat := by
    funext g
    exact referenceLatticeCarrier_terminalMoment_empty D vHat _ g
  rwa [he] at h

/-- At zero coupling the denominator is one. -/
theorem referenceLatticeCarrier_terminalPartition_zero :
    referenceLatticeCarrier_terminalPartition D vHat 0 = 1 := by
  have h := referenceLatticeCarrier_expectation_mul_terminalWeight_eq_sum D vHat 1 0
  rw [one_mul] at h
  rw [referenceLatticeCarrier_terminalPartition, h, Finset.sum_eq_single 0]
  · simp [referenceLatticeCarrier_terminalExpectation, gaussianExpectationLinearMap_apply,
      Grassmann.gaussianExpectation_one]
  · intro k _ hk
    simp [zero_pow hk]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- The set of couplings with nonzero denominator is open and contains zero. -/
theorem referenceLatticeCarrier_terminalPartition_ne_zero_isOpen :
    IsOpen {g : ℂ | referenceLatticeCarrier_terminalPartition D vHat g ≠ 0} ∧
      (0 : ℂ) ∈ {g : ℂ | referenceLatticeCarrier_terminalPartition D vHat g ≠ 0} := by
  refine ⟨isOpen_ne_fun ?_ continuous_const, ?_⟩
  · exact continuousOn_univ.mp
      (referenceLatticeCarrier_terminalPartition_analyticOnNhd D vHat).continuousOn
  · simp [referenceLatticeCarrier_terminalPartition_zero]

/-- Field at fixed volume and cutoff: the terminal connected coefficient of the actual
finite reference torus, built from the normalized terminal moments, is analytic in the bare
coupling on the open set where the denominator does not vanish. That set contains zero. -/
theorem referenceLatticeCarrier_actualTerminalCoefficient_analyticOnNhd {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) :
    AnalyticOnNhd ℂ (fun g => referenceTorus_terminalCoefficient
        (fun S => referenceLatticeCarrier_terminalMoment D vHat J S g)
        (referenceLatticeCarrier_terminalPartition D vHat g))
      {g : ℂ | referenceLatticeCarrier_terminalPartition D vHat g ≠ 0} :=
  referenceTorus_terminalSourceCoefficient_analyticOnNhd_of_partition _
    (fun S => referenceLatticeCarrier_terminalMoment D vHat J S)
    (referenceLatticeCarrier_terminalPartition D vHat)
    (fun S => (referenceLatticeCarrier_terminalMoment_analyticOnNhd D vHat J S).mono
      (subset_univ _))
    ((referenceLatticeCarrier_terminalPartition_analyticOnNhd D vHat).mono (subset_univ _))
    (fun _ hg => hg)

end Actual

/-- The square terminal partition function is the carrier one at the square datum. -/
theorem referenceLatticeCarrier_terminalPartition_square (L : ℝ) (hL : 0 < L) (N : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) (g : ℂ) :
    referenceTorus_terminalPartition L hL N vHat g =
      referenceLatticeCarrier_terminalPartition (referenceLatticeSquareDatum L hL N) vHat g := rfl

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusSourceAnalytic
public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
public import TiltedIsing.Impl.RG.TruncatedExpectationGaussianExternal
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # Terminal moments of the reference torus and their cutoff limits

Input for the proof of Lemma 5.55 [`lem:reference-density-gaussian`]: the reference
coefficients are analytic in the bare coupling, with cutoff limits of each fixed source
coefficient.

The first part concerns the actual finite reference torus at volume `L` and cutoff `N`
(the objects `referenceDensityTorusFullKernel`, `referenceDensityTorusSourceInsertion`,
`referenceDensityTorusInteraction`). The interaction weight is the finite Grassmann
exponential of the interaction, with more terms than the number of generators, so it is the
complete exponential. Each terminal moment is a polynomial in the bare coupling, and the
zero-source denominator equals one at zero coupling. The terminal connected coefficient is
therefore analytic on the open set where the denominator does not vanish, which contains zero.

The second part is the cutoff transfer. Locally uniform cutoff limits of analytic terminal
moments and a denominator bounded below uniformly in the cutoff give an analytic cutoff-removed
coefficient, which is the pointwise limit of the cutoff coefficients.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

open Classical MvPowerSeries

/-! ### The terminal coefficient as a function of normalized moments -/

/-- The terminal connected coefficient of the full label set, as the square-free coefficient
of the finite logarithm of the normalized labeled moments. -/
@[expose] noncomputable def referenceTorus_terminalCoefficient {I : Type*} [Fintype I]
    (M : Finset I → ℂ) (Z : ℂ) : ℂ :=
  coeff (referenceUV_labelIndex (Finset.univ : Finset I))
    (referenceUV_finiteLog (Fintype.card I) (referenceUV_labeledIncrement (fun S => M S / Z)))

/-- The terminal coefficient depends continuously on the moments and on a nonzero
denominator. The statement is sequential, which is the form used for cutoff limits. -/
theorem referenceTorus_terminalCoefficient_tendsto {I : Type*} [Fintype I]
    {α : Type*} {l : Filter α} (M : α → Finset I → ℂ) (Z : α → ℂ)
    (Mlim : Finset I → ℂ) (Zlim : ℂ) (hZ₀ : Zlim ≠ 0)
    (hM : ∀ S, Tendsto (fun a => M a S) l (𝓝 (Mlim S)))
    (hZ : Tendsto Z l (𝓝 Zlim)) :
    Tendsto (fun a => referenceTorus_terminalCoefficient (M a) (Z a)) l
      (𝓝 (referenceTorus_terminalCoefficient Mlim Zlim)) := by
  simp only [referenceTorus_terminalCoefficient, referenceUV_labeledLog_coeff]
  apply tendsto_finsetSum
  intro r _
  apply Tendsto.const_smul
  apply tendsto_finsetSum
  intro f _
  by_cases h : Function.Surjective f
  · simp only [h, ↓reduceIte]
    apply tendsto_finsetProd
    intro j _
    exact (hM _).div hZ hZ₀
  · simp only [h, ↓reduceIte]
    exact tendsto_const_nhds

/-! ### Cutoff transfer with a uniformly nonzero denominator -/

/-- Cutoff transfer for the field. Analytic terminal moments with locally uniform cutoff
limits on an open coupling set, and denominators bounded below by a fixed `c > 0` uniformly in
the cutoff, give: the limit denominator does not vanish, the limit moments are analytic, the
cutoff-removed terminal coefficient is analytic, and it is the pointwise limit of the cutoff
coefficients. The moment and denominator hypotheses are inputs of this helper. -/
theorem referenceTorus_terminalCoefficient_cutoffLimit_of_uniformDenominator
    {I : Type*} [Fintype I] (U : Set ℂ) (hU : IsOpen U)
    (M : ℕ → Finset I → ℂ → ℂ) (Z : ℕ → ℂ → ℂ)
    (Mlim : Finset I → ℂ → ℂ) (Zlim : ℂ → ℂ)
    (hM : ∀ N S, AnalyticOnNhd ℂ (M N S) U) (hZ : ∀ N, AnalyticOnNhd ℂ (Z N) U)
    (hMlim : ∀ S, TendstoLocallyUniformlyOn (fun N => M N S) (Mlim S) atTop U)
    (hZlim : TendstoLocallyUniformlyOn Z Zlim atTop U)
    (c : ℝ) (hc : 0 < c) (hZc : ∀ N, ∀ g ∈ U, c ≤ ‖Z N g‖) :
    (∀ g ∈ U, c ≤ ‖Zlim g‖) ∧ (∀ S, AnalyticOnNhd ℂ (Mlim S) U) ∧
      AnalyticOnNhd ℂ Zlim U ∧
      AnalyticOnNhd ℂ
        (fun g => referenceTorus_terminalCoefficient (fun S => Mlim S g) (Zlim g)) U ∧
      ∀ g ∈ U, Tendsto (fun N => referenceTorus_terminalCoefficient (fun S => M N S g) (Z N g))
        atTop (𝓝 (referenceTorus_terminalCoefficient (fun S => Mlim S g) (Zlim g))) := by
  have hge : ∀ g ∈ U, c ≤ ‖Zlim g‖ := fun g hg =>
    ge_of_tendsto ((hZlim.tendsto_at hg).norm) (Eventually.of_forall fun N => hZc N g hg)
  have hne : ∀ g ∈ U, Zlim g ≠ 0 := fun g hg h => by
    have := hge g hg
    rw [h, norm_zero] at this
    linarith
  have hManal : ∀ S, AnalyticOnNhd ℂ (Mlim S) U := fun S =>
    ((hMlim S).differentiableOn (Eventually.of_forall fun N => (hM N S).differentiableOn)
      hU).analyticOnNhd hU
  have hZanal : AnalyticOnNhd ℂ Zlim U :=
    (hZlim.differentiableOn (Eventually.of_forall fun N => (hZ N).differentiableOn)
      hU).analyticOnNhd hU
  refine ⟨hge, hManal, hZanal, ?_, ?_⟩
  · exact referenceTorus_terminalSourceCoefficient_analyticOnNhd_of_partition U Mlim Zlim
      hManal hZanal hne
  · intro g hg
    exact referenceTorus_terminalCoefficient_tendsto (fun N S => M N S g) (fun N => Z N g)
      (fun S => Mlim S g) (Zlim g) (hne g hg) (fun S => (hMlim S).tendsto_at hg)
      (hZlim.tendsto_at hg)

/-! ### The actual finite reference torus -/

section Actual

variable (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)

/-- The finite interaction is the bare coupling times the unit-coupling interaction. -/
theorem referenceDensityTorusInteraction_eq_smul (g : ℂ) :
    referenceDensityTorusInteraction L hL N g vHat =
      g • referenceDensityTorusInteraction L hL N 1 vHat := by
  unfold referenceDensityTorusInteraction
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul]
  congr 1
  ring

/-- The Boltzmann weight of the finite reference torus. The truncation keeps more terms than
there are generators, so this is the complete exponential of the interaction. -/
@[expose] noncomputable def referenceTorus_terminalWeight (g : ℂ) :
    Grassmann.Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  Grassmann.finiteExp (Fintype.card (ReferenceDensityTorusFieldMode L hL N) + 1)
    (referenceDensityTorusInteraction L hL N g vHat)

/-- The normalized Gaussian expectation of the full finite reference torus. -/
@[expose] noncomputable def referenceTorus_terminalExpectation :
    Grassmann.Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ] ℂ :=
  gaussianExpectationLinearMap (referenceDensityTorusFullKernel L hL N)
    (referenceDensityTorusFullKernelDet_ne_zero L hL N)

/-- The unnormalized terminal moment of a set of labeled sources: the Gaussian expectation of
the ordered source product times the interaction weight. -/
@[expose] noncomputable def referenceTorus_terminalMoment {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (S : Finset (Fin m)) (g : ℂ) : ℂ :=
  referenceTorus_terminalExpectation L hL N
    (((S.sort (· ≤ ·)).map fun i => referenceDensityTorusSourceInsertion L hL N (J i)).prod *
      referenceTorus_terminalWeight L hL N vHat g)

/-- The zero-source denominator, the normalized partition function. -/
@[expose] noncomputable def referenceTorus_terminalPartition (g : ℂ) : ℂ :=
  referenceTorus_terminalExpectation L hL N (referenceTorus_terminalWeight L hL N vHat g)

theorem referenceTorus_terminalMoment_empty {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (g : ℂ) :
    referenceTorus_terminalMoment L hL N vHat J ∅ g =
      referenceTorus_terminalPartition L hL N vHat g := by
  simp [referenceTorus_terminalMoment, referenceTorus_terminalPartition]

/-- Expansion of an expectation against the weight in powers of the bare coupling. -/
theorem referenceTorus_expectation_mul_terminalWeight_eq_sum
    (X : Grassmann.Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) (g : ℂ) :
    referenceTorus_terminalExpectation L hL N (X * referenceTorus_terminalWeight L hL N vHat g) =
      ∑ k ∈ Finset.range (Fintype.card (ReferenceDensityTorusFieldMode L hL N) + 1),
        g ^ k * (((Nat.factorial k : ℂ)⁻¹) * referenceTorus_terminalExpectation L hL N
          (X * referenceDensityTorusInteraction L hL N 1 vHat ^ k)) := by
  rw [referenceTorus_terminalWeight, Grassmann.finiteExp,
    referenceDensityTorusInteraction_eq_smul L hL N vHat g, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, smul_smul, mul_smul_comm, map_smul, smul_eq_mul]
  ring

/-- A finite power sum in the coupling is analytic on the whole plane. -/
theorem referenceTorus_powerSum_analyticOnNhd (K : ℕ) (a : ℕ → ℂ) :
    AnalyticOnNhd ℂ (fun g : ℂ => ∑ k ∈ Finset.range K, g ^ k * a k) univ := by
  apply Finset.analyticOnNhd_fun_sum
  intro k _
  exact (analyticOnNhd_id.pow k).mul analyticOnNhd_const

/-- Every terminal moment is a polynomial in the bare coupling, hence analytic on `ℂ`. -/
theorem referenceTorus_terminalMoment_analyticOnNhd {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (S : Finset (Fin m)) :
    AnalyticOnNhd ℂ (referenceTorus_terminalMoment L hL N vHat J S) univ := by
  have h : referenceTorus_terminalMoment L hL N vHat J S = fun g =>
      ∑ k ∈ Finset.range (Fintype.card (ReferenceDensityTorusFieldMode L hL N) + 1),
        g ^ k * (((Nat.factorial k : ℂ)⁻¹) * referenceTorus_terminalExpectation L hL N
          (((S.sort (· ≤ ·)).map fun i =>
              referenceDensityTorusSourceInsertion L hL N (J i)).prod *
            referenceDensityTorusInteraction L hL N 1 vHat ^ k)) := by
    funext g
    exact referenceTorus_expectation_mul_terminalWeight_eq_sum L hL N vHat _ g
  rw [h]
  exact referenceTorus_powerSum_analyticOnNhd _ _

/-- The denominator is a polynomial in the bare coupling, hence analytic on `ℂ`. -/
theorem referenceTorus_terminalPartition_analyticOnNhd :
    AnalyticOnNhd ℂ (referenceTorus_terminalPartition L hL N vHat) univ := by
  have h := referenceTorus_terminalMoment_analyticOnNhd L hL N vHat
    (Fin.elim0 : Fin 0 → ReferenceDensityTorusSource) ∅
  have he : referenceTorus_terminalMoment L hL N vHat
      (Fin.elim0 : Fin 0 → ReferenceDensityTorusSource) ∅ =
        referenceTorus_terminalPartition L hL N vHat := by
    funext g
    exact referenceTorus_terminalMoment_empty L hL N vHat _ g
  rwa [he] at h

/-- At zero coupling the denominator is one. -/
theorem referenceTorus_terminalPartition_zero :
    referenceTorus_terminalPartition L hL N vHat 0 = 1 := by
  have h := referenceTorus_expectation_mul_terminalWeight_eq_sum L hL N vHat 1 0
  rw [one_mul] at h
  rw [referenceTorus_terminalPartition, h, Finset.sum_eq_single 0]
  · simp [referenceTorus_terminalExpectation, gaussianExpectationLinearMap_apply,
      Grassmann.gaussianExpectation_one]
  · intro k _ hk
    simp [zero_pow hk]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- The set of couplings with nonzero denominator is open and contains zero. -/
theorem referenceTorus_terminalPartition_ne_zero_isOpen :
    IsOpen {g : ℂ | referenceTorus_terminalPartition L hL N vHat g ≠ 0} ∧
      (0 : ℂ) ∈ {g : ℂ | referenceTorus_terminalPartition L hL N vHat g ≠ 0} := by
  refine ⟨isOpen_ne_fun ?_ continuous_const, ?_⟩
  · exact continuousOn_univ.mp
      (referenceTorus_terminalPartition_analyticOnNhd L hL N vHat).continuousOn
  · simp [referenceTorus_terminalPartition_zero]

/-- Field at fixed volume and cutoff: the terminal connected coefficient of the actual
finite reference torus, built from the normalized terminal moments, is analytic in the bare
coupling on the open set where the denominator does not vanish. That set contains zero. -/
theorem referenceTorus_actualTerminalCoefficient_analyticOnNhd {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) :
    AnalyticOnNhd ℂ (fun g => referenceTorus_terminalCoefficient
        (fun S => referenceTorus_terminalMoment L hL N vHat J S g)
        (referenceTorus_terminalPartition L hL N vHat g))
      {g : ℂ | referenceTorus_terminalPartition L hL N vHat g ≠ 0} :=
  referenceTorus_terminalSourceCoefficient_analyticOnNhd_of_partition _
    (fun S => referenceTorus_terminalMoment L hL N vHat J S)
    (referenceTorus_terminalPartition L hL N vHat)
    (fun S => (referenceTorus_terminalMoment_analyticOnNhd L hL N vHat J S).mono
      (subset_univ _))
    ((referenceTorus_terminalPartition_analyticOnNhd L hL N vHat).mono (subset_univ _))
    (fun _ hg => hg)

end Actual

/-- Cutoff transfer for the actual reference torus at fixed volume. If, along a cutoff
sequence `K`, the actual terminal moments and denominators converge locally uniformly on an
open coupling set `U` and the denominators are bounded below on `U` uniformly in the cutoff,
then the cutoff-removed terminal coefficient is analytic on `U` and is the pointwise limit of
the actual cutoff coefficients. The two convergence statements and the lower bound are the
inputs of this helper. -/
theorem referenceTorus_actualTerminalCoefficient_cutoffLimit_of_uniformDenominator
    (L : ℝ) (hL : 0 < L) (vHat : (ℤ × ℤ) → ℂ) (K : ℕ → ℕ) {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (U : Set ℂ) (hU : IsOpen U)
    (Mlim : Finset (Fin m) → ℂ → ℂ) (Zlim : ℂ → ℂ)
    (hMlim : ∀ S, TendstoLocallyUniformlyOn
      (fun n => referenceTorus_terminalMoment L hL (K n) vHat J S) (Mlim S) atTop U)
    (hZlim : TendstoLocallyUniformlyOn
      (fun n => referenceTorus_terminalPartition L hL (K n) vHat) Zlim atTop U)
    (c : ℝ) (hc : 0 < c)
    (hZc : ∀ n, ∀ g ∈ U, c ≤ ‖referenceTorus_terminalPartition L hL (K n) vHat g‖) :
    (∀ g ∈ U, c ≤ ‖Zlim g‖) ∧
      AnalyticOnNhd ℂ
        (fun g => referenceTorus_terminalCoefficient (fun S => Mlim S g) (Zlim g)) U ∧
      ∀ g ∈ U, Tendsto (fun n => referenceTorus_terminalCoefficient
          (fun S => referenceTorus_terminalMoment L hL (K n) vHat J S g)
          (referenceTorus_terminalPartition L hL (K n) vHat g))
        atTop (𝓝 (referenceTorus_terminalCoefficient (fun S => Mlim S g) (Zlim g))) := by
  obtain ⟨hge, -, -, han, hlim⟩ :=
    referenceTorus_terminalCoefficient_cutoffLimit_of_uniformDenominator U hU
      (fun n S => referenceTorus_terminalMoment L hL (K n) vHat J S)
      (fun n => referenceTorus_terminalPartition L hL (K n) vHat) Mlim Zlim
      (fun n S => (referenceTorus_terminalMoment_analyticOnNhd L hL (K n) vHat J S).mono
        (subset_univ _))
      (fun n => (referenceTorus_terminalPartition_analyticOnNhd L hL (K n) vHat).mono
        (subset_univ _))
      hMlim hZlim c hc hZc
  exact ⟨hge, han, hlim⟩

/-! ### Field (helpers, not a source node)

Source: the proof of Lemma 5.55 [`lem:reference-density-gaussian`], "it and each slow source derivative through degree `m` are holomorphic for `|u|<γ` after UV removal". Consumer: `ReferenceDensityD4AnalyticHelper`, field
`referenceCoefficient_analytic`.

* `referenceTorus_actualTerminalCoefficient_analyticOnNhd` (unconditional, fixed `L`, `N`): the
 connected coefficient of the actual finite reference torus, built from the normalized
 terminal moments `referenceTorus_terminalMoment / referenceTorus_terminalPartition`, is
 analytic on `{g | referenceTorus_terminalPartition L hL N vHat g ≠ 0}`, an open set containing
 `0` (`referenceTorus_terminalPartition_ne_zero_isOpen`).
* `referenceTorus_actualTerminalCoefficient_cutoffLimit_of_uniformDenominator` (conditional
 helper): locally uniform cutoff limits of the actual moments and denominators on an open `U`,
 with `c ≤ ‖Z_N‖` on `U` uniformly in `N`, give an analytic cutoff-removed coefficient on `U`
 that is the pointwise limit of the cutoff coefficients.

NOT proved here: (i) the identification of `referenceDensityTorusPolarizedCoefficient`
with the Taylor coefficients at `0` of the terminal coefficient (the linked-cluster identity in
the coupling); (ii) the convergence and the uniform lower bound that the conditional helper
takes as inputs.
-/

end TiltedIsing.Impl.RG

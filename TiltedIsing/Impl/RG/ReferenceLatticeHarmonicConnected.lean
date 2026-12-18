-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicCoefficient
public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicCumulant
public import TiltedIsing.Impl.RG.ReferenceLatticeBubble
public import TiltedIsing.Impl.RG.SharpTwoEdgeTransferCoefficients
import Mathlib.Tactic

/-! # Connected two-source series on the lattice carrier -/

public section

open Classical TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- Source insertions as elements of the even Grassmann algebra. -/
@[expose] noncomputable def referenceLatticeTwoSourceEven (D : ReferenceLatticeCarrierDatum)
    (J : Fin 2 → ReferenceDensityTorusSource) :
    Fin 2 → Grassmann.Algebra.even (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  fun i => ⟨referenceLatticeCarrierSourceInsertion D (J i),
    (referenceLatticeCarrierSourceInsertion_even_zeroScalar D (J i)).1⟩

/-- The unit interaction as an element of the even Grassmann algebra. -/
@[expose] noncomputable def referenceLatticeInteractionEven (D : ReferenceLatticeCarrierDatum)
    (v : (ℤ × ℤ) → ℂ) :
    Grassmann.Algebra.even (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  ⟨referenceLatticeCarrierInteraction D 1 v,
    (referenceLatticeCarrierInteraction_even_zeroScalar D 1 v).1⟩

/-- The labelled connected coefficient is the coefficient of the normalized
 two-source moment series on any finite carrier. -/
theorem referenceLatticeCarrierPolarizedCoefficient_two_eq_taylor
    (D : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    (J : Fin 2 → ReferenceDensityTorusSource) (r : ℕ) :
    let E := gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
    let w := LinkedCluster.momentSeries (twoSourceEvenMoment E
      (referenceLatticeTwoSourceEven D J) (referenceLatticeInteractionEven D v))
    referenceLatticeCarrierPolarizedCoefficient D v J r =
      PowerSeries.coeff r (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2) := by
  intro E w
  have h0 : twoSourceEvenMoment E (referenceLatticeTwoSourceEven D J)
      (referenceLatticeInteractionEven D v) ∅ 0 = 1 := by
    simp only [twoSourceEvenMoment, Finset.prod_empty, pow_zero, mul_one]
    change E 1 = 1
    simp only [E, gaussianExpectationLinearMap_apply, Grassmann.gaussianExpectation_one]
  have hL := twoSourceLogMoment_eq (r := r) E (referenceLatticeTwoSourceEven D J)
    (referenceLatticeInteractionEven D v)
  rw [LinkedCluster.logMomentPolynomial_coeff_eq_connectedSeries _ h0] at hL
  unfold referenceLatticeCarrierPolarizedCoefficient
  dsimp only [referenceLatticeTwoSourceEven, referenceLatticeInteractionEven] at hL
  dsimp only
  have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  refine (congrArg (fun z => (r.factorial : ℂ)⁻¹ * z) hL).trans ?_
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rfl

/-- The finite harmonic zero-transfer coefficient is the logarithmic
coupling derivative of the factorial-paired chiral determinant series. -/
theorem referenceLatticePolarizedZeroTransfer_harmonic_identity
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (r : ℕ)
    (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)) :
    let D := referenceLatticeDatum χ B hB N
    referenceLatticePolarizedZeroTransfer D referenceLatticeHarmonicSample ω r =
      PowerSeries.coeff r
        (PowerSeries.derivative (R := ℂ) (referenceLatticeHarmonicSeries D D.volume) *
          (referenceLatticeHarmonicSeries D D.volume)⁻¹) := by
  dsimp only
  let D := referenceLatticeDatum χ B hB N
  let E := gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
  let J := referenceLatticeZeroTransferSources ω
  let w := LinkedCluster.momentSeries (twoSourceEvenMoment E
    (referenceLatticeTwoSourceEven D J)
    (referenceLatticeInteractionEven D referenceLatticeHarmonicSample))
  have hw0 : w ∅ = referenceLatticeHarmonicGaussianSeries D := by
    ext m
    simp [w, LinkedCluster.momentSeries, twoSourceEvenMoment,
      referenceLatticeInteractionEven, referenceLatticeHarmonicGaussianSeries,
      E, gaussianExpectationLinearMap_apply]
  have hw1 (i : Fin 2) : w {i} = 0 := by
    ext m
    simp only [w, LinkedCluster.momentSeries, PowerSeries.coeff_mk, map_zero,
      twoSourceEvenMoment, Finset.prod_singleton]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, referenceLatticeTwoSourceEven,
      referenceLatticeInteractionEven, E, gaussianExpectationLinearMap_apply]
    change (m.factorial : ℂ)⁻¹ * gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (referenceLatticeCarrierSourceInsertion D (J i) *
        referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample ^ m) = 0
    rw [referenceLatticeZeroTransferSources_insertion]
    rw [referenceLatticeHarmonic_singleSourceInteractionMoment_eq_zero χ B hB N m _ h0]
    simp
  have hw2 : w Finset.univ = referenceLatticeHarmonicMixedMomentSeries D := by
    ext m
    simp only [w, LinkedCluster.momentSeries, PowerSeries.coeff_mk,
      twoSourceEvenMoment, Fin.prod_univ_two, referenceLatticeHarmonicMixedMomentSeries]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, referenceLatticeTwoSourceEven,
      referenceLatticeInteractionEven, E, gaussianExpectationLinearMap_apply]
    change (m.factorial : ℂ)⁻¹ * gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      ((referenceLatticeCarrierSourceInsertion D (J 0) *
        referenceLatticeCarrierSourceInsertion D (J 1)) *
        referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample ^ m) = _
    rw [referenceLatticeZeroTransferSources_insertion, referenceLatticeZeroTransferSources_insertion]
    have hc : Commute (referenceLatticeCarrierDensityFourier D false 0)
        (referenceLatticeCarrierDensityFourier D true 0) := bilinearForm_commute _ _
    cases ω <;> simp only [Bool.not_false, Bool.not_true, if_true,
      show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [hc.eq]
  rw [referenceLatticePolarizedZeroTransfer,
    referenceLatticeCarrierPolarizedCoefficient_two_eq_taylor]
  change D.volume * PowerSeries.coeff r (w Finset.univ * (w ∅)⁻¹ -
    w {0} * w {1} * (w ∅)⁻¹ ^ 2) = _
  rw [hw1 0, hw1 1, hw0, hw2]
  simp only [zero_mul, sub_zero]
  rw [← PowerSeries.coeff_C_mul, ← mul_assoc,
    referenceLatticeHarmonicMixedMomentSeries_normalized D h0,
    referenceLatticeHarmonicGaussianSeries_eq D h0]

/-- Every fixed lattice eventually retains a mode as the ultraviolet cutoff is removed. -/
theorem referenceLatticeCarrier_zero_mem_differenceSet_eventually
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ∀ᶠ N : ℕ in Filter.atTop,
      0 ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N) := by
  filter_upwards [referenceLatticeCutoffMultiplier_eventually_one χ B 0] with N hN
  apply referenceLatticeCarrier_zero_mem_differenceSet
  refine ⟨0, ?_⟩
  change referenceLatticeCutoffMultiplier χ B N 0 ≠ 0
  rw [hN]
  exact one_ne_zero

/-- Conditional on coefficientwise chiral convergence, the zero-transfer limit
is the logarithmic derivative of the limiting factorial-paired series. -/
theorem referenceLatticePolarizedZeroTransfer_tendsto_of_chiral
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    (ω : Bool) (r : ℕ) (v : (ℤ × ℤ) → ℂ)
    (hv : Summable (fun p => ‖v p‖)) (hv0 : v 0 = 1)
    (A : Bool → ℕ → ℂ)
    (hchiral : ∀ σ m, Filter.Tendsto (fun N =>
      (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum profile (a • S) hB N) σ).coeff m)
      Filter.atTop (nhds (A σ m))) :
    Filter.Tendsto (fun N => referenceLatticePolarizedZeroTransfer
      (referenceLatticeDatum profile (a • S) hB N) v ω r) Filter.atTop
      (nhds (PowerSeries.coeff r
        (PowerSeries.derivative (R := ℂ)
          (referenceLatticeHarmonicLimitSeries A (referenceLatticeVolume (a • S) : ℂ)) *
          (referenceLatticeHarmonicLimitSeries A (referenceLatticeVolume (a • S) : ℂ))⁻¹))) := by
  let D := fun N => referenceLatticeDatum profile (a • S) hB N
  have hs := referenceLatticePolarizedZeroTransfer_harmonic_separation
    profile K hK hdet hvol S hS a ha hB ω r v hv hv0
  have hh := referenceLatticeHarmonicSeries_logDerivative_tendsto_of_chiral
    D A (referenceLatticeVolume (a • S) : ℂ) hchiral r
  have hi : ∀ᶠ N : ℕ in Filter.atTop,
      referenceLatticePolarizedZeroTransfer (D N) referenceLatticeHarmonicSample ω r =
      PowerSeries.coeff r
        (PowerSeries.derivative (R := ℂ)
          (referenceLatticeHarmonicSeries (D N) (referenceLatticeVolume (a • S) : ℂ)) *
          (referenceLatticeHarmonicSeries (D N) (referenceLatticeVolume (a • S) : ℂ))⁻¹) := by
    filter_upwards [referenceLatticeCarrier_zero_mem_differenceSet_eventually profile (a • S) hB]
      with N hN
    exact referenceLatticePolarizedZeroTransfer_harmonic_identity profile (a • S) hB N ω r hN
  have hh' := hh.congr' (by filter_upwards [hi] with N hN; exact hN.symm)
  convert hs.add hh' using 1 <;> try simp
  funext N
  simp [D]

end TiltedIsing.Impl.RG

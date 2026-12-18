-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherDensityTransfer
public import TiltedIsing.Impl.RG.AllOrderReferenceSchwartzLattice
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic

/-! # Finite Fourier sources on the adapted period lattice -/

public section

open Classical Filter
open scoped FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG

private theorem inverseTranspose_det_ne_zero (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) : ((B⁻¹).transpose).det ≠ 0 := by
  rw [Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det (A := B) (isUnit_iff_ne_zero.mpr hB))

/-- The Fourier frequency at integer label `p`, in Mathlib's convention
where the Fourier transform supplies the factor `2π`. -/
noncomputable def referenceLatticeFourierFrequency
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (p : ℤ × ℤ) :
    ReferenceSamplingPlane :=
  referenceLatticeSamplingMatrixEquiv (B⁻¹).transpose (inverseTranspose_det_ne_zero B hB)
    (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm p))

private theorem referenceLatticeFourierFrequency_zero
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    referenceLatticeFourierFrequency B hB 0 = 0 := by
  have hpoint : referenceLatticePoint ((finTwoArrowEquiv ℤ).symm (0 : ℤ × ℤ)) = 0 := by
    ext i
    fin_cases i <;> simp [referenceLatticePoint, finTwoArrowEquiv]
  rw [referenceLatticeFourierFrequency, hpoint, map_zero]

/-- The frequencies of the Fourier sampling convention give the actual
periodic momentum after multiplication by `2π`. -/
theorem referenceLatticeFourierFrequency_periodicMomentum
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (p : ℤ × ℤ) :
    (2 * Real.pi) • ((referenceLatticeFourierFrequency B hB p).ofLp 0,
      (referenceLatticeFourierFrequency B hB p).ofLp 1) = referenceLatticePeriodicMomentum B p := by
  unfold referenceLatticeFourierFrequency referenceLatticePoint
  rw [referenceLatticeSamplingMatrixEquiv_apply]
  simp [referenceLatticePeriodicMomentum, finTwoArrowEquiv]

/-- Samples of a Schwartz Fourier profile are absolutely summable on any fixed
invertible physical frequency grid. -/
theorem referenceLatticeFourierFrequency_norm_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (A : 𝓢(ReferenceSamplingPlane, ℂ)) :
    Summable (fun p => ‖A (referenceLatticeFourierFrequency B hB p)‖) := by
  let E := referenceLatticeSamplingMatrixEquiv (B⁻¹).transpose (inverseTranspose_det_ne_zero B hB)
  simpa only [referenceLatticeFourierFrequency,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_def, E] using
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (referenceSchwartz_lattice_norm_summable
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E A))

/-- Compact Fourier support meets the full periodic frequency grid in finitely many
nonzero samples. This set is independent of the fermionic ultraviolet cutoff. -/
theorem referenceLatticeFourierFrequency_support_finite
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (F : ReferenceSamplingPlane → ℂ) (hF : HasCompactSupport F) :
    {p : ℤ × ℤ | F (referenceLatticeFourierFrequency B hB p) ≠ 0}.Finite := by
  let E := referenceLatticeSamplingMatrixEquiv (B⁻¹).transpose (inverseTranspose_det_ne_zero B hB)
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ReferenceSamplingPlane) |>.mp
    ((show IsCompact (tsupport F) from hF).image E.symm.continuous).isBounded
  obtain ⟨M, hM⟩ := exists_int_ge R
  refine ((Finset.Icc (-M) M).product (Finset.Icc (-M) M)).finite_toSet.subset ?_
  intro p hp
  let x := referenceLatticePoint ((finTwoArrowEquiv ℤ).symm p)
  have hx : x ∈ E.symm '' tsupport F :=
    ⟨E x, subset_tsupport _ hp, E.symm_apply_apply x⟩
  have hn : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hcoord (k : ℤ) (hk : |(k : ℝ)| ≤ R) : k ∈ Finset.Icc (-M) M := by
    have h := abs_le.mp (hk.trans hM)
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  exact Finset.mem_product.mpr ⟨
    hcoord p.1 (by simpa [x, referenceLatticePoint, finTwoArrowEquiv] using
      (PiLp.norm_apply_le x (0 : Fin 2)).trans hn),
    hcoord p.2 (by simpa [x, referenceLatticePoint, finTwoArrowEquiv] using
      (PiLp.norm_apply_le x (1 : Fin 2)).trans hn)⟩

/-- A periodic density test with one Schwartz position profile per chirality.
The volume from pairing with a torus density cancels the inverse-volume Fourier
series normalization, leaving the integral-normalized samples. -/
noncomputable def referenceLatticeAnnularSource
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (J : Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hJ : ∀ ω, HasCompactSupport (𝓕 (J ω : ReferenceSamplingPlane → ℂ))) :
    ReferenceDensityTorusSource :=
  let A ω p := 𝓕 (J ω : ReferenceSamplingPlane → ℂ) (referenceLatticeFourierFrequency B hB p)
  (Finset.univ : Finset Bool).biUnion fun ω =>
    (referenceLatticeFourierFrequency_support_finite B hB
      (𝓕 (J ω : ReferenceSamplingPlane → ℂ)) (hJ ω)).toFinset.image
        (fun p => ⟨ω, p, A ω p⟩)

/-- An annular source has no zero Fourier transfer on any period lattice. -/
theorem referenceLatticeAnnularSource_momentum_ne_zero
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (J : Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hJ : ∀ ω, HasCompactSupport (𝓕 (J ω : ReferenceSamplingPlane → ℂ)))
    (haway : ∀ ω, (0 : ReferenceSamplingPlane) ∉
      tsupport (𝓕 (J ω : ReferenceSamplingPlane → ℂ))) :
    ∀ u ∈ referenceLatticeAnnularSource B hB J hJ, u.momentum ≠ 0 := by
  intro u hu
  unfold referenceLatticeAnnularSource at hu
  obtain ⟨ω, _, hω⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hω
  intro hp₀
  change p = 0 at hp₀
  subst p
  have hs := (referenceLatticeFourierFrequency_support_finite B hB
    (𝓕 (J ω : ReferenceSamplingPlane → ℂ)) (hJ ω)).mem_toFinset.mp hp
  apply haway ω
  apply subset_tsupport
  change 𝓕 (J ω : ReferenceSamplingPlane → ℂ) 0 ≠ 0
  simpa only [Set.mem_setOf_eq, referenceLatticeFourierFrequency_zero] using hs

/-- Fixed-order part; §5.7.3 [`sec:height-gaussianity`].
The connected coefficient at each interaction order includes the full finite
density insertions. Its UV limit on every fixed adapted torus is zero. -/
theorem referenceLatticeHigherAnnularCoefficient_tendsto_zero
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    (v : 𝓢(ReferenceSamplingPlane, ℂ))
    {m : ℕ} (hm : 3 ≤ m) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
    (haway : ∀ i ω, (0 : ReferenceSamplingPlane) ∉
      tsupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))) (r : ℕ) :
    let B := a • S
    let vHat p := 𝓕 (v : ReferenceSamplingPlane → ℂ) (referenceLatticeFourierFrequency B hB p)
    let sources i := referenceLatticeAnnularSource B hB (J i) (hcompact i)
    Tendsto (fun N => referenceLatticeCarrierPolarizedCoefficient
      (referenceLatticeDatum profile B hB N) vHat sources r) atTop (𝓝 0) := by
  intro B vHat sources
  let i : Fin m := ⟨0, by omega⟩
  apply referenceLatticeCarrierPolarizedCoefficient_tendsto_zero profile K hK hvol S hS
    a ha hB hm sources i
  · exact referenceLatticeAnnularSource_momentum_ne_zero B hB (J i) (hcompact i) (haway i)
  · simpa only [SchwartzMap.fourier_coe] using
      referenceLatticeFourierFrequency_norm_summable B hB (𝓕 v)

end TiltedIsing.Impl.RG

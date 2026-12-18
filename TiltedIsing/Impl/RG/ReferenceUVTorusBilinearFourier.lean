-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.RG.ReferenceUVTorusPositionDensity
import Mathlib.Tactic

/-! # The two-chirality source at zero transfer

The half-integer shifts cancel between the two fields even when their
chiralities differ. Haar integration therefore selects equal mode
indices with exactly the square-period factor.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Fourier matrix of the bilinear with independently labelled black
and white fields, in the same normalization as the density insertion. -/
@[expose] noncomputable def referenceUV_bilinearFourierMatrix (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω ω' : Bool) (p : ℤ × ℤ) :
    Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) ℂ :=
  fun i j =>
    let a := referenceDensityTorusDecode L hL M i
    let b := referenceDensityTorusDecode L hL M j
    if a.1 = ω ∧ b.1 = ω' ∧
        (a.2.1.1 - b.2.1.1, a.2.1.2 - b.2.1.2) = p then
      ((L : ℂ)^4)⁻¹ else 0

/-- The ordered Grassmann bilinear at a periodic transfer mode. -/
@[expose] noncomputable def referenceUV_bilinearFourier (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω ω' : Bool) (p : ℤ × ℤ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  bilinearForm _ (referenceUV_bilinearFourierMatrix L hL M ω ω' p)

/-- The mixed insertion on the spatial quotient torus. -/
@[expose] noncomputable def referenceUV_bilinearOnTorus (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω ω' : Bool) (z : ReferenceUVSquareTorus L) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  ∑ p ∈ referenceDensityTorusDifferenceSet L hL M,
    referenceUV_densityPhase L p z • referenceUV_bilinearFourier L hL M ω ω' p

/-- The periodic bilinear on the common carrier lifts to the ordered
product of its coincident, independently chiral position probes. -/
theorem referenceUV_positionProbe_bilinear (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω ω' : Bool) (x : ℝ × ℝ) :
    (∑ i, referenceUV_positionProbe L hL M ω x i • psiB i) *
      (∑ j, referenceUV_positionProbe L hL M ω' (-x) j • psiW j) =
      referenceUV_bilinearOnTorus L hL M ω ω' (referenceUV_toSquareTorus L x) := by
  classical
  let S := referenceDensityTorusDifferenceSet L hL M
  let D := referenceDensityTorusDecode L hL M
  let K := referenceUV_bilinearFourierMatrix L hL M ω ω'
  let b := referenceUV_positionProbe L hL M ω x
  let w := referenceUV_positionProbe L hL M ω' (-x)
  simp only [referenceUV_bilinearOnTorus, referenceUV_densityPhase_toSquareTorus, referenceUV_bilinearFourier]
  change (∑ i, b i • psiB i) * (∑ j, w j • psiW j) =
    ∑ p ∈ S, referenceDensityTorusDifferencePhase L x p • bilinearForm _ (K p)
  rw [Finset.sum_mul]
  conv_lhs => simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  conv_rhs => simp only [bilinearForm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (w j) (b i)]
  change (b i * w j) • pair i j =
    ∑ p ∈ S, (referenceDensityTorusDifferencePhase L x p * K p i j) • pair i j
  let a := D i
  let d := D j
  let p := (a.2.1.1-d.2.1.1, a.2.1.2-d.2.1.2)
  have hp : p ∈ S := Finset.mem_image.mpr ⟨(a.2,d.2), Finset.mem_univ _, rfl⟩
  have hK (q : ℤ × ℤ) :
      K q i j = if a.1 = ω ∧ d.1 = ω' ∧ p = q then ((L : ℂ)^4)⁻¹ else 0 := rfl
  simp_rw [hK]
  rw [Finset.sum_eq_single_of_mem p hp]
  · by_cases ha : a.1 = ω <;> by_cases hd : d.1 = ω'
    · have hbw : b i * w j = referenceDensityTorusDifferencePhase L x p * ((L : ℂ)^4)⁻¹ := by
        have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
        change ((if a.1 = ω then _ else 0) : ℂ) * (if d.1 = ω' then _ else 0) = _
        rw [ite_eq_left ha, ite_eq_left hd]
        rw [show ((L : ℂ)^2)⁻¹ * Complex.exp (referenceDensityTorusRawFourierPhase L a.2.1 x) *
            (((L : ℂ)^2)⁻¹ * Complex.exp (referenceDensityTorusRawFourierPhase L d.2.1 (-x))) =
            (Complex.exp (referenceDensityTorusRawFourierPhase L a.2.1 x) *
              Complex.exp (referenceDensityTorusRawFourierPhase L d.2.1 (-x))) * ((L : ℂ)^4)⁻¹ by
              field_simp]
        rw [rawPhase_sum_neg]
      rw [hbw]
      simp [ha, hd]
    · simp [b, w, referenceUV_positionProbe, show (D i).1 = ω from ha,
        show (D j).1 ≠ ω' from hd, D, ha, hd]
    · simp [b, w, referenceUV_positionProbe, show (D i).1 ≠ ω from ha, D, ha]
    · simp [b, w, referenceUV_positionProbe, show (D i).1 ≠ ω from ha, D, ha]
  · intro q _ hq
    simp [Ne.symm hq]

/-- Haar integration is the zero-transfer two-chirality insertion.
The factor of the square of the period converts each Fourier coefficient
of the coincident fields to the integrated source normalization. -/
theorem referenceUV_integral_bilinearOnTorus (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (ω ω' : Bool) :
    (∫ z : ReferenceUVSquareTorus L, referenceUV_bilinearOnTorus L hL M ω ω' z) =
      ((L : ℂ)^2) • referenceUV_bilinearFourier L hL M ω ω' 0 := by
  classical
  unfold referenceUV_bilinearOnTorus
  let S := referenceDensityTorusDifferenceSet L hL M
  have hi (p : ℤ × ℤ) :
      Integrable (fun z => referenceUV_densityPhase L p z •
        referenceUV_bilinearFourier L hL M ω ω' p) := by
    have hp : Continuous (referenceUV_densityPhase L p) := by
      unfold referenceUV_densityPhase
      fun_prop
    exact (hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_const _
  have he : (∫ z : ReferenceUVSquareTorus L, ∑ p ∈ S,
      referenceUV_densityPhase L p z • referenceUV_bilinearFourier L hL M ω ω' p) =
      ∑ p ∈ S, (if p = 0 then (L : ℂ)^2 else 0) •
        referenceUV_bilinearFourier L hL M ω ω' p := by
    calc
      _ = ∑ p ∈ S, ∫ z : ReferenceUVSquareTorus L,
          referenceUV_densityPhase L p z • referenceUV_bilinearFourier L hL M ω ω' p :=
        integral_finsetSum S (fun p _ => hi p)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        exact (integral_smul_const _ _).trans (congrArg (fun c : ℂ =>
          c • referenceUV_bilinearFourier L hL M ω ω' p) (referenceUV_densityPhase_integral L p))
  refine he.trans ?_
  by_cases h0 : (0 : ℤ × ℤ) ∈ S
  · rw [Finset.sum_eq_single_of_mem 0 h0]
    · simp
    · intro p _ hp
      simp [hp]
  · have hM : IsEmpty (ReferenceDensityRetainedMode L hL M) := by
      refine ⟨fun k => h0 ?_⟩
      unfold S referenceDensityTorusDifferenceSet
      exact Finset.mem_image.mpr ⟨(k,k), Finset.mem_univ _, by simp⟩
    haveI : IsEmpty (ReferenceDensityRetainedMode L hL M) := hM
    have hd : ∀ p ∈ S, p ≠ (0 : ℤ × ℤ) := fun _ hp he => h0 (he ▸ hp)
    rw [Finset.sum_eq_zero (fun p hp => by simp [hd _ hp])]
    unfold referenceUV_bilinearFourier bilinearForm
    simp [ReferenceDensityTorusFieldMode]

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPositionWick
import Mathlib.Tactic

/-! # Bare torus density as a product of lifted field probes

The two bare fields at a density insertion are available
as unrestricted linear probes in the retained finite field space.
The half-integer shifts cancel in their product.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem rawPhase_sum_neg (L : ℝ) (a b : ℤ × ℤ) (x : ℝ × ℝ) :
    Complex.exp (referenceDensityTorusRawFourierPhase L a x) *
      Complex.exp (referenceDensityTorusRawFourierPhase L b (-x)) =
      referenceDensityTorusDifferencePhase L x (a.1-b.1, a.2-b.2) := by
  rw [← Complex.exp_add]
  unfold referenceDensityTorusRawFourierPhase referenceDensityTorusDifferencePhase
    referenceDensityShellMomentum referenceDensityPhysicalModeMomentum referenceDensityModeCoordinate
  congr 1
  simp only [Prod.smul_mk, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
  push_cast
  ring

/-- The physical density on the common carrier is the ordered product
of its coincident black and white position probes. -/
theorem referenceUV_positionProbe_density (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    (∑ i, referenceUV_positionProbe L hL M ω x i • psiB i) *
      (∑ j, referenceUV_positionProbe L hL M ω (-x) j • psiW j) =
      referenceDensityTorusDensity L hL M ω x := by
  classical
  let S := referenceDensityTorusDifferenceSet L hL M
  let D := referenceDensityTorusDecode L hL M
  let K := referenceDensityTorusDensityMatrix L hL M ω
  let b := referenceUV_positionProbe L hL M ω x
  let w := referenceUV_positionProbe L hL M ω (-x)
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
      K q i j = if a.1 = ω ∧ d.1 = ω ∧ p = q then ((L : ℂ)^4)⁻¹ else 0 := rfl
  simp_rw [hK]
  rw [Finset.sum_eq_single_of_mem p hp]
  · by_cases ha : a.1 = ω <;> by_cases hd : d.1 = ω
    · have hbw : b i * w j = referenceDensityTorusDifferencePhase L x p * ((L : ℂ)^4)⁻¹ := by
        have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
        change ((if a.1 = ω then _ else 0) : ℂ) * (if d.1 = ω then _ else 0) = _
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
        show (D j).1 ≠ ω from hd, D, ha, hd]
    · simp [b, w, referenceUV_positionProbe, show (D i).1 ≠ ω from ha, D, ha]
    · simp [b, w, referenceUV_positionProbe, show (D i).1 ≠ ω from ha, D, ha]
  · intro q _ hq
    simp [Ne.symm hq]

end TiltedIsing.Impl.RG

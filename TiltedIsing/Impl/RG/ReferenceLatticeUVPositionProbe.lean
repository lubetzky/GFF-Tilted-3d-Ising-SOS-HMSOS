-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeNormalizationDictionary
import Mathlib.Tactic

/-! # Position probes for carrier band covariances

The Fourier normalization and diagonal contraction hold for any finite carrier and
momentum map. In particular the lattice momentum map gives the UV shell band.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The antiperiodic Fourier phase at a lifted position. -/
noncomputable def referenceLatticeUVRawPhase (q : ℤ × ℤ → ℝ × ℝ)
    (k : ℤ × ℤ) (x : ℝ × ℝ) : ℂ :=
  Complex.I * (((q k).1 * x.1 : ℝ) + ((q k).2 * x.2 : ℝ) : ℝ)

/-- Coefficients of one lifted position field in Fourier coordinates. -/
noncomputable def referenceLatticeUVPositionProbe (D : ReferenceLatticeCarrierDatum)
    (q : ℤ × ℤ → ℝ × ℝ) (ω : Bool) (x : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) : ℂ :=
  let a := referenceLatticeCarrierDecode D i
  if a.1 = ω then D.volume⁻¹ * Complex.exp (referenceLatticeUVRawPhase q a.2.1 x) else 0

/-- The finite spatial band associated with a diagonal Fourier multiplier. -/
noncomputable def referenceLatticeUVSpatialBand (D : ReferenceLatticeCarrierDatum)
    (q : ℤ × ℤ → ℝ × ℝ) (m : Bool → (ℤ × ℤ) → ℂ)
    (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  D.volume⁻¹ * ∑ k : ReferenceLatticeCarrierMode D,
    Complex.exp (referenceLatticeUVRawPhase q k.1 x) * m ω k.1

/-- Pulling a diagonal Fourier covariance back to position fields yields its spatial band. -/
theorem referenceLatticeUVPositionProbe_contract (D : ReferenceLatticeCarrierDatum)
    (q : ℤ × ℤ → ℝ × ℝ) (m : Bool → (ℤ × ℤ) → ℂ)
    (ω : Bool) (x y : ℝ × ℝ) :
    (∑ i, ∑ j, referenceLatticeUVPositionProbe D q ω x i *
      referenceLatticeCarrierDiagonalCovariance D m i j *
        referenceLatticeUVPositionProbe D q ω (-y) j) =
      referenceLatticeUVSpatialBand D q m ω (x-y) := by
  classical
  let K := referenceLatticeCarrierDiagonalCovariance D m
  let b := referenceLatticeUVPositionProbe D q ω x
  let w := referenceLatticeUVPositionProbe D q ω (-y)
  have hdiag (i) : (∑ j, b i * K i j * w j) = b i * K i i * w i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [K, referenceLatticeCarrierDiagonalCovariance, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  change (∑ i, ∑ j, b i * K i j * w j) = _
  simp_rw [hdiag]
  rw [← Equiv.sum_comp (referenceLatticeCarrierFieldModeEquiv D)
    (fun i => b i * K i i * w i), Fintype.sum_prod_type]
  have hp (k : ℤ × ℤ) : referenceLatticeUVRawPhase q k x +
      referenceLatticeUVRawPhase q k (-y) = referenceLatticeUVRawPhase q k (x-y) := by
    unfold referenceLatticeUVRawPhase
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have hentry (χ : Bool) (k : ReferenceLatticeCarrierMode D) :
      let i := referenceLatticeCarrierFieldModeEquiv D (χ, k)
      b i * K i i * w i = if χ = ω then D.volume⁻¹ *
        (Complex.exp (referenceLatticeUVRawPhase q k.1 (x-y)) * m ω k.1) else 0 := by
    dsimp [b,w,referenceLatticeUVPositionProbe,referenceLatticeCarrierDecode,
      K,referenceLatticeCarrierDiagonalCovariance]
    simp only [Equiv.symm_apply_apply, Matrix.diagonal_apply_eq]
    split_ifs with hc
    · subst χ
      rw [← hp, Complex.exp_add]
      field_simp [D.volume_ne_zero]
      <;> ring
    · simp
  simp_rw [hentry]
  unfold referenceLatticeUVSpatialBand
  rw [Finset.mul_sum]
  cases ω <;> simp

end TiltedIsing.Impl.RG

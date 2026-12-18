-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVPositionProbe
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSymmetry
public import TiltedIsing.Impl.RG.ReferenceLatticeShells
import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import Mathlib.Tactic

/-! # Inversion of finite position-space bands -/

public section
namespace TiltedIsing.Impl.RG
open scoped BigOperators

/-- A finite band with an inversion-odd multiplier is odd in position.
The retained-mode permutation includes the half-integer shift. -/
theorem referenceLatticeUVSpatialBand_neg_of_inversion
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (m : Bool → (ℤ × ℤ) → ℂ)
    (hm : ∀ ω k, m ω (referenceLatticeInversion k) = -m ω k)
    (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
        (referenceLatticeModeMomentum B) m ω (-x) =
      -referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
        (referenceLatticeModeMomentum B) m ω x := by
  classical
  unfold referenceLatticeUVSpatialBand
  let e := referenceLatticeRetainedInversion χ B hB N
  have hs : (∑ k : ReferenceLatticeRetainedMode χ B hB N,
      Complex.exp (referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) k.1 (-x)) * m ω k.1) =
      -(∑ k : ReferenceLatticeRetainedMode χ B hB N,
      Complex.exp (referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) k.1 x) * m ω k.1) := by
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv e
    intro k
    change Complex.exp (referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) k.1 (-x)) * m ω k.1 =
      -(Complex.exp (referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) (referenceLatticeInversion k.1) x) * m ω (referenceLatticeInversion k.1))
    rw [hm]
    simp only [mul_neg, neg_neg]
    congr 2
    unfold referenceLatticeUVRawPhase
    rw [referenceLatticeModeMomentum_inversion]
    simp only [Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg]
  change (referenceLatticeDatum χ B hB N).volume⁻¹ *
    (∑ k : ReferenceLatticeRetainedMode χ B hB N,
      Complex.exp (referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) k.1 (-x)) * m ω k.1) =
    -((referenceLatticeDatum χ B hB N).volume⁻¹ *
    (∑ k : ReferenceLatticeRetainedMode χ B hB N,
      Complex.exp (referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) k.1 x) * m ω k.1))
  rw [hs, mul_neg]

/-- The cumulative cutoff propagator is odd under inversion of momentum labels. -/
theorem referenceLatticeScalePropagator_inversion
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (H : ℤ) (ω : Bool) (k : ℤ × ℤ) :
    referenceLatticeScalePropagator χ (referenceLatticeModeMomentum B) H ω
        (referenceLatticeInversion k) =
      -referenceLatticeScalePropagator χ (referenceLatticeModeMomentum B) H ω k := by
  have hc : referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) H
      (referenceLatticeInversion k) =
      referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) H k := by
    unfold referenceLatticeScaleCutoff
    rw [referenceLatticeModeMomentum_inversion, smul_neg]
    apply χ.chi_radial
    simp [momentumNorm]
  have hd : referenceDensityShellDispersion ω (-referenceLatticeModeMomentum B k) =
      -referenceDensityShellDispersion ω (referenceLatticeModeMomentum B k) := by
    rw [referenceDensityShellDispersion_eq_linearMap]
    exact map_neg _ _
  simp [referenceLatticeScalePropagator, hc, referenceLatticeModeMomentum_inversion, hd, div_neg]

/-- The actual finite cumulative propagator is odd in its spatial displacement. -/
theorem referenceLatticeUVSpatialBand_scale_neg
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (H : ℤ) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B)
      (referenceLatticeScalePropagator χ (referenceLatticeModeMomentum B) H) ω (-x) =
    -referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B)
      (referenceLatticeScalePropagator χ (referenceLatticeModeMomentum B) H) ω x :=
  referenceLatticeUVSpatialBand_neg_of_inversion χ B hB N _
    (referenceLatticeScalePropagator_inversion χ B H) ω x

end TiltedIsing.Impl.RG

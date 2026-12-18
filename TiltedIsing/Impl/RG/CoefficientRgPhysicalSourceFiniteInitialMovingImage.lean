-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialPeriodicFourier
public import TiltedIsing.Impl.RG.FirstStepFamilyMoving
public import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates

/-! # The finite moving ultraviolet kernels in the local gauge

The moving fast multiplier and the external convolution multipliers
enter the initial signed word in Lemma 5.27 [`lem:moving-first-integration`]. The image identity
uses the reflected momenta of the physical mode coordinates (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The physical orientation gauge converts a shifted-grid sample into the
image sum of the corresponding lattice inverse transform. -/
theorem torusFirstStep_movingGrid_eq_localImageSum_of_latticeFourier {T : RGTorusShape}
    (f : HexCoord → ℂ) (hf : Summable (fun z => ‖f z‖)) (m : ℝ × ℝ → ℂ)
    (hfourier : ∀ p : ℝ × ℝ, |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi →
      (∑' z : HexCoord, f z *
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = m p)
    (y : Fin 3 → ℂ) (x : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := torusFirstStepOrientationCharacter y
    τ x * ((N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
      m (torusFirstStepActualModeMomentum y η) * η (-(x : HexCoord ⧸ Γ))) =
      firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype) f x := by
  intro Γ N τ
  have hfr : Summable (fun z => ‖f (-z)‖) := hf.comp_injective (Equiv.neg HexCoord).injective
  have hr (p : ℝ × ℝ) (hp : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi) :
      (∑' z : HexCoord, f (-z) *
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = m (-p) := by
    rw [← (Equiv.neg HexCoord).tsum_eq (fun z : HexCoord => f (-z) *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ)))]
    simp_rw [Equiv.neg_apply, neg_neg, torusFirstStep_momentumPairing_neg_both]
    exact hfourier (-p) (by simpa only [Prod.fst_neg, Prod.snd_neg, abs_neg] using hp)
  have hcard : Fintype.card (HexCoord ⧸ Γ) = N :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  rw [← torusFirstStep_reflectedImageCovariance Γ τ f x,
    infraredTorusImageCovariance_fourier_of_lattice_fourier Γ τ
      (torusFirstStepOrientationCharacter_norm y) (fun z => f (-z)) hfr
      (fun p => m (-p)) hr, hcard, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  have hw := (torusFirstStep_actualMode_planeWave (T := T) y η x).symm
  change τ x * η (-(x : HexCoord ⧸ Γ)) =
    Complex.exp (Complex.I *
      (momentumPairing (torusFirstStepActualModeMomentum y η) (x.1, x.2) : ℂ)) at hw
  calc
    _ = (N : ℂ)⁻¹ * (m (torusFirstStepActualModeMomentum y η) *
        (τ x * η (-(x : HexCoord ⧸ Γ)))) := by ring
    _ = _ := by
      rw [hw]
      simp only [torusFirstStepActualModeMomentum, Γ, τ, torusFirstStep_momentumPairing_neg_both]

/-- The actual moving fast kernel has an absolutely summable lattice row. -/
theorem movingFastSpatialMatrixElement_summable (F : DressedDispersionSourceFastFamily)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    Summable (fun z => ‖dressedSourceFastSpatialMatrixElement F q z‖) := by
  obtain ⟨a, _, k, ha, _, hk, hs, _, hbound⟩ := movingCutoffFirstStep_commonEnvelope F
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  exact ((hbound q).1 z).trans
    (le_mul_of_one_le_left (hk z) (Real.one_le_exp
      (mul_nonneg ha.le (Real.sqrt_nonneg _))))

/-- The fast moving multiplier inverts the same row used by the bulk
moving first-step construction, throughout the closed momentum square. -/
theorem movingFastSpatialMatrixElement_latticeFourier (F : DressedDispersionSourceFastFamily)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (p : ℝ × ℝ) :
    (∑' z : HexCoord, dressedSourceFastSpatialMatrixElement F q z *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) =
      movingFastCovarianceSymbol (sourceFastSetup F q) p := by
  rw [show dressedSourceFastSpatialMatrixElement F q =
    normalizedFourierInverse (movingFastCovarianceSymbol (sourceFastSetup F q)) from
      funext (firstStepFamilyMoving_normalizedInverse F q)]
  have hs : Summable (normalizedFourierInverse (movingFastCovarianceSymbol (sourceFastSetup F q))) := by
    rw [← show dressedSourceFastSpatialMatrixElement F q =
      normalizedFourierInverse (movingFastCovarianceSymbol (sourceFastSetup F q)) from
        funext (firstStepFamilyMoving_normalizedInverse F q)]
    exact (movingFastSpatialMatrixElement_summable F q).of_norm
  apply periodicSymbol_lattice_fourier _ _ _ hs
  · exact F.movingFastCovariance_jointContinuous.comp (continuous_const.prodMk continuous_id)
  · intro k m n
    let P := sourceFastSetup F q
    change (if P.mu (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) = 0 then
        (0 : ℂ)
      else (1 - (physicalDispersionCutoff P
        (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) : ℂ)) /
        P.mu (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))) =
      (if P.mu k = 0 then (0 : ℂ) else (1 - (physicalDispersionCutoff P k : ℂ)) / P.mu k)
    rw [P.mu_periodic k m n, physicalDispersionCutoff_periodic P k m n]

/-- The twisted finite moving fast row is the physical image sum, with the
inverse orientation character on period translations. -/
theorem torusFirstStep_movingFast_eq_localImageSum {T : RGTorusShape}
    (F : DressedDispersionSourceFastFamily)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (x : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := torusFirstStepOrientationCharacter y
    τ x * ((N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
      movingFastCovarianceSymbol (sourceFastSetup F q) (torusFirstStepActualModeMomentum y η) *
        η (-(x : HexCoord ⧸ Γ))) =
      firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
        (dressedSourceFastSpatialMatrixElement F q) x :=
  torusFirstStep_movingGrid_eq_localImageSum_of_latticeFourier _
    (movingFastSpatialMatrixElement_summable F q) _
    (fun p _ => movingFastSpatialMatrixElement_latticeFourier F q p) y x

end TiltedIsing.Impl.RG

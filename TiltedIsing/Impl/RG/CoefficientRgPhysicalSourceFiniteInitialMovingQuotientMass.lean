-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingShape

/-! # Weighted quotient rows of the moving first integration

See the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The actual grid rows retain the
weighted mass of the corresponding planar kernels, uniformly in twist.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The actual grid row and its image sum have the same quotient norm.
The multiplying gauge at the chosen lift has modulus one. -/
theorem torusFirstStep_movingGrid_norm_eq_periodization_of_latticeFourier
    {T : RGTorusShape}
    (f : HexCoord → ℂ) (hf : Summable (fun z => ‖f z‖)) (m : ℝ × ℝ → ℂ)
    (hfourier : ∀ p : ℝ × ℝ, |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi →
      (∑' z : HexCoord, f z *
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = m p)
    (y : Fin 3 → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := torusFirstStepOrientationCharacter y
    ∀ q : HexCoord ⧸ Γ,
      ‖(N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
        m (torusFirstStepActualModeMomentum y η) * η (-q)‖ =
      ‖infraredTwistedPeriodization Γ (fun γ => (τ⁻¹) γ.val) f q‖ := by
  intro Γ N τ q
  let x := infraredTorusImageEquiv Γ (q, 0)
  have hx : (x : HexCoord ⧸ Γ) = q := infraredTorusImageEquiv_quotient Γ q 0
  have hperiod :
      firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype) f x =
        infraredTwistedPeriodization Γ (fun γ => (τ⁻¹) γ.val) f q := by
    change (∑' γ : Γ, (τ⁻¹) γ.val * f (x + γ.val)) = _
    rw [← infraredTorusImageCovariance_eq_image_sum Γ (τ⁻¹) f x,
      infraredTorusImageCovariance_lift]
  have h := torusFirstStep_movingGrid_eq_localImageSum_of_latticeFourier (T := T)
    f hf m hfourier y x
  change τ x * ((N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
    m (torusFirstStepActualModeMomentum y η) * η (-(x : HexCoord ⧸ Γ))) = _ at h
  rw [hx, hperiod] at h
  have hn : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y x
  simpa only [norm_mul, hn, one_mul] using congrArg norm h

/-- Measured with the quotient distance, the absolute shifted-grid row
is bounded by the same exponential-weight mass as the planar inverse. -/
theorem torusFirstStep_movingGrid_weightedMass_le_of_latticeFourier {T : RGTorusShape}
    (f : HexCoord → ℂ) (m : ℝ × ℝ → ℂ)
    (hfourier : ∀ p : ℝ × ℝ, |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi →
      (∑' z : HexCoord, f z *
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = m p)
    {a : ℝ} (ha : 0 ≤ a)
    (hf : Summable (fun z => firstIntegrationSpatialWeight a z * ‖f z‖))
    (y : Fin 3 → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    firstStepTorusWeightedNorm Γ a (fun q =>
      (N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
        m (torusFirstStepActualModeMomentum y η) * η (-q)) ≤ firstStepPlanarWeightedNorm a f := by
  intro Γ N
  let τ := torusFirstStepOrientationCharacter y
  have hnorm : Summable (fun z => ‖f z‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun z =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
        (mul_nonneg ha (Real.sqrt_nonneg _)))
  have hq (q : HexCoord ⧸ Γ) :
      ‖(N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
        m (torusFirstStepActualModeMomentum y η) * η (-q)‖ =
      ‖infraredTwistedPeriodization Γ (fun γ => (τ⁻¹) γ.val) f q‖ :=
    torusFirstStep_movingGrid_norm_eq_periodization_of_latticeFourier (T := T) f hnorm m hfourier y q
  unfold firstStepTorusWeightedNorm
  simp_rw [hq]
  exact torusFirstStep_twistedKernel_weightedNorms Γ (fun γ => (τ⁻¹) γ.val)
    (fun γ => torusFirstStepOrientationCharacter_norm y (-γ.val)) a ha f hf

end TiltedIsing.Impl.RG

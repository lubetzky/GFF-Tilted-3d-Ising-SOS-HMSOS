-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingImage
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization

/-! # The moving first step's external image kernels

The two external kernels in the proof of Lemma 5.27 [`lem:moving-first-integration`] are respectively the slow
profile and that profile multiplied by the original Kasteleyn symbol.
Both use the orientation gauge of the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge

/-- Order zero is the slow external convolution, and order one is its
interior-black convolution with the original symbol. -/
def FirstStepFamilyData.externalKernelOfOrder {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (q : ι) (j : Fin 2) : HexCoord → ℂ :=
  if j = 0 then K.externalKernel q else K.externalInterior q

/-- Both actual external lattice rows have finite absolute mass by their
weighted class bounds. -/
theorem FirstStepFamilyData.externalKernelOfOrder_summable
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι) (j : Fin 2) :
    Summable (fun z => ‖K.externalKernelOfOrder q j z‖) := by
  have h (j : Fin 2) : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z *
      ‖K.externalKernelOfOrder q j z‖) := by
    fin_cases j
    · simpa [FirstStepFamilyData.externalKernelOfOrder] using K.external_summable q
    · simpa [FirstStepFamilyData.externalKernelOfOrder] using K.external_interior_summable q
  apply (h j).of_nonneg_of_le (fun _ => norm_nonneg _)
  exact fun z => le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
    (mul_nonneg C.externalExponent_pos.le (Real.sqrt_nonneg _)))

/-- The moving class's actual external row is the lattice inverse of
the sampled periodic multiplier, including on the boundary faces. -/
theorem FirstStepFamilyData.externalKernelOfOrder_latticeFourier_of_periodicExternal
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι) (j : Fin 2)
    (P : FirstParametersProfile)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights P.toFun (2 * C.scale) k)
    (p : ℝ × ℝ) (hp : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi) :
    (∑' z : HexCoord, K.externalKernelOfOrder q j z *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) =
      K.covariance.symbol p ^ (j : ℕ) * K.externalMultiplier q p := by
  let w := K.weights
  let d := 2 * C.scale
  let f : ℝ × ℝ → ℂ := fun k =>
    kasteleynSymbol w k ^ (j : ℕ) * firstIntegrationExternalCutoffSymbol w P.toFun d k
  have hd : 0 < d := mul_pos (by norm_num) C.scale_pos
  have he (z : HexCoord) : K.externalKernelOfOrder q j z =
      shellInverseFourierInterpolation f (z.1, z.2) := by
    have h1 : K.externalKernelOfOrder q j z =
        normalizedFourierInverse (fun k => K.covariance.symbol k ^ (j : ℕ) *
          K.externalMultiplier q k) z := by
      fin_cases j
      · simpa [FirstStepFamilyData.externalKernelOfOrder] using K.external_fourier q z
      · simpa [FirstStepFamilyData.externalKernelOfOrder] using K.external_interior_fourier q z
    rw [h1, K.symbol_eq]
    simp_rw [hprofile]
    exact (firstStepFamily_periodicExternal_fourier w P.support hd hsmall j z).symm
  have hf : Continuous f :=
    (firstIntegrationExternalSymbol_regular w P.gevrey.1
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) P.support)
      d hd j).1
  have hz (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart f x = 0 := by
    obtain ⟨i, hi⟩ := hx
    let k : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    have hcoord : |2 * Real.pi * x i| ≤ ‖k‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hk : Real.pi ≤ ‖k‖ := by
      rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)] at hcoord
      nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * Real.pi by positivity)]
    change f k = 0
    simp only [f, firstStepFamily_external_zero_boundary w P.support hd hsmall k hk, mul_zero]
  have hs : Summable (fun z : HexCoord => shellInverseFourierInterpolation f (z.1, z.2)) := by
    rw [← funext he]
    exact (K.externalKernelOfOrder_summable q j).of_norm
  simp_rw [he]
  rw [infraredSymbol_lattice_fourier f hf hz hs p hp, K.symbol_eq, hprofile]
  change f p = kasteleynSymbol w p ^ (j : ℕ) *
    firstIntegrationExternalCutoffSymbol w P.toFun d (physicalTorusChartDifference p 0)
  have hp' : p ∈ momentumSquare := ⟨abs_le.mp hp.1, abs_le.mp hp.2⟩
  rw [firstStepFamily_centered_eq_on_square _
    (firstStepFamily_external_zero_boundary w P.support hd hsmall) p hp']

/-- Both moving external multipliers give twisted image sums in the same
orientation gauge as the moving fast covariance. -/
theorem torusFirstStep_movingExternal_eq_localImageSum_of_periodicExternal
    {T : RGTorusShape} {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (q : ι) (j : Fin 2) (P : FirstParametersProfile)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights P.toFun (2 * C.scale) k)
    (y : Fin 3 → ℂ) (x : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := torusFirstStepOrientationCharacter y
    τ x * ((N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
      (let p := torusFirstStepActualModeMomentum y η
       K.covariance.symbol p ^ (j : ℕ) * K.externalMultiplier q p) *
        η (-(x : HexCoord ⧸ Γ))) =
      firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype) (K.externalKernelOfOrder q j) x :=
  torusFirstStep_movingGrid_eq_localImageSum_of_latticeFourier _
    (K.externalKernelOfOrder_summable q j) _
    (K.externalKernelOfOrder_latticeFourier_of_periodicExternal q j P hsmall hprofile) y x

end TiltedIsing.Impl.RG

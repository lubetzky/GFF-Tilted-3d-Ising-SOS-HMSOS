-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialExternalImage

/-! # Short lifts of the moving ultraviolet kernels

For a displacement shorter than the systole, discard the zero image and
pay the remaining translations from the class's weighted spatial mass.
This is the short-lift line estimate used in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge

/-- A shifted-grid row in the local gauge differs from its zero image by
the planar weighted mass times the reserve for the distance to a nonzero
image. -/
theorem torusFirstStep_movingGrid_sub_planar_le_of_latticeFourier {T : RGTorusShape}
    (f : HexCoord → ℂ) (m : ℝ × ℝ → ℂ)
    (hfourier : ∀ p : ℝ × ℝ, |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi →
      (∑' z : HexCoord, f z *
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = m p)
    {a B L : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hf : Summable (fun z => firstIntegrationSpatialWeight a z * ‖f z‖))
    (hperiod : ∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
      B + L ≤ momentumNorm (γ.val.1, γ.val.2))
    (y : Fin 3 → ℂ) (x : HexCoord) (hx : momentumNorm (x.1, x.2) ≤ B) :
    let Γ := torusFirstStepModePeriodLattice T
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := torusFirstStepOrientationCharacter y
    ‖τ x * ((N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
      m (torusFirstStepActualModeMomentum y η) * η (-(x : HexCoord ⧸ Γ))) - f x‖ ≤
      Real.exp (-a * Real.sqrt L) * firstStepPlanarWeightedNorm a f := by
  intro Γ N τ
  have hnorm : Summable (fun z => ‖f z‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun z =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
        (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  let θ := (τ⁻¹).compAddMonoidHom Γ.subtype
  have hθ (γ : Γ) : ‖θ γ‖ = 1 := torusFirstStepOrientationCharacter_norm y (-γ.val)
  have hinj : Function.Injective (fun γ : Γ => x + γ.val) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  have hsum : Summable (fun γ : Γ => θ γ * f (x + γ.val)) := by
    apply Summable.of_norm
    simpa only [norm_mul, hθ, one_mul, Function.comp_def] using hnorm.comp_injective hinj
  rw [torusFirstStep_movingGrid_eq_localImageSum_of_latticeFourier (T := T) f hnorm m
    hfourier y x, firstStepTwistedImageSum_sub_eq_remainder Γ θ f x hsum]
  exact firstStepImageRemainder_norm_le Γ θ hθ f a B L ha hB hL hf hperiod x hx

/-- The weighted fast row of the actual moving first-step class uses the
same mass constant as its common traversal-tree envelope. -/
theorem FirstStepFamilyData.fastSpatialWeightedMass
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι) :
    Summable (fun z => firstIntegrationSpatialWeight C.rowExponent z * ‖K.covariance.kernel q z‖) ∧
    firstStepPlanarWeightedNorm C.rowExponent (K.covariance.kernel q) ≤ C.rowMass := by
  have hle (z : HexCoord) : firstIntegrationSpatialWeight C.rowExponent z *
        ‖K.covariance.kernel q z‖ ≤ firstIntegrationTreeSpatialWeight C.rowExponent z *
        K.envelope z := by
    have hw : firstIntegrationSpatialWeight C.rowExponent z ≤
        firstIntegrationTreeSpatialWeight C.rowExponent z := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith : momentumNorm (z.1, z.2) ≤
          1 + momentumNorm (z.1, z.2))) C.rowExponent_pos.le)
    exact (mul_le_mul_of_nonneg_left (K.ordinary_le q z) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hw (K.envelope_nonneg z))
  have hs := K.envelope_summable.of_nonneg_of_le
    (fun z => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hle
  exact ⟨hs, (hs.tsum_le_tsum hle K.envelope_summable).trans K.envelope_mass⟩

/-- The short-lift fast comparison on the planar row of the tied moving
class, with constants chosen by the class before its member and torus. -/
theorem torusFirstStep_movingFast_sub_planar_le_of_kernel_eq
    {T : RGTorusShape} {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hK : ∀ z, K.covariance.kernel q z = dressedSourceFastSpatialMatrixElement F q z)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hperiod : ∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
      B + L ≤ momentumNorm (γ.val.1, γ.val.2))
    (y : Fin 3 → ℂ) (x : HexCoord) (hx : momentumNorm (x.1, x.2) ≤ B) :
    let Γ := torusFirstStepModePeriodLattice T
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := torusFirstStepOrientationCharacter y
    ‖τ x * ((N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
      movingFastCovarianceSymbol (sourceFastSetup F q) (torusFirstStepActualModeMomentum y η) *
        η (-(x : HexCoord ⧸ Γ))) - K.covariance.kernel q x‖ ≤
      Real.exp (-C.rowExponent * Real.sqrt L) * C.rowMass := by
  have hh := K.fastSpatialWeightedMass q
  have h := torusFirstStep_movingGrid_sub_planar_le_of_latticeFourier (T := T)
    (K.covariance.kernel q) (movingFastCovarianceSymbol (sourceFastSetup F q)) (by
      intro p _
      simp_rw [hK]
      exact movingFastSpatialMatrixElement_latticeFourier F q p)
    C.rowExponent_pos hB hL hh.1 hperiod y x hx
  exact h.trans (mul_le_mul_of_nonneg_left hh.2 (Real.exp_pos _).le)

/-- The external short-lift comparison uses the two actual convolution
bounds, gaining one factor of the class scale on the transformed row. -/
theorem torusFirstStep_movingExternal_sub_planar_le_of_periodicExternal
    {T : RGTorusShape} {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (q : ι) (j : Fin 2) (P : FirstParametersProfile)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights P.toFun (2 * C.scale) k)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hperiod : ∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
      B + L ≤ momentumNorm (γ.val.1, γ.val.2))
    (y : Fin 3 → ℂ) (x : HexCoord) (hx : momentumNorm (x.1, x.2) ≤ B) :
    let Γ := torusFirstStepModePeriodLattice T
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := torusFirstStepOrientationCharacter y
    ‖τ x * ((N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
      (let p := torusFirstStepActualModeMomentum y η
       K.covariance.symbol p ^ (j : ℕ) * K.externalMultiplier q p) *
        η (-(x : HexCoord ⧸ Γ))) - K.externalKernelOfOrder q j x‖ ≤
      Real.exp (-C.externalExponent * Real.sqrt L) * (C.externalMass * C.scale ^ (j : ℕ)) := by
  have hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z *
      ‖K.externalKernelOfOrder q j z‖) := by
    fin_cases j
    · simpa [FirstStepFamilyData.externalKernelOfOrder] using K.external_summable q
    · simpa [FirstStepFamilyData.externalKernelOfOrder] using K.external_interior_summable q
  have hm : firstStepPlanarWeightedNorm C.externalExponent (K.externalKernelOfOrder q j) ≤
      C.externalMass * C.scale ^ (j : ℕ) := by
    fin_cases j
    · simpa [firstStepPlanarWeightedNorm, firstIntegrationExternalWeightedL1,
        FirstStepFamilyData.externalKernelOfOrder] using K.external_mass q
    · simpa [firstStepPlanarWeightedNorm, firstIntegrationExternalWeightedL1,
        FirstStepFamilyData.externalKernelOfOrder] using K.external_interior_mass q
  have h := torusFirstStep_movingGrid_sub_planar_le_of_latticeFourier (T := T)
    (K.externalKernelOfOrder q j) (fun k => K.covariance.symbol k ^ (j : ℕ) * K.externalMultiplier q k)
    (K.externalKernelOfOrder_latticeFourier_of_periodicExternal q j P hsmall hprofile)
    C.externalExponent_pos hB hL hs hperiod y x hx
  exact h.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRootedRows
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram

/-! # Finite Gram bound for the moving ultraviolet covariance

The actual twisted finite samples have Gram factors uniform in the
volume and the twist. Their bounds come from the weighted planar fast
row (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical InnerProductSpace

/-- The planar row mass bounds the fast multiplier at every momentum. -/
theorem movingFastCovarianceSymbol_norm_le_of_class
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (p : ℝ × ℝ) :
    ‖movingFastCovarianceSymbol (sourceFastSetup F q) p‖ ≤ C.rowMass := by
  let f (x : HexCoord) := K.covariance.kernel q x *
    Complex.exp (-Complex.I * (momentumPairing p (x.1, x.2) : ℂ))
  have hf (x : HexCoord) : ‖f x‖ = ‖K.covariance.kernel q x‖ := by
    dsimp only [f]
    rw [norm_mul, neg_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal, mul_one]
  have h := K.fastSpatialWeightedMass q
  have hle (x : HexCoord) : ‖f x‖ ≤
      firstIntegrationSpatialWeight C.rowExponent x * ‖K.covariance.kernel q x‖ := by
    rw [hf]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
      (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _)))
  have hs := h.1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have he : (∑' x, f x) = movingFastCovarianceSymbol (sourceFastSetup F q) p := by
    simp_rw [f, hfast]
    exact movingFastSpatialMatrixElement_latticeFourier F q p
  rw [← he]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hle h.1).trans h.2)

/-- A uniform Gram representation on the actual quotient site index.
The white-mode gauge is included in the left spectral factor. -/
theorem torusFirstTrees_movingCovariance_gram_of_class
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x) :
    let Γ := torusFirstStepModePeriodLattice T
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let mf := movingFastCovarianceSymbol (sourceFastSetup F q)
    let E := EuclideanSpace ℂ (AddChar (HexCoord ⧸ Γ) ℂ)
    ∃ U W : Fin N → E,
      (∀ i j, torusFirstTreesMovingSiteCovariance T y mf i j = ⟪U i, W j⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ Real.sqrt C.rowMass) ∧
      ∀ j, ‖W j‖ ≤ Real.sqrt C.rowMass := by
  intro Γ N mf E
  let ix := (rgBerezinCoordinateIndex T).trans (torusFirstStepModeQuotientEquiv T).toEquiv
  let I := AddChar (HexCoord ⧸ Γ) ℂ
  let g (χ : I) := mf (torusFirstStepActualModeMomentum y χ)
  let a (i : Fin N) (χ : I) := torusFirstStepModeGauge y * χ (-ix i)
  let b (i : Fin N) (χ : I) := χ (ix i)
  have hgauge : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have ha i (χ : I) : ‖a i χ‖ ≤ 1 := by
    rw [show ‖a i χ‖ = ‖torusFirstStepModeGauge y * χ (-ix i)‖ from rfl, norm_mul, hgauge, one_mul]
    exact ((show AddChar (HexCoord ⧸ Γ) ℂ from χ).norm_apply _).le
  have hb i (χ : I) : ‖b i χ‖ ≤ 1 :=
    ((show AddChar (HexCoord ⧸ Γ) ℂ from χ).norm_apply _).le
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos (α := HexCoord ⧸ rgPeriodLattice T.basis)
  have hcard : Fintype.card I = N := by
    change Fintype.card (AddChar (HexCoord ⧸ Γ) ℂ) = _
    rw [AddChar.card_eq]
    exact Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hmass : (N : ℝ)⁻¹ * ∑ χ : I, ‖g χ‖ ≤ C.rowMass := by
    calc
      _ ≤ (N : ℝ)⁻¹ * ∑ _χ : I, C.rowMass := by
        gcongr (N : ℝ)⁻¹ * ?_
        exact Finset.sum_le_sum fun χ _ => movingFastCovarianceSymbol_norm_le_of_class F K q hfast _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN.ne', one_mul]
  obtain ⟨U, W, hUW, hU, hW⟩ := finiteSpectral_gram_of_mass
    (N : ℝ)⁻¹ C.rowMass (inv_nonneg.mpr hN.le) C.rowMass_pos.le g a b
    (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun i χ _ => ha i χ) (fun i χ _ => hb i χ) hmass
  refine ⟨U, W, fun i j => ?_, fun i => by simpa using hU i, fun j => by simpa using hW j⟩
  rw [← hUW]
  change torusFirstStepModeGauge y * ((N : ℂ)⁻¹ *
    ∑ χ : I, g χ * χ (-(ix i - ix j))) =
      (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ χ : I, a i χ * b j χ * g χ
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  rw [neg_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
  simp only [a, b]
  ring

end TiltedIsing.Impl.RG

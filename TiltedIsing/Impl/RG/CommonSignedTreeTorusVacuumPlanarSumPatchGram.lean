-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionGram
public import TiltedIsing.Impl.RG.FirstStepFamilyContractions
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatch
import Mathlib.Tactic

/-! # Patch-transformed absorbed covariance on planar sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Lozenge Weak51
open scoped InnerProductSpace

/-- The finite honeycomb patch acts on the black columns of the actual
absorbed covariance. Retain the fast Gram vectors and put
each of the two local corrections in its own orthogonal summand. -/
theorem vacuumPlanar_absorbedPatch_gram_of_localMass
    {C : FirstStepFamilyConstants}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (cutoff : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ)
    (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C.ordinaryMass) u W B)
    (M : ℝ) (hM : 0 ≤ M) :
    let g w := physicalTorusUVLocalCorrection (sourceFastSetup F z) O cutoff w
    let μ : Measure (ℝ × ℝ) := volume.prod volume
    let H := Lp ℂ 2 μ
    let K := WithLp 2 (CorrectGramSpace × WithLp 2 (H × H))
    (∀ w, Integrable (g w) μ) →
    (∀ w, ((2 * Real.pi) ^ 2)⁻¹ * (∫ q, ‖g w q‖ ∂μ) ≤ M) →
    ∃ L : HexCoord → K,
      (∀ x, ‖L x‖ ^ 2 ≤ 1 + u ^ 2 + 2 * M) ∧
      ∀ {n t : ℕ} (P : SelectedPatchSupport n t), ∃ R : Fin n → K,
        (∀ x i, (∑ b, physicalVacuumNativeLatticeRow F z O cutoff
            (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates (P.black b)) *
              selectedPatchMatrix P D.weights b i) = ⟪L x, R i⟫_ℂ) ∧
        (∀ i, ‖R i‖ ^ 2 ≤ (max 1 ‖B (firstNodePatchForm P D.weights i)‖) ^ 2 + 18 * M) := by
  classical
  intro g μ H K hg hmass
  let phase (w : Fin 2) (x : HexCoord) :=
    Complex.exp (Complex.I * (momentumPairing (O.shell.p w) (x.1,x.2) : ℂ))
  let cov (w : Fin 2) (x : HexCoord) := phase w x * shellInverseFourierInterpolation (g w) (x.1,x.2)
  have hlocal (w : Fin 2) := vacuumPlanar_localCorrection_gram (g w) (O.shell.p w) (hg w)
  choose L₀ R₀ hpair hL hR using hlocal
  let x' (x : HexCoord) := torusFirstStepModeCoordinates x
  let L (x : HexCoord) : K :=
    WithLp.toLp 2 (W (-(x' x)), WithLp.toLp 2 (L₀ 0 (x' x), L₀ 1 (x' x)))
  have hL₀ (w : Fin 2) (x : HexCoord) : ‖L₀ w x‖ ^ 2 ≤ M := by rw [hL]; exact hmass w
  refine ⟨L, ?_, ?_⟩
  · intro x
    rw [show ‖L x‖ ^ 2 = ‖W (-(x' x))‖ ^ 2 + (‖L₀ 0 (x' x)‖ ^ 2 + ‖L₀ 1 (x' x)‖ ^ 2) by
      rw [WithLp.prod_norm_sq_eq_of_L2 (L x)]
      change _ + ‖(WithLp.toLp 2 (L₀ 0 (x' x), L₀ 1 (x' x)) : WithLp 2 (H × H))‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2
        (WithLp.toLp 2 (L₀ 0 (x' x), L₀ 1 (x' x)) : WithLp 2 (H × H))]
      rfl]
    have hw : ‖W (-(x' x))‖ ^ 2 ≤ 1 + u ^ 2 :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mp (hGram.2.1 _)
    linarith [hL₀ 0 (x' x), hL₀ 1 (x' x)]
  intro n t P
  let A := selectedPatchMatrix P D.weights
  let R₁ (w : Fin 2) (i : Fin n) : H := ∑ j, A j i • R₀ w (x' (P.black j))
  have hR₀ (w : Fin 2) (x : HexCoord) : ‖R₀ w x‖ ≤ Real.sqrt M := by
    apply (Real.le_sqrt (norm_nonneg _) hM).mpr
    rw [hR]
    exact hmass w
  have hR₁ (w : Fin 2) (i : Fin n) : ‖R₁ w i‖ ^ 2 ≤ 9 * M := by
    have hnorm : ‖R₁ w i‖ ≤ 3 * Real.sqrt M := calc
      _ ≤ ∑ j, ‖A j i • R₀ w (x' (P.black j))‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖A j i‖ * Real.sqrt M := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hR₀ _ _) (norm_nonneg _)
      _ = (∑ j, ‖A j i‖) * Real.sqrt M := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (vacuumPlanar_selectedPatch_column_norm_sum_le P D.weights i)
        (Real.sqrt_nonneg _)
    calc
      _ ≤ (3 * Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
      _ = _ := by rw [mul_pow, Real.sq_sqrt hM]; norm_num
  let R (i : Fin n) : K :=
    WithLp.toLp 2 (B (firstNodePatchForm P D.weights i), WithLp.toLp 2 (R₁ 0 i, R₁ 1 i))
  have hfast (x : HexCoord) (i : Fin n) :
      (∑ j, dressedSourceFastSpatialMatrixElement F z (x' x - x' (P.black j)) * A j i) =
        ⟪W (-(x' x)), B (firstNodePatchForm P D.weights i)⟫_ℂ := by
    rw [← hGram.1, firstStepFamilyPatchForm_covariance]
    apply Finset.sum_congr rfl
    intro j _
    have hcoord : selectedPatchFourierCoord (-P.black j) - -(x' x) = x' x - x' (P.black j) := by
      change x' (-P.black j) - -(x' x) = _
      unfold x'
      rw [map_neg]
      abel
    rw [hcoord, hD, mul_comm]
  have hcorr (w : Fin 2) (x : HexCoord) (i : Fin n) :
      (∑ j, cov w (x' x - x' (P.black j)) * A j i) = ⟪L₀ w (x' x), R₁ w i⟫_ℂ := by
    simp only [R₁, inner_sum, inner_smul_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hpair w, mul_comm]
  refine ⟨R, ?_, ?_⟩
  · intro x i
    change (∑ j, (dressedSourceFastSpatialMatrixElement F z (x' x - x' (P.black j)) +
      ∑ w, cov w (x' x - x' (P.black j))) * A j i) = _
    change _ = ⟪W (-(x' x)), B (firstNodePatchForm P D.weights i)⟫_ℂ +
      (⟪L₀ 0 (x' x), R₁ 0 i⟫_ℂ + ⟪L₀ 1 (x' x), R₁ 1 i⟫_ℂ)
    simp only [Fin.sum_univ_two, add_mul, Finset.sum_add_distrib, hfast, hcorr]
  · intro i
    rw [show ‖R i‖ ^ 2 = ‖B (firstNodePatchForm P D.weights i)‖ ^ 2 +
          (‖R₁ 0 i‖ ^ 2 + ‖R₁ 1 i‖ ^ 2) by
      rw [WithLp.prod_norm_sq_eq_of_L2 (R i)]
      change _ + ‖(WithLp.toLp 2 (R₁ 0 i, R₁ 1 i) : WithLp 2 (H × H))‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (R₁ 0 i, R₁ 1 i) : WithLp 2 (H × H))]
      rfl]
    have hb := pow_le_pow_left₀ (norm_nonneg (B (firstNodePatchForm P D.weights i)))
      (le_max_right 1 ‖B (firstNodePatchForm P D.weights i)‖) 2
    linarith [hR₁ 0 i, hR₁ 1 i]

end TiltedIsing.Impl.RG.Packet3


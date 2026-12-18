-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumFixedPlacementLimit
public import TiltedIsing.Impl.Reference.ContinuumResidualTree
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import Mathlib.Tactic

/-! # Finite-period residual determinants in the native receiving history -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The actual finite-period covariance in a signed receiving placement
obeys the residual Gram estimate at every interpolation point. -/
theorem norm_nativeReceiving_residualDet_le {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {q : ℕ} (u v : Fin q → ℤˣ × (ℝ × ℝ)) (S : Finset (ForestPair V))
    (b w : Fin q → V) (t : S → ℝ) (H : ContractionHistory q S.toList.length) :
    let C := nativeReceivingPlacementCovariance D g j L u v
    let Γ := (192 * packet7InitialRadius D / (Real.pi ^ 2 * (packet7C3Parameters D).sqrtDisc)) / 2 ^ j
    ‖(wickResidualMatrix S b w C t H).det‖ ≤ Γ ^ (q - S.toList.length) := by
  intro C Γ
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  obtain ⟨F, hF, hF₁⟩ := forestInterpolation_exists_complex_unit_gram
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S t)
  let r := contractionResidualBlack H
  let s := contractionResidualWhite H
  let E : Matrix (Fin (q - S.toList.length)) (Fin (q - S.toList.length)) ℂ :=
    Matrix.of fun i k => ⟪F (b (r i)), F (w (s k))⟫_ℂ *
      (if (u (r i)).1 = (v (s k)).1 then
        P.positionPropagator c L j (nativeStepRatio D g j) (u (r i)).1 ((u (r i)).2 - (v (s k)).2)
      else 0)
  have hE : wickResidualMatrix S b w C t H = -E := by
    ext i k
    simp only [wickResidualMatrix, C, nativeReceivingPlacementCovariance, E, Matrix.of_apply,
      Matrix.neg_apply, hF, mul_neg, r, s, c, P]
  rw [hE, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_det_absorbedTorusShell_interpolated_le P hc hL hz j (u ∘ r) (v ∘ s)
    (F ∘ b ∘ r) (F ∘ w ∘ s) (fun i => hF₁ _) (fun k => hF₁ _)

/-- The signed density on a finite-period placement pays only the chosen
line product and the whole forest-interpolated determinant. The bound
retains the exact ordered exterior probe (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem enorm_nativeReceiving_markedDensity_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {V : Type*} [Fintype V] [LinearOrder V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length) (b w : Fin q → ℤˣ × (ℝ × ℝ)) :
    let C := nativeReceivingPlacementCovariance D g j L b w
    let Γ := (192 * packet7InitialRadius D / (Real.pi ^ 2 * (packet7C3Parameters D).sqrtDisc)) / 2 ^ j
    let P := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
    ‖referenceUV_markedDensity A id id e C u S H‖ₑ ≤
      ‖contractionCovarianceProduct C H‖ₑ * ENNReal.ofReal (P * Γ ^ (q - S.toList.length)) := by
  intro C Γ P
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have finiteCube : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  have hres : ‖∫ t in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det‖ ≤
      Γ ^ (q - S.toList.length) := by
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Filter.Eventually.of_forall fun t =>
        norm_nativeReceiving_residualDet_le D g j hL hz b w S A.blackVertex A.whiteVertex t H)
    simpa [C, Γ, I, Real.volume_Icc_pi, Measure.real] using h
  have hsign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul,
    norm_mul, hsign, firstTree_unitSign_norm, one_mul]
  change ‖contractionCovarianceProduct C H‖ * _ * P ≤ _
  rw [mul_assoc, mul_comm _ P]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
    (norm_nonneg _)

end TiltedIsing.Impl.Reference.Packet7R1

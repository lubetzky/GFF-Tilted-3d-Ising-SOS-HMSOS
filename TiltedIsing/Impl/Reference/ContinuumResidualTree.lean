-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumShellDeterminant
public import TiltedIsing.Impl.RG.FirstTreesGram
import Mathlib.Tactic

/-! # The absorbed planar shell in a connected BBF determinant -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The determinant in the signed BBF remainder uses the actual forest
interpolation and the remaining occurrence positions. The white-field
sign is retained in the matrix up to the determinant estimate. -/
theorem norm_absorbedPlanarShell_residualDet_le {V : Type*} [Fintype V] [LinearOrder V]
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ)
    {n : ℕ} (u v : Fin n → ℤˣ × (ℝ × ℝ)) (S : Finset (ForestPair V))
    (b w : Fin n → V) (t : S → ℝ) (H : ContractionHistory n S.toList.length) :
    let C := Matrix.of fun i k => -absorbedPlanarShellEntry P c j z (u i) (v k)
    ‖(wickResidualMatrix S b w C t H).det‖ ≤
      ((192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j) ^ (n - S.toList.length) := by
  intro C
  obtain ⟨F, hF, hF₁⟩ := forestInterpolation_exists_complex_unit_gram
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S t)
  let r := contractionResidualBlack H
  let s := contractionResidualWhite H
  let E : Matrix (Fin (n - S.toList.length)) (Fin (n - S.toList.length)) ℂ :=
    Matrix.of fun i k => ⟪F (b (r i)), F (w (s k))⟫_ℂ *
      absorbedPlanarShellEntry P c j z (u (r i)) (v (s k))
  have hE : wickResidualMatrix S b w C t H = -E := by
    ext i k
    simp only [wickResidualMatrix, C, E, Matrix.of_apply, Matrix.neg_apply, hF, mul_neg, r, s]
  rw [hE, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_det_absorbedPlanarShell_interpolated_le P hc hz j (u ∘ r) (v ∘ s)
    (F ∘ b ∘ r) (F ∘ w ∘ s) (fun i => hF₁ _) (fun k => hF₁ _)

/-- The interpolation cube has volume one, so integrating the signed
residual determinant uses exactly the same per-pair Gram constant. -/
theorem norm_absorbedPlanarShell_residualIntegral_le {V : Type*} [Fintype V] [LinearOrder V]
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ)
    {n : ℕ} (u v : Fin n → ℤˣ × (ℝ × ℝ)) (S : Finset (ForestPair V))
    (b w : Fin n → V) (H : ContractionHistory n S.toList.length) :
    let C := Matrix.of fun i k => -absorbedPlanarShellEntry P c j z (u i) (v k)
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1), (wickResidualMatrix S b w C t H).det‖ ≤
      ((192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j) ^ (n - S.toList.length) := by
  intro C
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have finiteCube : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
    (Filter.Eventually.of_forall fun t => norm_absorbedPlanarShell_residualDet_le P hc hz j u v S b w t H)
  simpa [C, I, Real.volume_Icc_pi, Measure.real] using h

end TiltedIsing.Impl.Reference.Packet7R1

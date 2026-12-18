-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
import all TiltedIsing.Impl.RG.SelectedMovingRatioSection
import TiltedIsing.Impl.RG.SelectedMovingRatioResidual
import TiltedIsing.Impl.RG.SelectedMovingRatioWickEntry
import TiltedIsing.Impl.Reference.LabelledPeriodSigns

/-! # Pointwise price of a selected line entering a fixed direction -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1
open TiltedIsing.Impl.RG

/-- A selected line whose endpoint shift is fixed can be paid from the
same Gram normalization as a residual pair. Both endpoint derivative
orders are retained. -/
theorem stagedDirectionLine_norm_le_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖z‖ ≤ 1/2) {q : ℕ} (χ ψ : Fin q → Bool)
    (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) (h k : Fin q) :
    let r := ((2 : ℝ)^j)⁻¹
    ‖torusCovarianceAtRatio D z j L χ ψ u v d e h k‖ ≤
      ((384 / Real.pi ^ 2) * r) * (2 * r) ^ ((d h).length + (e k).length) := by
  intro r
  let S : Finset (ForestPair Unit) := ∅
  let b : Fin 1 → Unit := fun _ => ()
  let w : Fin 1 → Unit := fun _ => ()
  let t : S → ℝ := fun _ => 0
  have hS : S.toList.length = 0 := by simp [S]
  let H : ContractionHistory 1 S.toList.length := by
    rw [hS]
    exact ((): Unit)
  let C := torusCovarianceAtRatio D z j L (fun _ : Fin 1 => χ h) (fun _ => ψ k)
    (fun _ => u h) (fun _ => v k) (fun _ => d h) (fun _ => e k)
  have hBound := norm_selectedTorusWickResidualDet_le_atRatio D z j hL hz
    (fun _ : Fin 1 => χ h) (fun _ => ψ k) (fun _ => u h) (fun _ => v k)
    (fun _ => d h) (fun _ => e k) S b w t H
  have hDet : (wickResidualMatrix S b w C t H).det = torusCovarianceAtRatio D z j L χ ψ u v d e h k := by
    let f := finCongr (show 1 - S.toList.length = 1 by simp [hS])
    rw [← Matrix.det_reindex_self f, Matrix.det_fin_one]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [wickResidualMatrix, b, w, forestInterpolation_diag, Complex.ofReal_one, one_mul]
    rfl
  change ‖(wickResidualMatrix S b w C t H).det‖ ≤ _ at hBound
  simpa [hDet, S, r] using hBound

/-- The absolute value of a line is the value on the central lift of its torus
displacement. The image character is accounted for before taking the norm. -/
theorem stagedLine_enorm_eq_centralDisplacement
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (h k : Fin q) :
    let T := (packet7InitialRadius D / 2) * L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let x := referenceUV_squareCellLift T (referenceUV_toSquareTorus T (v k - u h))
    ‖torusCovarianceAtRatio D z j L χ ψ u v d e h k‖ₑ =
      ‖torusCovarianceAtRatio D z j L χ ψ (fun _ => 0) (fun _ => x) d e h k‖ₑ := by
  intro T x
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hDiff : torusCovarianceAtRatio D z j L χ ψ u v d e h k =
      torusCovarianceAtRatio D z j L χ ψ (fun _ => 0) (fun _ => v k - u h) d e h k := by
    unfold torusCovarianceAtRatio
    simp only [Matrix.of_apply]
    rw [nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j (χ h) (ψ k) (u h) (v k),
      nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j (χ h) (ψ k) 0 (v k - u h),
      sub_zero]
  rw [hDiff]
  let p := referenceUV_liftImageIndex T x (v k - u h)
  have hx : v k - u h = x + referenceUV_imageDisplacement T p :=
    referenceUV_add_image_of_quotient_eq T x _ (referenceUV_squareCellLift_quotient T _).symm
  have hImage : torusCovarianceAtRatio D z j L χ ψ (fun _ => 0)
        (fun _ => x + referenceUV_imageDisplacement T p) d e h k =
      referenceDensityTorusImageSign p *
        torusCovarianceAtRatio D z j L χ ψ (fun _ => 0) (fun _ => x) d e h k := by
    unfold torusCovarianceAtRatio
    simp only [Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [T]
    rw [nativeOrdinaryOccurrenceJet_add_image (packet7InitialRadius D) L
      (packet7InitialRadius D / 2 * L) (mul_pos (packet7InitialRadius_half_pos D) hL),
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hx, hImage, enorm_mul, ← ofReal_norm (referenceDensityTorusImageSign p),
    referenceLattice_imageSign_norm, ENNReal.ofReal_one, one_mul]

/-- A line entering an ordinary vertex pays its Haar mass on the same torus.
The parent displacement is read in the central cell and both endpoint
derivative orders are retained. -/
theorem stagedOrdinaryLine_lintegral_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L),
        let D := packet7C3SelectedChart P i
        let r := ((2 : ℝ)^j)⁻¹
        let T := (packet7InitialRadius D / 2) * L
        letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        ‖z‖ ≤ 1 / 2 → 1 ≤ r * L →
        ∀ {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) (h k : Fin q),
          (d h).length + (e k).length ≤ 4 →
          (∫⁻ x : ReferenceUVSquareTorus T, ‖torusCovarianceAtRatio D z j L χ ψ
            (fun _ => 0) (fun _ => referenceUV_squareCellLift T x) d e h k‖ₑ)
            ≤ ENNReal.ofReal (B * r ^ ((d h).length + (e k).length) / r) := by
  obtain ⟨B, κ₀, hB, hκ₀, hMass⟩ := selectedTorusPlacement_centralMass_le_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i z j L hL D r T hz hSide q χ ψ d e h k hd
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let G (x : ℝ × ℝ) := ‖torusCovarianceAtRatio D z j L χ ψ
    (fun _ => 0) (fun _ => x) d e h k‖ₑ
  have hG : Measurable G :=
    ((continuous_torusCovarianceAtRatio D z j hL χ ψ d e h k).comp
      (continuous_const.prodMk (continuous_pi fun _ => continuous_id))).measurable.enorm
  change (∫⁻ x : ReferenceUVSquareTorus T, G (referenceUV_squareCellLift T x)) ≤ _
  rw [(referenceUV_squareCellLift_preserving T).lintegral_comp hG]
  refine (lintegral_mono fun x => ?_).trans (hMass i z j hz hSide 0 le_rfl hκ₀.le χ ψ d e h k hd)
  have hw : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 (r • x) 0) := by
    rw [ENNReal.one_le_ofReal]
    unfold referenceUV_steinerEdgeWeight
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact one_le_pow₀ (by linarith [dist_nonneg (x := r • x) (y := (0 : ℝ × ℝ))])
  exact le_mul_of_one_le_left' hw

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

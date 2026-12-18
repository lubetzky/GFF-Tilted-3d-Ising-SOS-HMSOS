-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedHistoryLines
public import TiltedIsing.Impl.Reference.PositionShellRows
import TiltedIsing.Impl.RG.SelectedMovingRatioResidual

/-! # The mixed BBF density before outgoing field division -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- The placed BBF density keeps the Gram price for residual pairs while
integrating only the parent lines entering ordinary vertices. -/
theorem stagedMixedHistoryDensity_lintegral_le_atRatio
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
        ∀ {m q p n : ℕ} (A : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + n))
          (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (m + 1))
          (o : Fin p ↪ {v : Fin (m + 1) // v ≠ root}),
          let S := H.1.val
          let k := o.trans (jetKernelOneStepParentLineIndex S H.1.property root).toEmbedding
          let b' := jetKernelOneStepHistoryBlackEmbedding H.2.val
          let w' := jetKernelOneStepHistoryWhiteEmbedding H.2.val
          ∀ (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)),
          let δ l := (d (b' l)).length + (e (w' l)).length
          (∀ l, δ l ≤ 4) →
          let ov : Fin p ↪ Fin (m + 1) := o.trans (Function.Embedding.subtype _)
          let sh (x : Fin p → ReferenceUVSquareTorus T) v :=
            referenceUV_squareCellLift T (stagedOrdinaryShift ov x v)
          let C (x : Fin p → ReferenceUVSquareTorus T) :=
            torusCovarianceAtRatio D z j L χ ψ (fun l => u l + sh x (A.blackVertex l))
              (fun l => v l + sh x (A.whiteVertex l)) d e
          let δres := (∑ l, (d (contractionResidualBlack H.2.val l)).length) +
            ∑ l, (e (contractionResidualWhite H.2.val l)).length
          (∫⁻ x : Fin p → ReferenceUVSquareTorus T, ‖nativePositionHistoryDensity A (C x) S H.2.val‖ₑ
            ∂Measure.pi (fun _ : Fin p => volume)) ≤
            ((∏ l ∈ Finset.univ.filter (fun l => l ∉ Set.range k),
              ENNReal.ofReal (((384 / Real.pi ^ 2) * r) * (2 * r) ^ δ l)) *
              ∏ a, ENNReal.ofReal (B * r ^ δ (k a) / r)) *
            ENNReal.ofReal (((384 / Real.pi ^ 2) * r) ^ (q - S.toList.length) * (2 * r) ^ δres) := by
  classical
  obtain ⟨B, hB, hLines⟩ := stagedMixedHistorySelectedLines_lintegral_le_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i z j L hL D r T hz hSide m q p n A H root o S k b' w' χ ψ u v d e δ hδ ov sh C δres
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let G := ReferenceUVSquareTorus T
  let μ : Measure (Fin p → G) := Measure.pi fun _ => volume
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let R := ((384 / Real.pi ^ 2) * r) ^ (q - S.toList.length) * (2 * r) ^ δres
  have hSign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  have hFinite : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  have hPrice (x : Fin p → G) :
      ‖nativePositionHistoryDensity A (C x) S H.2.val‖ₑ ≤
        ‖contractionCovarianceProduct (C x) H.2.val‖ₑ * ENNReal.ofReal R := by
    have hResidual := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Filter.Eventually.of_forall fun y =>
        norm_selectedTorusWickResidualDet_le_atRatio D z j hL hz χ ψ
          (fun l => u l + sh x (A.blackVertex l)) (fun l => v l + sh x (A.whiteVertex l)) d e
          S A.blackVertex A.whiteVertex y H.2.val)
    have hResidual' : ‖∫ y in I, (wickResidualMatrix S A.blackVertex A.whiteVertex (C x) y H.2.val).det‖ ≤ R := by
      simpa [C, torusCovarianceAtRatio, I, R, δres, r, Real.volume_Icc_pi, Measure.real] using hResidual
    simp only [nativePositionHistoryDensity, enorm_mul, ← ofReal_norm A.wickSign,
      ← ofReal_norm (↑(contractionHistorySign H.2.val) : ℂ), hSign, firstTree_unitSign_norm,
      ENNReal.ofReal_one, mul_one, one_mul]
    exact mul_le_mul' le_rfl (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hResidual')
  calc
    _ ≤ ∫⁻ x : Fin p → G, ‖contractionCovarianceProduct (C x) H.2.val‖ₑ * ENNReal.ofReal R ∂μ :=
      lintegral_mono hPrice
    _ = (∫⁻ x : Fin p → G, ‖contractionCovarianceProduct (C x) H.2.val‖ₑ ∂μ) * ENNReal.ofReal R :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' (hLines i z j L hL hz hSide A.blackVertex A.whiteVertex H root o χ ψ u v d e hδ) le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

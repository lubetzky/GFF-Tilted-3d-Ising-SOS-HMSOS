-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnarySum

import Mathlib.Tactic

/-! # The normalized column of a complete inherited unary label -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The normalized contribution of a unary color and retained selection.
The source factor comes from the outgoing engineering scale. -/
noncomputable def item5PositiveUnaryColumnWeight (d : JetKernelOneStepCanonicalSelfIndex)
    (m : ℕ) (ζ : ℂ) (b cΓ : ℝ) : ENNReal :=
  ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m * 4 *
    (1 / Real.sqrt (2 * ‖ζ‖)) ^ (d.1 - d.2.1.val) *
    (Real.sqrt cΓ / b) ^ (d.2.1.val + 2))

/-- The scalar multiplying a normalized predecessor occurrence is
independent of the first source anchor and of all other positions.
The estimate concerns the modulus of the complete Wick coefficient. -/
theorem Item5CenteredAddress.weighted_wickFactor_positiveUnary_column_le
    {D : KernelChart} {j : ℕ} (d : JetKernelOneStepCanonicalSelfIndex) {e : SourceWord}
    (addr : Item5CenteredAddress d.datum.family e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {g : JetKernelOneStepPairingData D.p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ (‖1 + KernelChart.z H‖ * cΓ)) (hκ : 0 ≤ κ) (hb : 0 < b)
    (hζ : 1 + KernelChart.z H ≠ 0)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (hm : addr.2.2.2.2 = .inl 0) (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular) :
    let n := d.datum.external
    let slot := addr.childSlot l x 0
    let ζ := 1 + KernelChart.z H
    let out := b ^ n * (s / 2) ^ (-engineeringDimension n e.length) / n.factorial
    let inc := b ^ (d.1 + 2) * s ^ (-engineeringDimension (d.1 + 2) e.length) /
      (d.1 + 2).factorial
    ENNReal.ofReal (out * ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))))) *
      (‖addr.wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value l x‖ₑ *
        ‖ζ⁻¹ ^ (slot.degree / 2)‖ₑ) ≤
    item5PositiveUnaryColumnWeight d e.length ζ b cΓ *
      ENNReal.ofReal (inc * (s ^ jetWordOrder slot.legs *
        Real.exp (κ * wickSpatialLength
          (wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get)))))) := by
  intro n slot ζ out inc
  let O := (s / 2) ^ jetWordOrder l *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))
  let I := s ^ jetWordOrder slot.legs *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get))))
  let B := ‖jetKernelOneStepDatumNormalization d.datum.family‖ *
    (‖ζ‖ * cΓ * s) ^ d.datum.pairs * ‖ζ⁻¹ ^ ((d.1 + 2) / 2)‖
  have hdeg : slot.degree = d.1 + 2 := d.datum.length 0
  have hBound : O * (‖addr.wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value l x‖ *
      ‖ζ⁻¹ ^ (slot.degree / 2)‖) ≤ B * I := by
    have h := addr.weighted_wickFactor_positiveUnary_le H Γ d.datum.mask S hκ l x hm hc
    dsimp only at h
    have hpow : ‖ζ⁻¹ ^ (slot.degree / 2)‖ = ‖ζ⁻¹ ^ ((d.1 + 2) / 2)‖ := by rw [hdeg]
    change O * (‖addr.wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value l x‖ *
      ‖ζ⁻¹ ^ (slot.degree / 2)‖) ≤ _ at h
    -- Only the scalar normalization uses the degree identity.
    refine h.trans_eq ?_
    change (‖jetKernelOneStepDatumNormalization d.datum.family‖ *
      (‖ζ‖ * cΓ * s) ^ d.datum.pairs * ‖ζ⁻¹ ^ (slot.degree / 2)‖) * I = _
    rw [hpow]
  have hOut : 0 ≤ out := by dsimp [out]; positivity [S.scale_pos]
  have hO : 0 ≤ O := by dsimp [O]; positivity [S.scale_pos]
  have hC : 0 ≤ (2 : ℝ)⁻¹ ^ e.length * 4 *
      (1 / Real.sqrt (2 * ‖ζ‖)) ^ (d.1 - d.2.1.val) *
      (Real.sqrt cΓ / b) ^ (d.2.1.val + 2) := by positivity
  rw [← ofReal_norm, ← ofReal_norm]
  change ENNReal.ofReal (out * O) * _ ≤ _ * ENNReal.ofReal (inc * I)
  rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg hOut hO)]
  refine ENNReal.ofReal_le_ofReal (show (out * O) * _ ≤ out * (B * I) by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hBound hOut) |>.trans_eq ?_
  unfold item5PositiveUnaryColumnWeight
  have hΓ : 0 < cΓ := pos_of_mul_pos_right S.gram_pos (norm_nonneg _)
  have heng := item5_sourceUnary_datum_engineering d ζ hζ hb S.scale_pos hΓ e.length
  dsimp only at heng
  rw [← ENNReal.ofReal_mul hC]
  congr 1
  change out * B = _ at heng
  calc
    out * (B * I) = (out * B) * I := (mul_assoc _ _ _).symm
    _ = _ := by rw [heng, mul_assoc]

end TiltedIsing.Impl.RG.Packet3

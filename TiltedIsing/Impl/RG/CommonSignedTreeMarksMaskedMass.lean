-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelectedInner
import Mathlib.Tactic

/-! # Absolute contraction mass after dropping the colour mask -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal

/-- A colour mask can discard complete labelled terms before the
internal sum. The resulting normalized coefficient is dominated by
the unmasked placement sum with the same scalar factors. -/
theorem correctionMaskedContraction_mass_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (U : Fin (r+1) → Raw)
    (mask : (v : Fin (r+1)) → (Fin (f.words v).length → JetLeg) → Prop)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (A : ℂ) {weight : ℝ} (hw : 0 ≤ weight)
    (hs : Summable (fun z : Fin (q+q) → JetLeg × Pt =>
      ‖jetKernelOneStepInputProduct f (sourceRGRawMaskedInput f mask U)
          (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant f (jetKernelOneStepCovariance g.value z)‖)) :
    ENNReal.ofReal (‖A * jetKernelOneStepNormalizedContraction f g.value
      (sourceRGRawMaskedInput f mask U) α x‖ * weight) ≤
      ∑' z : Fin (q+q) → JetLeg × Pt, ENNReal.ofReal
        (‖A * (jetKernelOneStepDatumNormalization f *
          (jetKernelOneStepInputProduct f (fun v => U v (f.words v).length)
            (jetKernelOneStepOccurrences z α x) *
            renormalizedVertexCumulant f (jetKernelOneStepCovariance g.value z)))‖ * weight) := by
  let N := jetKernelOneStepDatumNormalization f
  let b := ‖A‖ * ‖N‖ * weight
  let P (z : Fin (q+q) → JetLeg × Pt) :=
    jetKernelOneStepInputProduct f (sourceRGRawMaskedInput f mask U)
      (jetKernelOneStepOccurrences z α x)
  let Q (z : Fin (q+q) → JetLeg × Pt) :=
    jetKernelOneStepInputProduct f (fun v => U v (f.words v).length)
      (jetKernelOneStepOccurrences z α x)
  let C (z : Fin (q+q) → JetLeg × Pt) :=
    renormalizedVertexCumulant f (jetKernelOneStepCovariance g.value z)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hs' : Summable (fun z => ‖P z * C z‖) := hs
  have hmask (z) : ‖P z‖ ≤ ‖Q z‖ := by
    simp only [P, Q, jetKernelOneStepInputProduct, norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro v _
    unfold sourceRGRawMaskedInput
    split_ifs <;> simp
  change ENNReal.ofReal (‖A * (N * ∑' z, P z * C z)‖ * weight) ≤ _
  calc
    _ = ENNReal.ofReal (b * ‖∑' z, P z * C z‖) := by
      simp only [norm_mul, b]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (b * (∑' z, ‖P z * C z‖)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs') hb)
    _ = ∑' z, ENNReal.ofReal (b * ‖P z * C z‖) := by
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun _ => mul_nonneg hb (norm_nonneg _)) (hs'.mul_left b)]
    _ ≤ _ := by
      refine ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal ?_
      simp only [norm_mul, ← mul_assoc]
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmask z) (mul_nonneg (norm_nonneg A) (norm_nonneg N)))
        (norm_nonneg (C z))) hw using 1 <;> dsimp only [b, C, Q, N] <;> ring

end TiltedIsing.Impl.RG.P188

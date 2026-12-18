-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStep
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl

import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-! # Engineering factors of a signed vertex with differentiated legs

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`] and GMT20 (6.67). The residual Gram bound pays only the
entries left after deleting the actual tree-line occurrences.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- Engineering dimension of a root before its degree reserve. -/
@[expose] noncomputable def engineeringDimension (n m : ℕ) : ℝ :=
  2 - (n : ℝ) / 2 - (m : ℝ)

/-- Each selected pair accounts for two child fields. Sources are
carried without contraction. This is the exact power of the scale
in the product of the line and residual Gram factors. -/
theorem engineeringDimension_balance {t q n m : ℕ}
    (fields sources : Fin (t + 1) → ℕ)
    (hf : (∑ i, fields i) = q + q + n) (hm : (∑ i, sources i) = m) :
    engineeringDimension n m - ∑ i, engineeringDimension (fields i) (sources i) =
      (q : ℝ) - 2 * t := by
  have hf' : (∑ i, (fields i : ℝ)) = (q : ℝ) + q + n := by exact_mod_cast hf
  have hm' : (∑ i, (sources i : ℝ)) = (m : ℝ) := by exact_mod_cast hm
  simp only [engineeringDimension, Finset.sum_sub_distrib, ← Finset.sum_div, hf', hm',
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  ring

/-- The covariance factors' entire scale power is the engineering
dimension difference. The constants are the line and Gram constants
with the actual number of remaining pairs. -/
theorem vertexScaleFactors {s : ℝ} (hs : 0 < s) (c₁ cΓ : ℝ) {q t : ℕ} (ht : t ≤ q) :
    (c₁ / s) ^ t * (cΓ * s) ^ (q - t) =
      (c₁ ^ t * cΓ ^ (q - t)) * s ^ ((q : ℝ) - 2 * t) := by
  have he : ((q - t : ℕ) : ℝ) + -(t : ℝ) = (q : ℝ) - 2 * t := by
    rw [Nat.cast_sub ht]
    ring
  have hs' : s ^ (q - t) * (s ^ t)⁻¹ = s ^ ((q : ℝ) - 2 * t) := by
    rw [← Real.rpow_natCast s (q - t), ← Real.rpow_natCast s t,
      ← Real.rpow_neg hs.le, ← Real.rpow_add hs, he]
  rw [div_pow, mul_pow, ← hs']
  ring

/-- The output factorial cancels against the datum normalization.
The sibling factorial stays outside the complete input factorials. -/
theorem FiniteDatum.weighted_norm_div_factorial {L X : Type*} {n : ℕ}
    (d : FiniteDatum L X n) (z : ℂ) :
    ‖d.weight * z‖ / (n.factorial : ℝ) =
      ((d.siblings + 1).factorial : ℝ)⁻¹ *
        (‖z‖ / ∏ i, ((d.family.words i).length.factorial : ℝ)) := by
  rw [FiniteDatum.weight, mul_assoc, norm_mul, mul_div_assoc,
    jetKernelOneStep_datum_normalization_norm, norm_inv, Complex.norm_natCast]

/-- The signed channel integrated over its forest parameters pays
exactly `q - t` Gram pairs. Each surviving jet pays its own degree
power. The tree-line product is retained for the later spatial sum. -/
theorem bbfChannel_norm_le_gram {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g κ s c₁ cΓ)
    {t q n : ℕ} (a : GaussianOccurrenceFamily (Fin (t + 1)) (q + q + n))
    (z : Fin (q + q) → JetLeg × (ℤ × ℤ))
    (T : Finset (ForestPair (Fin (t + 1)))) (hT : T ∈ wickSpanningTrees)
    (c : ContractionHistory q T.toList.length) :
    let C := jetKernelOneStepCovariance g.value z
    let black := fun i : Fin q => z (Fin.castAdd q i)
    let white := fun j : Fin q => z (Fin.natAdd q j)
    ‖renormalizedVertexBBFChannel a C T c‖ ≤ ‖contractionCovarianceProduct C c‖ *
      ((cΓ * s) ^ (q - t) *
        s ^ ((∑ i, (black (contractionResidualBlack c i)).1.2.order) +
          ∑ j, (white (contractionResidualWhite c j)).1.2.order)) := by
  let normedGram := P.normedGroup
  let innerGram := P.innerSpace
  dsimp only
  let C := jetKernelOneStepCovariance g.value z
  let black := fun i : Fin q => z (Fin.castAdd q i)
  let white := fun j : Fin q => z (Fin.natAdd q j)
  let u := fun i => P.left (black i)
  let v := fun j => P.right (white j)
  have hC : C = fun i j => ⟪u i, v j⟫_ℂ := by
    ext i j
    exact P.gram _ _
  let k := q - T.toList.length
  have hk : k = q - t := (renormalizedVertexBBF_residual_degree hT c).2.2
  let R := Real.sqrt (cΓ * s)
  have hCG : 0 ≤ cΓ * s := mul_nonneg P.gram_pos.le P.scale_pos.le
  have hprod (U : Fin q → P.gramSpace) (degree : Fin q → ℕ) (slots : Fin k → Fin q)
      (hU : ∀ i, ‖U i‖ ≤ R * s ^ degree i) :
      (∏ i, ‖U (slots i)‖) ≤ R ^ k * s ^ ∑ i, degree (slots i) := by
    calc
      _ ≤ ∏ i, R * s ^ degree (slots i) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hU _)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hu := hprod u (fun i => (black i).1.2.order) (contractionResidualBlack c) (fun i => P.left_bound _)
  have hv := hprod v (fun j => (white j).1.2.order) (contractionResidualWhite c) (fun j => P.right_bound _)
  have hI := firstTreeResidualIntegral_le T a.blackVertex a.whiteVertex u v c
  rw [← hC] at hI
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  have hExt := renormalizedExternalExtractionCost_eq_one n
  unfold renormalizedExternalExtractionCost at hExt
  change ‖renormalizedVertexBBFChannel a C T c‖ ≤ ‖contractionCovarianceProduct C c‖ * _
  simp only [renormalizedVertexBBFChannel, norm_mul, hε, firstTree_unitSign_norm,
    one_mul, hExt, mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine hI.trans ((mul_le_mul hu hv ?_ ?_).trans_eq ?_)
  · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  · exact mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (pow_nonneg P.scale_pos.le _)
  · let db := ∑ i, (black (contractionResidualBlack c i)).1.2.order
    let dw := ∑ j, (white (contractionResidualWhite c j)).1.2.order
    change (R ^ k * s ^ db) * (R ^ k * s ^ dw) = (cΓ * s) ^ (q - t) * s ^ (db + dw)
    have hR : R * R = cΓ * s := Real.mul_self_sqrt hCG
    rw [← hk, pow_add]
    calc
      _ = (R ^ k * R ^ k) * (s ^ db * s ^ dw) := by ring
      _ = _ := by rw [← mul_pow, hR]

end TiltedIsing.Impl.RG.Packet3


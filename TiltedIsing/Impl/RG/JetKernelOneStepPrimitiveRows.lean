-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepRescaling
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import Mathlib.Tactic

/-!
# Primitive normalized Gram vectors and selected BBF rows
 The vectors are the original differentiated
rows divided by their jet powers and by the square root of the Gram
constant. The spatial rows use the original lattice counting measure,
with the explicit dimensionless measure factor `s²`.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The actual shell pairing in unit-Gram coordinates. -/
@[expose] noncomputable def jetKernelOneStepUnitPairing
    (s cΓ : ℝ)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (l m : JetLeg × (ℤ × ℤ)) : ℂ :=
  ((cΓ * s : ℝ) : ℂ)⁻¹ * jetKernelOneStepJetPairing s g l m

/-- The differentiated row in the unit-Gram Hilbert space. -/
@[expose] noncomputable def jetKernelOneStepUnitVector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s cΓ : ℝ) (A : JetLeg × (ℤ × ℤ) → H)
    (l : JetLeg × (ℤ × ℤ)) : H :=
  (Real.sqrt (cΓ * s) : ℂ)⁻¹ •
    jetKernelOneStepRescaledVector s (fun l => l.1.2.order) A l

/-- `hg,hA,hB` are the differentiated (G2) representation
and its separate vector bounds. The conclusion gives the exact unit
pairing and unit bounds for the concrete rescaled rows. No bound on a
kernel, determinant or integrated expression is assumed. -/
theorem jetKernelOneStep_unit_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s cΓ : ℝ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order) :
    (∀ l m, jetKernelOneStepUnitPairing s cΓ g l m =
      ⟪jetKernelOneStepUnitVector s cΓ A l,
        jetKernelOneStepUnitVector s cΓ B m⟫_ℂ) ∧
    (∀ l, ‖jetKernelOneStepUnitVector s cΓ A l‖ ≤ 1) ∧
    (∀ l, ‖jetKernelOneStepUnitVector s cΓ B l‖ ≤ 1) := by
  have h := jetKernelOneStep_concrete_gram s cΓ hs g A B hg hA hB
  have hpos : 0 < Real.sqrt (cΓ * s) := Real.sqrt_pos.mpr (mul_pos hcΓ hs)
  have hsq : (Real.sqrt (cΓ * s) : ℂ) ^ 2 = ((cΓ * s : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (mul_pos hcΓ hs).le
  have hv (A : JetLeg × (ℤ × ℤ) → H)
      (hA : ∀ l, ‖jetKernelOneStepRescaledVector s (fun l => l.1.2.order) A l‖ ≤
        Real.sqrt (cΓ * s)) (l) :
      ‖jetKernelOneStepUnitVector s cΓ A l‖ ≤ 1 := by
    simp only [jetKernelOneStepUnitVector, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      _ ≤ (Real.sqrt (cΓ * s))⁻¹ * Real.sqrt (cΓ * s) :=
        mul_le_mul_of_nonneg_left (hA l) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  refine ⟨?_, hv A h.2.1, hv B h.2.2⟩
  intro l m
  simp only [jetKernelOneStepUnitVector, inner_smul_left, inner_smul_right,
    map_inv₀, Complex.conj_ofReal]
  rw [← h.1]
  unfold jetKernelOneStepUnitPairing
  rw [← hsq, ← inv_pow, pow_two]
  ring

/-- Exact product of the selected original-slot covariance entries. -/
theorem jetKernelOneStep_history_covariance_prod {q r : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ) (h : ContractionHistory q r) :
    contractionCovarianceProduct C h =
      ∏ i : Fin r, C (jetKernelOneStepHistoryBlackEmbedding h i)
        (jetKernelOneStepHistoryWhiteEmbedding h i) := by
  rw [jetKernelOneStep_history_covariance_slots]
  have hz : List.zipWith (fun i j => C i j)
      (contractionHistoryBlack h) (contractionHistoryWhite h) =
      List.ofFn (fun i : Fin r => C (jetKernelOneStepHistoryBlackEmbedding h i)
        (jetKernelOneStepHistoryWhiteEmbedding h i)) := by
    apply List.ext_get (by simp [contractionHistoryBlack_length,
      contractionHistoryWhite_length])
    intro i hi hi'
    simp [List.get_eq_getElem, jetKernelOneStepHistoryBlackEmbedding,
      jetKernelOneStepHistoryWhiteEmbedding]
  rw [hz, List.prod_ofFn]

/-- Each line is the covariance entry selected by its
actual deletion history. Multiplying by the product of actual line
weights gives exactly the product of weighted absolute rows. This
identity precedes the parent-edge reindexing and the spatial sum. -/
theorem jetKernelOneStep_history_row_product {q r : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ) (h : ContractionHistory q r)
    (w : Fin r → ℝ) :
    ‖contractionCovarianceProduct C h‖ * (∏ i, w i) =
      ∏ i, ‖C (jetKernelOneStepHistoryBlackEmbedding h i)
        (jetKernelOneStepHistoryWhiteEmbedding h i)‖ * w i := by
  rw [jetKernelOneStep_history_covariance_prod, norm_prod, Finset.prod_mul_distrib]

/-- A translated dimensionless line row, including its actual offset. -/
@[expose] noncomputable def jetKernelOneStepDimensionlessRow
    (s cΓ κ : ℝ) (g : ℤ × ℤ → ℂ) (offset : ℤ × ℤ)
    (x : ℤ × ℤ) : ℝ :=
  s ^ 2 * (‖g (x + offset)‖ / (cΓ * s)) *
    Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement (x + offset)‖))

/-- (G1) is the summability and bound of a single
jet-rescaled physical line. The conclusion is uniform in its actual
child-coordinate offset, on the unchanged lattice, with row bound
`c₁/cΓ`. It retains the exact `s²` measure factor. -/
theorem jetKernelOneStep_dimensionless_row_sum
    (s cΓ c₁ κ : ℝ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (g : ℤ × ℤ → ℂ)
    (hg : Summable (fun x => ‖g x‖ *
      Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement x‖))))
    (hb : (∑' x, ‖g x‖ *
      Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement x‖))) ≤ c₁ / s)
    (offset : ℤ × ℤ) :
    Summable (jetKernelOneStepDimensionlessRow s cΓ κ g offset) ∧
    (∑' x, jetKernelOneStepDimensionlessRow s cΓ κ g offset x) =
      (s / cΓ) * ∑' x, ‖g x‖ *
        Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement x‖)) ∧
    (∑' x, jetKernelOneStepDimensionlessRow s cΓ κ g offset x) ≤ c₁ / cΓ := by
  have he (x : ℤ × ℤ) : jetKernelOneStepDimensionlessRow s cΓ κ g 0 x =
      (s / cΓ) * (‖g x‖ *
        Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement x‖))) := by
    simp only [jetKernelOneStepDimensionlessRow, add_zero]
    field_simp
  have hsum : Summable (jetKernelOneStepDimensionlessRow s cΓ κ g 0) := by
    change Summable (fun x => jetKernelOneStepDimensionlessRow s cΓ κ g 0 x)
    simp_rw [he]
    exact hg.mul_left _
  have ht := (Equiv.addRight offset).tsum_eq
    (jetKernelOneStepDimensionlessRow s cΓ κ g 0)
  have hs' := (Equiv.addRight offset).summable_iff.mpr hsum
  have hc (x : ℤ × ℤ) :
      jetKernelOneStepDimensionlessRow s cΓ κ g 0 ((Equiv.addRight offset) x) =
      jetKernelOneStepDimensionlessRow s cΓ κ g offset x := by
    simp only [jetKernelOneStepDimensionlessRow, Equiv.coe_addRight, add_zero]
  change Summable (fun x => jetKernelOneStepDimensionlessRow s cΓ κ g 0
    ((Equiv.addRight offset) x)) at hs'
  simp_rw [hc] at ht hs'
  have hbase := jetKernelOneStep_dimensionless_tree_line s c₁ cΓ hs hcΓ g
    (fun x => Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement x‖))) hb
  have h0 : (∑' x, jetKernelOneStepDimensionlessRow s cΓ κ g 0 x) =
      ∑' x, s ^ 2 * (‖g x‖ / (cΓ * s)) *
        Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement x‖)) := by
    simp only [jetKernelOneStepDimensionlessRow, add_zero]
  exact ⟨hs', ht.trans (h0.trans hbase.1), ht.trans_le (h0.trans_le hbase.2)⟩

end TiltedIsing.Impl.RG

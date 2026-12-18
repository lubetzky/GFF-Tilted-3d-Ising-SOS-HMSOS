-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWWellShapedAPI

/-! # KSW well-shaped API, additions

(a) `positiveNode P z H → H.PosDef`; (b) `quadratic (transformed E H) x = quadratic H (E⁻¹ x)` and
the expansion of `quadratic` used by `kswPDSet`; (c) `|x|² ≤ 2 C det |E⁻¹ x|²`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

/-- Positive-definiteness from the symmetric/diagonal/determinant data of a node. -/
theorem ksw_posDef_of_entries {H : Hessian} (hs : H 0 1 = H 1 0) (ha : 0 < H 0 0)
    (hd : 0 < H.det) : H.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hs]
  · rw [Matrix.det_fin_two] at hd
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [← hs] at hd ⊢
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i <;> simp [h0, h1])
      rw [h1]
      nlinarith [mul_pos ha (mul_self_pos.mpr h0)]
    · nlinarith [sq_nonneg (H 0 0 * x 0 + H 0 1 * x 1), mul_pos hd (mul_self_pos.mpr h1)]

/-- (a) The Hessian of a `positiveNode` is positive definite. -/
theorem ksw_positiveNode_posDef {P : TorusPoint → ℝ} {p : TorusPoint} {H : Hessian}
    (hp : positiveNode P p H) : H.PosDef :=
  ksw_posDef_of_entries hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2.1

/-- (b) `quadratic` of the transformed Hessian. -/
theorem ksw_quadratic_transformed (E : PeriodMatrix) (H : Hessian) (x : I2 → ℝ) :
    quadratic (transformed E H) x = quadratic H ((realPeriod E)⁻¹ *ᵥ x) := by
  rw [quadratic, quadratic, transformed, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- (b) Expansion of `quadratic`, in the form used by `kswPDSet`. -/
theorem ksw_quadratic_expand (A : Hessian) (x : I2 → ℝ) :
    quadratic A x = x 0 * A 0 0 * x 0 + x 0 * A 0 1 * x 1 + x 1 * A 1 0 * x 0 +
      x 1 * A 1 1 * x 1 := by
  simp only [quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-- Membership in `kswPDSet` as a lower bound on `quadratic`. -/
theorem ksw_mem_kswPDSet_iff {c B : ℝ} {A : Hessian} :
    A ∈ kswPDSet c B ↔ A 0 1 = A 1 0 ∧ (∀ i j, |A i j| ≤ B) ∧
      ∀ x : I2 → ℝ, c * (x 0 ^ 2 + x 1 ^ 2) ≤ quadratic A x := by
  simp only [kswPDSet, Set.mem_setOf_eq, ksw_quadratic_expand]

/-- (c) `kswAdj_lower` in `E⁻¹` form: `|x|² ≤ 2 C det |E⁻¹ x|²`. -/
theorem ksw_inv_lower {C : ℝ} {E : PeriodMatrix} (hw : wellShaped C E) (x : I2 → ℝ) :
    x 0 ^ 2 + x 1 ^ 2 ≤ 2 * C * (E.det : ℝ) *
      (((realPeriod E)⁻¹ *ᵥ x) 0 ^ 2 + ((realPeriod E)⁻¹ *ᵥ x) 1 ^ 2) := by
  have hE := hw.1
  have hd : (0 : ℝ) < E.det := by exact_mod_cast hE
  have h := kswAdj_lower hw (x 0) (x 1)
  have e0 : ((realPeriod E)⁻¹ *ᵥ x) 0 =
      (E.det : ℝ)⁻¹ * (kswAdj E 0 0 * x 0 + kswAdj E 0 1 * x 1) := by
    rw [kswRealPeriod_inv hE]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have e1 : ((realPeriod E)⁻¹ *ᵥ x) 1 =
      (E.det : ℝ)⁻¹ * (kswAdj E 1 0 * x 0 + kswAdj E 1 1 * x 1) := by
    rw [kswRealPeriod_inv hE]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [e0, e1]
  set y0 := kswAdj E 0 0 * x 0 + kswAdj E 0 1 * x 1
  set y1 := kswAdj E 1 0 * x 0 + kswAdj E 1 1 * x 1
  have e : 2 * C * (E.det : ℝ) * (((E.det : ℝ)⁻¹ * y0) ^ 2 + ((E.det : ℝ)⁻¹ * y1) ^ 2)
      = 2 * C * (y0 ^ 2 + y1 ^ 2) / (E.det : ℝ) := by field_simp
  rw [e, le_div_iff₀ hd]
  linarith

end

end TiltedIsing.KSWDraft

end


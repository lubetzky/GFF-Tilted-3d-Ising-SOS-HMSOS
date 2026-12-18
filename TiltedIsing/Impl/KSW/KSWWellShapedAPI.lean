-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWGridAPI

/-! # KSW well-shaped API

For `wellShaped C E`: entries of `(realPeriod E)⁻¹` are `≤ √C / √det`; `det • transformed E H`
lies in an explicit compact set of positive-definite matrices; `shape (transformed E H)` lies in
an explicit compact subset of the upper half-plane. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

/-- The adjugate of the real period matrix, entrywise. -/
def kswAdj (E : PeriodMatrix) : Hessian :=
  !![(E 1 1 : ℝ), -(E 0 1 : ℝ); -(E 1 0 : ℝ), (E 0 0 : ℝ)]

theorem kswRealPeriod_mul_adj (E : PeriodMatrix) :
    realPeriod E * kswAdj E = (E.det : ℝ) • (1 : Hessian) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realPeriod, kswAdj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem kswRealPeriod_inv {E : PeriodMatrix} (hE : 0 < E.det) :
    (realPeriod E)⁻¹ = (E.det : ℝ)⁻¹ • kswAdj E := by
  have hd : (E.det : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, kswRealPeriod_mul_adj, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem kswAdj_sq_le {C : ℝ} {E : PeriodMatrix} (hw : wellShaped C E) (i j : I2) :
    (kswAdj E i j) ^ 2 ≤ C * E.det := by
  have h0 := (hw.2 0).1
  have h1 := (hw.2 1).1
  simp only [rowSq] at h0 h1
  fin_cases i <;> fin_cases j <;> simp [kswAdj] <;> nlinarith [sq_nonneg (E 0 0 : ℝ), sq_nonneg (E 0 1 : ℝ), sq_nonneg (E 1 0 : ℝ), sq_nonneg (E 1 1 : ℝ)]

/-- Entries of `E⁻¹` are bounded by `√C / √det`. -/
theorem kswRealPeriod_inv_entry_le {C : ℝ} {E : PeriodMatrix} (hw : wellShaped C E) (i j : I2) :
    |(realPeriod E)⁻¹ i j| ≤ Real.sqrt C / Real.sqrt (E.det : ℝ) := by
  have hE := hw.1
  have hd : (0 : ℝ) < E.det := by exact_mod_cast hE
  have hC : 0 ≤ C := by
    have := (hw.2 0).2
    have h2 : 0 ≤ rowSq E 0 := by unfold rowSq; positivity
    by_contra hneg
    have hneg := not_le.1 hneg
    nlinarith
  rw [kswRealPeriod_inv hE, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hd)]
  have h1 : |kswAdj E i j| ≤ Real.sqrt (C * E.det) := Real.abs_le_sqrt (kswAdj_sq_le hw i j)
  rw [Real.sqrt_mul hC] at h1
  have hs : 0 < Real.sqrt (E.det : ℝ) := Real.sqrt_pos.2 hd
  have hss : Real.sqrt (E.det : ℝ) * Real.sqrt (E.det : ℝ) = E.det := Real.mul_self_sqrt hd.le
  calc (E.det : ℝ)⁻¹ * |kswAdj E i j| ≤ (E.det : ℝ)⁻¹ * (Real.sqrt C * Real.sqrt E.det) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hd.le)
    _ = Real.sqrt C / Real.sqrt (E.det : ℝ) := by
        have : (E.det : ℝ)⁻¹ = (Real.sqrt E.det)⁻¹ * (Real.sqrt E.det)⁻¹ := by
          rw [← mul_inv, hss]
        rw [this]; field_simp

/-- Explicit set of symmetric `2×2` matrices with entries `≤ B` and quadratic form `≥ c|x|²`. -/
def kswPDSet (c B : ℝ) : Set Hessian :=
  {A | A 0 1 = A 1 0 ∧ (∀ i j, |A i j| ≤ B) ∧ ∀ x : I2 → ℝ,
    c * (x 0 ^ 2 + x 1 ^ 2) ≤
      x 0 * A 0 0 * x 0 + x 0 * A 0 1 * x 1 + x 1 * A 1 0 * x 0 + x 1 * A 1 1 * x 1}

theorem isClosed_kswPDSet (c B : ℝ) : IsClosed (kswPDSet c B) := by
  have h1 : IsClosed {A : Hessian | A 0 1 = A 1 0} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {A : Hessian | ∀ i j, |A i j| ≤ B} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {A : Hessian | ∀ x : I2 → ℝ, c * (x 0 ^ 2 + x 1 ^ 2) ≤
      x 0 * A 0 0 * x 0 + x 0 * A 0 1 * x 1 + x 1 * A 1 0 * x 0 + x 1 * A 1 1 * x 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem isCompact_kswPDSet (c B : ℝ) : IsCompact (kswPDSet c B) := by
  have hc : IsCompact (Set.pi Set.univ fun _ : I2 => Set.pi Set.univ fun _ : I2 => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hc.of_isClosed_subset (isClosed_kswPDSet c B) ?_
  intro A hA i _ j _
  exact abs_le.1 (hA.2.1 i j)

/-- Explicit compact subset of the upper half-plane. -/
def kswShapeSet (m R : ℝ) : Set ℂ := {z | m ≤ z.im ∧ ‖z‖ ≤ R}

theorem isCompact_kswShapeSet (m R : ℝ) : IsCompact (kswShapeSet m R) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
      (fun z hz => by simpa using hz.2)

theorem kswShapeSet_subset_upperHalfPlane {m R : ℝ} (hm : 0 < m) :
    kswShapeSet m R ⊆ {z : ℂ | 0 < z.im} := fun _ hz => lt_of_lt_of_le hm hz.1

/-- Lower bound of a positive-definite quadratic form on `ℝ²`. -/
theorem kswPosDef_lower {H : Hessian} (hH : H.PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ y0 y1 : ℝ, l * (y0 ^ 2 + y1 ^ 2) ≤
      y0 * H 0 0 * y0 + y0 * H 0 1 * y1 + y1 * H 1 0 * y0 + y1 * H 1 1 * y1 := by
  have hsym : H 1 0 = H 0 1 := by
    simpa only [star_trivial] using (hH.isHermitian.apply 1 0).symm
  have ha : 0 < H 0 0 := hH.diag_pos
  have he : 0 < H 1 1 := hH.diag_pos
  have hd : 0 < H.det := hH.det_pos
  rw [Matrix.det_fin_two, hsym] at hd
  set a := H 0 0
  set b := H 0 1
  set e := H 1 1
  set l := (a * e - b * b) / (a + e) with hldef
  have hae : 0 < a + e := by linarith
  have hl : l * (a + e) = a * e - b * b := by rw [hldef]; field_simp
  have hlpos : 0 < l := div_pos hd hae
  have hal : 0 < a - l := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith [sq_nonneg b, mul_nonneg (neg_nonneg.2 (sub_nonpos.2 (sub_nonpos.1 h'))) hae.le,
      mul_pos ha ha]
  refine ⟨l, hlpos, fun y0 y1 => ?_⟩
  rw [hsym]
  have key : (a - l) * (y0 * a * y0 + y0 * b * y1 + y1 * b * y0 + y1 * e * y1
      - l * (y0 ^ 2 + y1 ^ 2)) = ((a - l) * y0 + b * y1) ^ 2 + l ^ 2 * y1 ^ 2 := by
    linear_combination (-(y1 ^ 2)) * hl
  by_contra hn
  have hn' := not_le.1 hn
  have := mul_neg_of_pos_of_neg hal (sub_neg.2 hn')
  nlinarith [sq_nonneg ((a - l) * y0 + b * y1), sq_nonneg (l * y1)]

theorem kswWellShaped_mono {C C' : ℝ} {E : PeriodMatrix} (h : C ≤ C') (hw : wellShaped C E) :
    wellShaped C' E := by
  refine ⟨hw.1, fun i => ⟨?_, ?_⟩⟩
  · have hd : (0 : ℝ) < E.det := by exact_mod_cast hw.1
    exact (hw.2 i).1.trans (mul_le_mul_of_nonneg_right h hd.le)
  · have hr : 0 ≤ rowSq E i := by unfold rowSq; positivity
    exact (hw.2 i).2.trans (mul_le_mul_of_nonneg_right h hr)

/-- Lower bound for the adjugate: `det · |x|² ≤ 2 C (|adj x|²)`. -/
theorem kswAdj_lower {C : ℝ} {E : PeriodMatrix} (hw : wellShaped C E) (x0 x1 : ℝ) :
    (E.det : ℝ) * (x0 ^ 2 + x1 ^ 2) ≤ 2 * C *
      ((kswAdj E 0 0 * x0 + kswAdj E 0 1 * x1) ^ 2 + (kswAdj E 1 0 * x0 + kswAdj E 1 1 * x1) ^ 2) := by
  have hd : (0 : ℝ) < E.det := by exact_mod_cast hw.1
  have h0 := (hw.2 0).1
  have h1 := (hw.2 1).1
  simp only [rowSq] at h0 h1
  simp only [kswAdj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  set a : ℝ := (E 0 0 : ℝ)
  set b : ℝ := (E 0 1 : ℝ)
  set c : ℝ := (E 1 0 : ℝ)
  set e : ℝ := (E 1 1 : ℝ)
  have hdet : (E.det : ℝ) = a * e - b * c := by
    simp [Matrix.det_fin_two, a, b, c, e]
  set y0 := e * x0 + -b * x1
  set y1 := -c * x0 + a * x1
  have hx0 : (E.det : ℝ) * x0 = a * y0 + b * y1 := by rw [hdet]; simp only [y0, y1]; ring
  have hx1 : (E.det : ℝ) * x1 = c * y0 + e * y1 := by rw [hdet]; simp only [y0, y1]; ring
  have k0 : ((E.det : ℝ) * x0) ^ 2 ≤ (a ^ 2 + b ^ 2) * (y0 ^ 2 + y1 ^ 2) := by
    rw [hx0]; nlinarith [sq_nonneg (a * y1 - b * y0)]
  have k1 : ((E.det : ℝ) * x1) ^ 2 ≤ (c ^ 2 + e ^ 2) * (y0 ^ 2 + y1 ^ 2) := by
    rw [hx1]; nlinarith [sq_nonneg (c * y1 - e * y0)]
  have hy : 0 ≤ y0 ^ 2 + y1 ^ 2 := by positivity
  have k2 : (E.det : ℝ) * ((E.det : ℝ) * (x0 ^ 2 + x1 ^ 2)) ≤
      (E.det : ℝ) * (2 * C * (y0 ^ 2 + y1 ^ 2)) := by
    nlinarith [mul_le_mul_of_nonneg_right h0 hy, mul_le_mul_of_nonneg_right h1 hy]
  exact le_of_mul_le_mul_left k2 hd

/-- Entry formula for `det • transformed`. -/
theorem kswDetSmul_transformed {E : PeriodMatrix} (hE : 0 < E.det) (H : Hessian) :
    (E.det : ℝ) • transformed E H = (E.det : ℝ)⁻¹ • ((kswAdj E)ᵀ * H * kswAdj E) := by
  have hd : (E.det : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  rw [transformed, kswRealPeriod_inv hE, Matrix.transpose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  field_simp

theorem kswDetSmul_transformed_apply {E : PeriodMatrix} (hE : 0 < E.det) (H : Hessian) (i j : I2) :
    ((E.det : ℝ) • transformed E H) i j = (E.det : ℝ)⁻¹ *
      (kswAdj E 0 i * H 0 0 * kswAdj E 0 j + kswAdj E 0 i * H 0 1 * kswAdj E 1 j +
       kswAdj E 1 i * H 1 0 * kswAdj E 0 j + kswAdj E 1 i * H 1 1 * kswAdj E 1 j) := by
  rw [kswDetSmul_transformed hE, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

theorem kswDetSmul_transformed_det {E : PeriodMatrix} (hE : 0 < E.det) (H : Hessian) :
    ((E.det : ℝ) • transformed E H).det = H.det := by
  have hd : (E.det : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hN : (kswAdj E).det = E.det := by
    simp [kswAdj, Matrix.det_fin_two]; ring
  rw [kswDetSmul_transformed hE, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hN]
  simp only [Fintype.card_fin]
  field_simp

theorem kswShape_smul {r : ℝ} (hr : 0 < r) (M : Hessian) : shape (r • M) = shape M := by
  unfold shape
  rw [Matrix.det_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Fintype.card_fin, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  push_cast
  have : (-((r : ℂ) * (M 0 1 : ℂ)) + Complex.I * ((r : ℂ) * (Real.sqrt M.det : ℂ))) =
      (r : ℂ) * (-(M 0 1 : ℂ) + Complex.I * (Real.sqrt M.det : ℂ)) := by ring
  rw [this, mul_div_mul_left _ _ (by exact_mod_cast hr.ne')]

/-- `det • transformed E H` lies in an explicit compact set of positive-definite matrices. -/
theorem kswDetSmul_transformed_mem {H : Hessian} (hH : H.PosDef) {l : ℝ} (hl : 0 < l)
    (hlow : ∀ y0 y1 : ℝ, l * (y0 ^ 2 + y1 ^ 2) ≤
      y0 * H 0 0 * y0 + y0 * H 0 1 * y1 + y1 * H 1 0 * y0 + y1 * H 1 1 * y1)
    {C : ℝ} (hC : 1 ≤ C) {E : PeriodMatrix} (hw : wellShaped C E) :
    (E.det : ℝ) • transformed E H ∈
      kswPDSet (l / (2 * C)) (C * (|H 0 0| + |H 0 1| + |H 1 0| + |H 1 1|) + 1) := by
  have hE := hw.1
  have hd : (0 : ℝ) < E.det := by exact_mod_cast hE
  have hsym : H 1 0 = H 0 1 := by
    simpa only [star_trivial] using (hH.isHermitian.apply 1 0).symm
  have hC0 : 0 < C := by linarith
  have ent := kswDetSmul_transformed_apply hE H
  refine ⟨?_, ?_, ?_⟩
  · rw [ent, ent, hsym]; ring
  · intro i j
    rw [ent]
    set s := Real.sqrt (C * E.det) with hs
    have hss : s * s = C * E.det := Real.mul_self_sqrt (by positivity)
    have hN : ∀ k i, |kswAdj E k i| ≤ s := fun k i => Real.abs_le_sqrt (kswAdj_sq_le hw k i)
    have t : ∀ k l : I2, |kswAdj E k i * H k l * kswAdj E l j| ≤ C * E.det * |H k l| := by
      intro k l'
      rw [abs_mul, abs_mul, ← hss]
      calc |kswAdj E k i| * |H k l'| * |kswAdj E l' j| = (|kswAdj E k i| * |kswAdj E l' j|) * |H k l'| := by ring
        _ ≤ (s * s) * |H k l'| :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hN k i) (hN l' j) (abs_nonneg _)
            ((abs_nonneg _).trans (hN k i))) (abs_nonneg _)
    rw [abs_mul, abs_of_pos (inv_pos.2 hd)]
    have hsum : |kswAdj E 0 i * H 0 0 * kswAdj E 0 j + kswAdj E 0 i * H 0 1 * kswAdj E 1 j +
        kswAdj E 1 i * H 1 0 * kswAdj E 0 j + kswAdj E 1 i * H 1 1 * kswAdj E 1 j| ≤
        C * E.det * (|H 0 0| + |H 0 1| + |H 1 0| + |H 1 1|) := by
      have key4 : ∀ p q r u : ℝ, |p + q + r + u| ≤ |p| + |q| + |r| + |u| := by
        intro p q r u
        exact abs_le.2 ⟨by linarith [neg_abs_le p, neg_abs_le q, neg_abs_le r, neg_abs_le u],
          by linarith [le_abs_self p, le_abs_self q, le_abs_self r, le_abs_self u]⟩
      refine (key4 _ _ _ _).trans ?_
      nlinarith [t 0 0, t 0 1, t 1 0, t 1 1]
    calc (E.det : ℝ)⁻¹ * _ ≤ (E.det : ℝ)⁻¹ * (C * E.det * (|H 0 0| + |H 0 1| + |H 1 0| + |H 1 1|)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hd.le)
      _ = C * (|H 0 0| + |H 0 1| + |H 1 0| + |H 1 1|) := by field_simp
      _ ≤ _ := by linarith
  · intro x
    have hq : ∀ x0 x1 : ℝ, x0 * ((E.det : ℝ) • transformed E H) 0 0 * x0 +
        x0 * ((E.det : ℝ) • transformed E H) 0 1 * x1 +
        x1 * ((E.det : ℝ) • transformed E H) 1 0 * x0 +
        x1 * ((E.det : ℝ) • transformed E H) 1 1 * x1 =
        (E.det : ℝ)⁻¹ * (
          (kswAdj E 0 0 * x0 + kswAdj E 0 1 * x1) * H 0 0 * (kswAdj E 0 0 * x0 + kswAdj E 0 1 * x1) +
          (kswAdj E 0 0 * x0 + kswAdj E 0 1 * x1) * H 0 1 * (kswAdj E 1 0 * x0 + kswAdj E 1 1 * x1) +
          (kswAdj E 1 0 * x0 + kswAdj E 1 1 * x1) * H 1 0 * (kswAdj E 0 0 * x0 + kswAdj E 0 1 * x1) +
          (kswAdj E 1 0 * x0 + kswAdj E 1 1 * x1) * H 1 1 * (kswAdj E 1 0 * x0 + kswAdj E 1 1 * x1)) := by
      intro x0 x1
      simp only [ent]
      ring
    rw [hq]
    have h1 := hlow (kswAdj E 0 0 * x 0 + kswAdj E 0 1 * x 1) (kswAdj E 1 0 * x 0 + kswAdj E 1 1 * x 1)
    have h2 := kswAdj_lower hw (x 0) (x 1)
    have h2' : (E.det : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ 2 * C *
        ((kswAdj E 0 0 * x 0 + kswAdj E 0 1 * x 1) ^ 2 + (kswAdj E 1 0 * x 0 + kswAdj E 1 1 * x 1) ^ 2) := h2
    set Y := (kswAdj E 0 0 * x 0 + kswAdj E 0 1 * x 1) ^ 2 + (kswAdj E 1 0 * x 0 + kswAdj E 1 1 * x 1) ^ 2
    have hY : (E.det : ℝ) * (x 0 ^ 2 + x 1 ^ 2) / (2 * C) ≤ Y := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have : l / (2 * C) * (x 0 ^ 2 + x 1 ^ 2) = (E.det : ℝ)⁻¹ * (l * ((E.det : ℝ) * (x 0 ^ 2 + x 1 ^ 2) / (2 * C))) := by
      field_simp
    rw [this]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hl.le)
      (inv_nonneg.2 hd.le)).trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hd.le))

theorem kswShape_mem {c B : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r) {M : Hessian}
    (hA : r • M ∈ kswPDSet c B) (hD : 0 < (r • M).det) :
    shape M ∈ kswShapeSet (Real.sqrt (r • M).det / B) ((B + Real.sqrt (r • M).det) / c) := by
  rw [← kswShape_smul hr M]
  set A := r • M with hAdef
  obtain ⟨-, hb, hq⟩ := hA
  have h11 : c ≤ A 1 1 := by
    have := hq (fun i => if i = 1 then 1 else 0)
    simpa using this
  have hpos : 0 < A 1 1 := lt_of_lt_of_le hc h11
  have hB : A 1 1 ≤ B := (le_abs_self _).trans (hb 1 1)
  have hBpos : 0 < B := lt_of_lt_of_le hpos hB
  have hsq : 0 < Real.sqrt A.det := Real.sqrt_pos.2 hD
  have hz : shape A = ((-(A 0 1) / A 1 1 : ℝ) : ℂ) + ((Real.sqrt A.det / A 1 1 : ℝ) : ℂ) * Complex.I := by
    unfold shape
    have : (A 1 1 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    field_simp
  have him : (shape A).im = Real.sqrt A.det / A 1 1 := by
    rw [hz]; simp
  have hre : (shape A).re = -(A 0 1) / A 1 1 := by
    rw [hz]; simp
  refine ⟨?_, ?_⟩
  · rw [him]
    exact div_le_div₀ hsq.le le_rfl hpos hB
  · refine Complex.norm_le_abs_re_add_abs_im _ |>.trans ?_
    rw [him, hre, abs_div, abs_neg, abs_of_pos hpos, abs_of_pos (div_pos hsq hpos), add_div]
    exact add_le_add (div_le_div₀ hBpos.le (hb 0 1) hc h11)
      (div_le_div_of_nonneg_left hsq.le hc h11)

/-- Main export: uniformly over `wellShaped C E`, `det • transformed E H` lies in the compact set
`kswPDSet c B` (symmetric, entries `≤ B`, quadratic form `≥ c|x|²`, `c > 0`) and
`shape (transformed E H)` lies in the compact set `kswShapeSet m R ⊆ {Im > 0}`;
moreover `det (det • transformed E H) = det H`. -/
theorem kswWellShaped_uniform {H : Hessian} (hH : H.PosDef) (C : ℝ) :
    ∃ c B m R : ℝ, 0 < c ∧ 0 < B ∧ 0 < m ∧ ∀ E : PeriodMatrix, wellShaped C E →
      (E.det : ℝ) • transformed E H ∈ kswPDSet c B ∧
      ((E.det : ℝ) • transformed E H).det = H.det ∧
      shape (transformed E H) ∈ kswShapeSet m R := by
  obtain ⟨l, hl, hlow⟩ := kswPosDef_lower hH
  have hdet : 0 < H.det := hH.det_pos
  set C0 := max C 1 with hC0
  have h1 : 1 ≤ C0 := le_max_right _ _
  set S := |H 0 0| + |H 0 1| + |H 1 0| + |H 1 1|
  have hS : 0 ≤ S := by positivity
  have hB : 0 < C0 * S + 1 := by positivity
  refine ⟨l / (2 * C0), C0 * S + 1, Real.sqrt H.det / (C0 * S + 1), (C0 * S + 1 + Real.sqrt H.det) / (l / (2 * C0)), by positivity, hB, ?_, ?_⟩
  · exact div_pos (Real.sqrt_pos.2 hdet) hB
  · intro E hw
    have hw0 := kswWellShaped_mono (le_max_left C 1) hw
    have hd : (0 : ℝ) < E.det := by exact_mod_cast hw.1
    have hmem := kswDetSmul_transformed_mem hH hl hlow h1 hw0
    have hD := kswDetSmul_transformed_det hw.1 H
    refine ⟨hmem, hD, ?_⟩
    have := kswShape_mem (by positivity) hd hmem (by rw [hD]; exact hdet)
    rwa [hD] at this

end

end TiltedIsing.KSWDraft

end


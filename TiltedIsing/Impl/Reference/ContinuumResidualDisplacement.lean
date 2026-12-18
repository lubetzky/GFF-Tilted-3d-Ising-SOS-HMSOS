-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumDisplacedGram
public import TiltedIsing.Impl.Reference.ContinuumShellDeterminant
import all TiltedIsing.Impl.Reference.ContinuumShellDeterminant
import TiltedIsing.Impl.RG.FatPatternResidualGramDeterminant
import Mathlib.Tactic

/-! # Displacement of one occurrence in a whole residual determinant -/

public section

open Filter
open scoped InnerProductSpace TensorProduct Topology Matrix

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters Matrix

/-- A difference of two whole interpolated determinants with one moved
black occurrence is the determinant with the difference of its two Gram
vectors in that row. The other occurrences keep their original positions
and interpolation factors (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_det_interpolatedGram_updateRow_sub_le
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (A B : Fin n → H) (α β : Fin n → E)
    (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ i, ‖β i‖ = 1)
    (i : Fin n) (a : H) :
    let M (V : Fin n → H) : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun k l => ⟪α k, β l⟫_ℂ * ⟪V k, B l⟫_ℂ
    ‖(M (Function.update A i a)).det - (M A).det‖ ≤
      (‖a - A i‖ * ∏ k ∈ Finset.univ.erase i, ‖A k‖) * ∏ l, ‖B l‖ := by
  intro M
  let row (x : H) (l : Fin n) := ⟪α i, β l⟫_ℂ * ⟪x, B l⟫_ℂ
  have hrow (x : H) : (M A).updateRow i (row x) = M (Function.update A i x) := by
    ext k l
    by_cases hk : k = i
    · subst k
      simp [M, row]
    · rw [Matrix.updateRow_ne hk]
      simp [M, Function.update_of_ne hk]
  have hsub : row (a - A i) + row (A i) = row a := by
    funext l
    simp [row, mul_sub]
  have hsame : Function.update A i (A i) = A := by simp
  have hdet := Matrix.det_updateRow_add (M A) i (row (a - A i)) (row (A i))
  rw [hsub, hrow, hrow, hrow, hsame] at hdet
  rw [← eq_sub_of_add_eq hdet.symm]
  let V := Function.update A i (a - A i)
  have hmatrix : M V = (Matrix.of fun k l => ⟪α k ⊗ₜ[ℂ] V k, β l ⊗ₜ[ℂ] B l⟫_ℂ) := by
    ext k l
    exact (TensorProduct.inner_tmul ℂ _ _ _ _).symm
  rw [show M (Function.update A i (a - A i)) = M V by rfl, hmatrix]
  have hbound := fatPatternGramHadamard (fun k => α k ⊗ₜ[ℂ] V k) (fun l => β l ⊗ₜ[ℂ] B l)
  simp_rw [TensorProduct.norm_tmul, hα, hβ, one_mul] at hbound
  refine hbound.trans_eq ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ‖V k‖) (Finset.mem_univ i)]
  simp only [V, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private theorem norm_det_interpolatedGram_updateRow_sub_uniform_le
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (A B : Fin n → H) (α β : Fin n → E) (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ i, ‖β i‖ = 1)
    (i : Fin n) (a : H) {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hA : ∀ k, ‖A k‖ ≤ R) (hB : ∀ k, ‖B k‖ ≤ R) (ha : ‖a - A i‖ ≤ d * R) :
    let M (V : Fin n → H) : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun k l => ⟪α k, β l⟫_ℂ * ⟪V k, B l⟫_ℂ
    ‖(M (Function.update A i a)).det - (M A).det‖ ≤ d * (R ^ 2) ^ n := by
  intro M
  refine (norm_det_interpolatedGram_updateRow_sub_le A B α β hα hβ i a).trans ?_
  calc
    _ ≤ ((d * R) * ∏ _k ∈ Finset.univ.erase i, R) * ∏ _l : Fin n, R := by
      refine mul_le_mul (mul_le_mul ha ?_ (by positivity) (mul_nonneg hd hR)) ?_ ?_ ?_
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hA k)
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hB l)
      · positivity
      · positivity
    _ = _ := by
      rw [mul_assoc d R, Finset.mul_prod_erase Finset.univ (fun _ : Fin n => R) (Finset.mem_univ i),
        mul_assoc d]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_two, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]

private theorem norm_det_interpolatedGram_updateCol_sub_uniform_le
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (A B : Fin n → H) (α β : Fin n → E) (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ i, ‖β i‖ = 1)
    (i : Fin n) (b : H) {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hA : ∀ k, ‖A k‖ ≤ R) (hB : ∀ k, ‖B k‖ ≤ R) (hb : ‖b - B i‖ ≤ d * R) :
    let M (V : Fin n → H) : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun k l => ⟪α k, β l⟫_ℂ * ⟪A k, V l⟫_ℂ
    ‖(M (Function.update B i b)).det - (M B).det‖ ≤ d * (R ^ 2) ^ n := by
  intro M
  have hM (V : Fin n → H) : (M V)ᴴ =
      Matrix.of fun k l => ⟪β k, α l⟫_ℂ * ⟪V k, A l⟫_ℂ := by
    ext k l
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, ← starRingEnd_apply,
      map_mul, inner_conj_symm]
  have h := norm_det_interpolatedGram_updateRow_sub_uniform_le B A β α hβ hα i b
    hR hd hB hA hb
  change ‖(Matrix.of fun k l => ⟪β k, α l⟫_ℂ * ⟪Function.update B i b k, A l⟫_ℂ).det -
    (Matrix.of fun k l => ⟪β k, α l⟫_ℂ * ⟪B k, A l⟫_ℂ).det‖ ≤ _ at h
  simpa only [← hM, Matrix.det_conjTranspose, ← star_sub, norm_star] using h

private noncomputable def finiteResidualMatrix {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P : GMT20Parameters)
    (c L : ℝ) (j : ℕ) (z : ℂ) {n : ℕ} (u v : Fin n → ℤˣ × (ℝ × ℝ))
    (α β : Fin n → E) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l => ⟪α k, β l⟫_ℂ * (if (u k).1 = (v l).1 then
    P.positionPropagator c L j z (u k).1 ((u k).2 - (v l).2) else 0)

private theorem norm_det_positionPropagator_displaceRow_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ) {L : ℝ} (hL : 0 < L) {n : ℕ}
    (u v : Fin n → ℤˣ × (ℝ × ℝ)) (α β : Fin n → E)
    (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ k, ‖β k‖ = 1) (i : Fin n) (x : ℝ × ℝ) :
    let s := ((2 : ℝ) ^ j)⁻¹
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * s
    let C b := finiteResidualMatrix P c L j z b v α β
    ‖(C (Function.update u i ((u i).1, x))).det - (C u).det‖ ≤
      (2 * (c * s) * ‖x - (u i).2‖) * Γ ^ n := by
  classical
  intro s Γ C
  let u' := Function.update u i ((u i).1, x)
  choose A B hAB hA hB hAd _ using fun w => positionPropagator_gram_displacement P hc hL j hz w
  let H := MeasureTheory.Lp ℂ 2 (infraredDiscreteMomentumMeasure (irModes c L) (adaptedMode L) (L ^ 2)⁻¹)
  let U (b : ℤˣ × (ℝ × ℝ)) : PiLp 2 (fun _ : ℤˣ => H) := PiLp.single 2 b.1 (A b.1 b.2)
  let V (b : ℤˣ × (ℝ × ℝ)) : PiLp 2 (fun _ : ℤˣ => H) := PiLp.single 2 b.1 (B b.1 b.2)
  have hC (b : Fin n → ℤˣ × (ℝ × ℝ)) : C b =
      Matrix.of fun k l => ⟪α k, β l⟫_ℂ * ⟪U (b k), V (v l)⟫_ℂ := by
    ext k l
    dsimp only [C, finiteResidualMatrix, Matrix.of_apply, U, V]
    rw [inner_chirality_single]
    congr 1
    by_cases h : (b k).1 = (v l).1
    · simpa only [← h, ite_true] using hAB (b k).1 (b k).2 (v l).2
    · simp only [ite_eq_right h]
  have hU (b : ℤˣ × (ℝ × ℝ)) : ‖U b‖ ≤ √Γ := by
    simpa only [U, PiLp.norm_single] using Real.le_sqrt_of_sq_le (hA b.1 b.2)
  have hV (b : ℤˣ × (ℝ × ℝ)) : ‖V b‖ ≤ √Γ := by
    simpa only [V, PiLp.norm_single] using Real.le_sqrt_of_sq_le (hB b.1 b.2)
  let d := 2 * (c * s) * ‖x - (u i).2‖
  have hd : 0 ≤ d := by dsimp [d, s]; positivity
  have hΓ : 0 ≤ Γ := by dsimp [Γ, s]; positivity [P.sqrtDisc_pos]
  have hUd : ‖U ((u i).1, x) - U (u i)‖ ≤ d * √Γ := by
    have hdiff := hAd (u i).1 x (u i).2
    change ‖A (u i).1 x - A (u i).1 (u i).2‖ ^ 2 ≤ d ^ 2 * Γ at hdiff
    have hfac : (d * √Γ) ^ 2 = d ^ 2 * Γ := by rw [mul_pow d (√Γ), Real.sq_sqrt hΓ]
    have h := Real.le_sqrt_of_sq_le (hdiff.trans_eq hfac.symm)
    simpa only [U, ← PiLp.single_sub, PiLp.norm_single,
      Real.sqrt_sq (mul_nonneg hd (Real.sqrt_nonneg Γ))] using h
  have hu' : (fun k => U (u' k)) = Function.update (fun k => U (u k)) i (U ((u i).1, x)) := by
    funext k
    by_cases h : k = i <;> simp [u', h]
  have hC' : C u' = Matrix.of fun k l => ⟪α k, β l⟫_ℂ *
      ⟪Function.update (fun a => U (u a)) i (U ((u i).1, x)) k, V (v l)⟫_ℂ := by
    refine (hC u').trans ?_
    ext k l
    exact congrArg (fun p : PiLp 2 (fun _ : ℤˣ => H) => ⟪α k, β l⟫_ℂ * ⟪p, V (v l)⟫_ℂ)
      (congrFun hu' k)
  have h := norm_det_interpolatedGram_updateRow_sub_uniform_le (fun k => U (u k))
    (fun l => V (v l)) α β hα hβ i (U ((u i).1, x)) (Real.sqrt_nonneg Γ) hd
    (fun k => hU (u k)) (fun l => hV (v l)) hUd
  exact (congrArg norm (congrArg₂ (fun (a b : Matrix (Fin n) (Fin n) ℂ) => a.det - b.det)
    hC' (hC u))).le.trans (h.trans_eq (congrArg (fun b : ℝ => d * b ^ n) (Real.sq_sqrt hΓ)))

private theorem norm_det_positionPropagator_displaceCol_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ) {L : ℝ} (hL : 0 < L) {n : ℕ}
    (u v : Fin n → ℤˣ × (ℝ × ℝ)) (α β : Fin n → E)
    (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ k, ‖β k‖ = 1) (i : Fin n) (x : ℝ × ℝ) :
    let s := ((2 : ℝ) ^ j)⁻¹
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * s
    let C b := finiteResidualMatrix P c L j z u b α β
    ‖(C (Function.update v i ((v i).1, x))).det - (C v).det‖ ≤
      (2 * (c * s) * ‖x - (v i).2‖) * Γ ^ n := by
  classical
  intro s Γ C
  let v' := Function.update v i ((v i).1, x)
  choose A B hAB hA hB _ hBd using fun w => positionPropagator_gram_displacement P hc hL j hz w
  let H := MeasureTheory.Lp ℂ 2 (infraredDiscreteMomentumMeasure (irModes c L) (adaptedMode L) (L ^ 2)⁻¹)
  let U (b : ℤˣ × (ℝ × ℝ)) : PiLp 2 (fun _ : ℤˣ => H) := PiLp.single 2 b.1 (A b.1 b.2)
  let V (b : ℤˣ × (ℝ × ℝ)) : PiLp 2 (fun _ : ℤˣ => H) := PiLp.single 2 b.1 (B b.1 b.2)
  have hC (b : Fin n → ℤˣ × (ℝ × ℝ)) : C b =
      Matrix.of fun k l => ⟪α k, β l⟫_ℂ * ⟪U (u k), V (b l)⟫_ℂ := by
    ext k l
    dsimp only [C, finiteResidualMatrix, Matrix.of_apply, U, V]
    rw [inner_chirality_single]
    congr 1
    by_cases h : (u k).1 = (b l).1
    · simpa only [← h, ite_true] using hAB (u k).1 (u k).2 (b l).2
    · simp only [ite_eq_right h]
  have hU (b : ℤˣ × (ℝ × ℝ)) : ‖U b‖ ≤ √Γ := by
    simpa only [U, PiLp.norm_single] using Real.le_sqrt_of_sq_le (hA b.1 b.2)
  have hV (b : ℤˣ × (ℝ × ℝ)) : ‖V b‖ ≤ √Γ := by
    simpa only [V, PiLp.norm_single] using Real.le_sqrt_of_sq_le (hB b.1 b.2)
  let d := 2 * (c * s) * ‖x - (v i).2‖
  have hd : 0 ≤ d := by dsimp [d, s]; positivity
  have hΓ : 0 ≤ Γ := by dsimp [Γ, s]; positivity [P.sqrtDisc_pos]
  have hVd : ‖V ((v i).1, x) - V (v i)‖ ≤ d * √Γ := by
    have hdiff := hBd (v i).1 x (v i).2
    change ‖B (v i).1 x - B (v i).1 (v i).2‖ ^ 2 ≤ d ^ 2 * Γ at hdiff
    have hfac : (d * √Γ) ^ 2 = d ^ 2 * Γ := by rw [mul_pow d (√Γ), Real.sq_sqrt hΓ]
    have h := Real.le_sqrt_of_sq_le (hdiff.trans_eq hfac.symm)
    simpa only [V, ← PiLp.single_sub, PiLp.norm_single,
      Real.sqrt_sq (mul_nonneg hd (Real.sqrt_nonneg Γ))] using h
  have hv' : (fun k => V (v' k)) = Function.update (fun k => V (v k)) i (V ((v i).1, x)) := by
    funext k
    by_cases h : k = i <;> simp [v', h]
  have hC' : C v' = Matrix.of fun k l => ⟪α k, β l⟫_ℂ *
      ⟪U (u k), Function.update (fun a => V (v a)) i (V ((v i).1, x)) l⟫_ℂ := by
    refine (hC v').trans ?_
    ext k l
    exact congrArg (fun p : PiLp 2 (fun _ : ℤˣ => H) => ⟪α k, β l⟫_ℂ * ⟪U (u k), p⟫_ℂ)
      (congrFun hv' l)
  have h := norm_det_interpolatedGram_updateCol_sub_uniform_le (fun k => U (u k))
    (fun l => V (v l)) α β hα hβ i (V ((v i).1, x)) (Real.sqrt_nonneg Γ) hd
    (fun k => hU (u k)) (fun l => hV (v l)) hVd
  exact (congrArg norm (congrArg₂ (fun (a b : Matrix (Fin n) (Fin n) ℂ) => a.det - b.det)
    hC' (hC v))).le.trans (h.trans_eq (congrArg (fun b : ℝ => d * b ^ n) (Real.sq_sqrt hΓ)))

/-- A black occurrence displaced in a whole interpolated residual determinant
on the absorbed planar shell costs its displacement times the shell radius.
The bound includes coincident positions and singular residual matrices. -/
theorem norm_det_absorbedPlanarShell_displaceRow_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ) {n : ℕ}
    (u v : Fin n → ℤˣ × (ℝ × ℝ)) (α β : Fin n → E)
    (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ k, ‖β k‖ = 1) (i : Fin n) (x : ℝ × ℝ) :
    let s := ((2 : ℝ) ^ j)⁻¹
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * s
    let M (b : Fin n → ℤˣ × (ℝ × ℝ)) : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun k l => ⟪α k, β l⟫_ℂ * absorbedPlanarShellEntry P c j z (b k) (v l)
    ‖(M (Function.update u i ((u i).1, x))).det - (M u).det‖ ≤
      (2 * (c * s) * ‖x - (u i).2‖) * Γ ^ n := by
  intro s Γ M
  have hlim (b : Fin n → ℤˣ × (ℝ × ℝ)) :
      Tendsto (fun L => (finiteResidualMatrix P c L j z b v α β).det) atTop (𝓝 (M b).det) := by
    have hdet : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => X.det) := continuous_id.matrix_det
    apply (hdet.tendsto (M b)).comp
    refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => ?_
    by_cases h : (b k).1 = (v l).1
    · simpa only [finiteResidualMatrix, M, Matrix.of_apply, absorbedPlanarShellEntry, ite_eq_left h] using
        (tendsto_positionPropagator_absorbedPlanarShell P hc (by linarith) j (b k).1
          ((b k).2 - (v l).2)).const_mul ⟪α k, β l⟫_ℂ
    · simp only [finiteResidualMatrix, M, Matrix.of_apply, absorbedPlanarShellEntry, ite_eq_right h, mul_zero]
      exact tendsto_const_nhds
  apply le_of_tendsto ((hlim (Function.update u i ((u i).1, x))).sub (hlim u)).norm
  exact (eventually_gt_atTop (0 : ℝ)).mono fun L hL =>
    norm_det_positionPropagator_displaceRow_le P hc hz j hL u v α β hα hβ i x

/-- A white occurrence displaced in a whole interpolated residual determinant
on the absorbed planar shell costs its displacement times the shell radius.
The bound includes coincident positions and singular residual matrices. -/
theorem norm_det_absorbedPlanarShell_displaceCol_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ) {n : ℕ}
    (u v : Fin n → ℤˣ × (ℝ × ℝ)) (α β : Fin n → E)
    (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ k, ‖β k‖ = 1) (i : Fin n) (x : ℝ × ℝ) :
    let s := ((2 : ℝ) ^ j)⁻¹
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * s
    let M (b : Fin n → ℤˣ × (ℝ × ℝ)) : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun k l => ⟪α k, β l⟫_ℂ * absorbedPlanarShellEntry P c j z (u k) (b l)
    ‖(M (Function.update v i ((v i).1, x))).det - (M v).det‖ ≤
      (2 * (c * s) * ‖x - (v i).2‖) * Γ ^ n := by
  intro s Γ M
  have hlim (b : Fin n → ℤˣ × (ℝ × ℝ)) :
      Tendsto (fun L => (finiteResidualMatrix P c L j z u b α β).det) atTop (𝓝 (M b).det) := by
    have hdet : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => X.det) := continuous_id.matrix_det
    apply (hdet.tendsto (M b)).comp
    refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => ?_
    by_cases h : (u k).1 = (b l).1
    · simpa only [finiteResidualMatrix, M, Matrix.of_apply, absorbedPlanarShellEntry, ite_eq_left h] using
        (tendsto_positionPropagator_absorbedPlanarShell P hc (by linarith) j (u k).1
          ((u k).2 - (b l).2)).const_mul ⟪α k, β l⟫_ℂ
    · simp only [finiteResidualMatrix, M, Matrix.of_apply, absorbedPlanarShellEntry, ite_eq_right h, mul_zero]
      exact tendsto_const_nhds
  apply le_of_tendsto ((hlim (Function.update v i ((v i).1, x))).sub (hlim v)).norm
  exact (eventually_gt_atTop (0 : ℝ)).mono fun L hL =>
    norm_det_positionPropagator_displaceCol_le P hc hz j hL u v α β hα hβ i x

end TiltedIsing.Impl.Reference.Packet7R1

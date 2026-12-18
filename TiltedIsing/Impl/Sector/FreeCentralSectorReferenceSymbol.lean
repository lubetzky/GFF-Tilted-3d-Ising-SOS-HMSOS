-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Fixed one-node symbols for comparing the free determinant -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix
open scoped Topology

noncomputable section

/-- A torus symbol with a prescribed quadratic node at the identity.
The fourth-order summands exclude all other zeros of the sine
coordinates on the unit torus. -/
def freeSectorReferenceSymbol (H : Matrix (Fin 2) (Fin 2) ℝ) (p : ℂ × ℂ) : ℝ :=
  let v : Fin 2 → ℝ := ![p.1.im, p.2.im]
  v ⬝ᵥ (H *ᵥ v) + (1 - p.1.re) ^ 2 + (1 - p.2.re) ^ 2

/-- Positive definite quadratic data give a nonnegative reference symbol. -/
theorem freeSectorReferenceSymbol_nonneg {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosDef) (p : ℂ × ℂ) :
    0 ≤ freeSectorReferenceSymbol H p := by
  have hp := hH.posSemidef.dotProduct_mulVec_nonneg ![p.1.im, p.2.im]
  exact add_nonneg (add_nonneg hp (sq_nonneg _)) (sq_nonneg _)

/-- The reference symbol has exactly one torus zero, at the identity. -/
theorem freeSectorReferenceSymbol_eq_zero_iff {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosDef)
    (p : ℂ × ℂ) (h₁ : ‖p.1‖ = 1) (h₂ : ‖p.2‖ = 1) :
    freeSectorReferenceSymbol H p = 0 ↔ p = (1, 1) := by
  constructor
  · intro h
    have hn : 0 ≤ ![p.1.im, p.2.im] ⬝ᵥ (H *ᵥ ![p.1.im, p.2.im]) :=
      hH.posSemidef.dotProduct_mulVec_nonneg _
    unfold freeSectorReferenceSymbol at h
    dsimp only at h
    have hs₁ : (1 - p.1.re) ^ 2 = 0 :=
      le_antisymm (by linarith only [h, hn, sq_nonneg (1 - p.2.re)]) (sq_nonneg _)
    have hs₂ : (1 - p.2.re) ^ 2 = 0 :=
      le_antisymm (by linarith only [h, hn, sq_nonneg (1 - p.1.re)]) (sq_nonneg _)
    have hr₁ : p.1.re = 1 := by linarith only [eq_zero_of_pow_eq_zero hs₁]
    have hr₂ : p.2.re = 1 := by linarith only [eq_zero_of_pow_eq_zero hs₂]
    have hz (z : ℂ) (hzn : ‖z‖ = 1) (hzr : z.re = 1) : z = 1 := by
      have hzsq := Complex.sq_norm z
      rw [Complex.normSq_apply, hzn, hzr] at hzsq
      exact Complex.ext (hzr.trans Complex.one_re.symm) (by
        rw [Complex.one_im]
        have hs : z.im ^ 2 = 0 := by nlinarith only [hzsq]
        exact eq_zero_of_pow_eq_zero hs)
    exact Prod.ext (hz p.1 h₁ hr₁) (hz p.2 h₂ hr₂)
  · rintro rfl
    simp [freeSectorReferenceSymbol, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- The usual angular chart of the reference symbol. -/
def freeSectorReferenceAngular (H : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  freeSectorReferenceSymbol H (Complex.exp ((x 0 : ℂ) * Complex.I),
    Complex.exp ((x 1 : ℂ) * Complex.I))

private theorem referenceAngular_eq (H : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    freeSectorReferenceAngular H x =
      (∑ i, ∑ j, H i j * (Real.sin (x i) * Real.sin (x j))) +
        (1 - Real.cos (x 0)) ^ 2 + (1 - Real.cos (x 1)) ^ 2 := by
  simp only [freeSectorReferenceAngular, freeSectorReferenceSymbol, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The fixed torus function is real analytic in the angular chart. -/
theorem freeSectorReferenceAngular_analytic (H : Matrix (Fin 2) (Fin 2) ℝ) :
    AnalyticOnNhd ℝ (freeSectorReferenceAngular H) Set.univ := by
  intro x _
  rw [show freeSectorReferenceAngular H = (fun y =>
    (∑ i, ∑ j, H i j * (Real.sin (y i) * Real.sin (y j))) +
      (1 - Real.cos (y 0)) ^ 2 + (1 - Real.cos (y 1)) ^ 2) from funext (referenceAngular_eq H)]
  simp only [Fin.sum_univ_two]
  have h0 : AnalyticAt ℝ (fun x : Fin 2 → ℝ => x 0) x := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt x
  have h1 : AnalyticAt ℝ (fun x : Fin 2 → ℝ => x 1) x := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt x
  have hs₀ : AnalyticAt ℝ (fun x : Fin 2 → ℝ => Real.sin (x 0)) x :=
    Real.analyticAt_sin.comp h0
  have hs₁ : AnalyticAt ℝ (fun x : Fin 2 → ℝ => Real.sin (x 1)) x :=
    Real.analyticAt_sin.comp h1
  have hc₀ : AnalyticAt ℝ (fun x : Fin 2 → ℝ => Real.cos (x 0)) x :=
    Real.analyticAt_cos.comp h0
  have hc₁ : AnalyticAt ℝ (fun x : Fin 2 → ℝ => Real.cos (x 1)) x :=
    Real.analyticAt_cos.comp h1
  exact (((((analyticAt_const.mul (hs₀.mul hs₀)).add (analyticAt_const.mul (hs₀.mul hs₁))).add
    ((analyticAt_const.mul (hs₁.mul hs₀)).add (analyticAt_const.mul (hs₁.mul hs₁)))).add
    ((analyticAt_const.sub hc₀).pow 2)).add ((analyticAt_const.sub hc₁).pow 2))

/-- Statement — comparison symbol of the nodal quadrature in the proof of Lemma 5.41 [`lem:free-central-sector`]. The node has quadratic matrix H. The local Taylor
error is bounded with one constant for every matrix whose entries
share the bound D, as needed when choosing a finite set of references. -/
theorem freeSectorReferenceAngular_error (H : Matrix (Fin 2) (Fin 2) ℝ) {D : ℝ}
    (hD : ∀ i j, |H i j| ≤ D) (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) :
    |freeSectorReferenceAngular H x - x ⬝ᵥ (H *ᵥ x)| ≤ (8 * D + 2) * ‖x‖ ^ 3 := by
  let r := ‖x‖
  have hxi (i : Fin 2) : |x i| ≤ r := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hs (i : Fin 2) : |Real.sin (x i)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hd (i : Fin 2) : |Real.sin (x i) - x i| ≤ r ^ 3 := by
    rw [abs_sub_comm]
    exact (Real.abs_sub_sin_le (x i)).trans ((div_le_self (by positivity) (by norm_num)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (hxi i) _))
  have hmul (i j : Fin 2) :
      |Real.sin (x i) * Real.sin (x j) - x i * x j| ≤ 2 * r ^ 3 := by
    calc
      _ = |(Real.sin (x i) - x i) * Real.sin (x j) + x i * (Real.sin (x j) - x j)| := by
        congr 1
        ring
      _ ≤ |(Real.sin (x i) - x i) * Real.sin (x j)| + |x i * (Real.sin (x j) - x j)| :=
        abs_add_le _ _
      _ ≤ r ^ 3 * 1 + 1 * r ^ 3 := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hd i) (hs j) (abs_nonneg _) (by positivity))
          (mul_le_mul ((hxi i).trans hx) (hd j) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hc (i : Fin 2) : (1 - Real.cos (x i)) ^ 2 ≤ r ^ 3 := by
    have hn : 0 ≤ 1 - Real.cos (x i) := sub_nonneg.mpr (Real.cos_le_one _)
    have hu : 1 - Real.cos (x i) ≤ r ^ 2 := by
      have he := pow_le_pow_left₀ (abs_nonneg _) (hxi i) 2
      rw [sq_abs] at he
      linarith only [he, Real.one_sub_sq_div_two_le_cos (x := x i), sq_nonneg (x i)]
    calc
      _ ≤ (r ^ 2) ^ 2 := pow_le_pow_left₀ hn hu 2
      _ = r ^ 3 * r := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hx
  let e (i j : Fin 2) := H i j * (Real.sin (x i) * Real.sin (x j) - x i * x j)
  have heq : freeSectorReferenceAngular H x - x ⬝ᵥ (H *ᵥ x) =
      ((∑ i, ∑ j, e i j) + (1 - Real.cos (x 0)) ^ 2) + (1 - Real.cos (x 1)) ^ 2 := by
    rw [referenceAngular_eq]
    simp only [e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hsum : |∑ i, ∑ j, e i j| ≤ 8 * D * r ^ 3 := by
    calc
      _ ≤ ∑ i, ∑ j, |e i j| := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, D * (2 * r ^ 3) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        dsimp only [e]
        rw [abs_mul]
        exact mul_le_mul (hD i j) (hmul i j) (abs_nonneg _) ((abs_nonneg _).trans (hD i j))
      _ = _ := by simp; ring
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_of_nonneg (sq_nonneg (1 - Real.cos (x 0))),
    abs_of_nonneg (sq_nonneg (1 - Real.cos (x 1)))]
  linarith only [hsum, hc 0, hc 1]

/-- The reference symbol has the positive-node expansion in KSW (7)
when the angular chart is written using pi times the coordinate. -/
theorem freeSectorReferenceAngular_isBigO (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (fun x : Fin 2 → ℝ =>
      freeSectorReferenceAngular H (Real.pi • x) - Real.pi ^ 2 * (x ⬝ᵥ (H *ᵥ x)))
      =O[𝓝 0] (fun x => ‖x‖ ^ (3 : ℕ)) := by
  let D := ∑ i, ∑ j, |H i j|
  have hD (i j : Fin 2) : |H i j| ≤ D := by
    apply (Finset.single_le_sum (f := fun k => |H i k|) (fun k _ => abs_nonneg (H i k))
      (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg (H k l))
      (Finset.mem_univ i)
  refine Asymptotics.IsBigO.of_bound ((8 * D + 2) * Real.pi ^ 3) ?_
  have he : ∀ᶠ x : Fin 2 → ℝ in 𝓝 0, ‖Real.pi • x‖ ≤ 1 := by
    have h : ContinuousAt (fun x : Fin 2 → ℝ => Real.pi • x) 0 := by fun_prop
    exact h.norm (Iic_mem_nhds (by simp : ‖Real.pi • (0 : Fin 2 → ℝ)‖ < (1 : ℝ)))
  filter_upwards [he] with x hx
  have h := freeSectorReferenceAngular_error H hD (Real.pi • x) hx
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow] at h
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (3 : ℕ))]
  have hq : Real.pi * (Real.pi * (x ⬝ᵥ (H *ᵥ x))) = Real.pi ^ 2 * (x ⬝ᵥ (H *ᵥ x)) := by ring
  rw [hq] at h
  exact h.trans_eq (by ring)

end

end TiltedIsing.Impl.RG

end

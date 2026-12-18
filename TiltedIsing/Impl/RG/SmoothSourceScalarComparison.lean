-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SmoothSourceCumulants
public import TiltedIsing.Impl.RG.SmoothSourceScalarExtraction
import Mathlib.Tactic

/-! # Observation-scale comparison on the extracted source derivatives -/

public section

open Metric
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- Test a marked scalar derivative by one summable source and
bounded remaining sources. The finite anchor norm uses all labeled
occurrences, including repeated or coinciding edges. This is the
scalar estimate used below the observation scale (§5.7.3 [`sec:height-gaussianity`]). -/
theorem smoothSourceScalarReadout_norm_le_of_anchoredMarkBound
    {F : Finset CoefficientRgEdge} {m : ℕ}
    (D : (CoefficientRgFiniteSource F) [×(m+1)]→L[ℂ] ℂ)
    (A : Fin (m+1) → CoefficientRgFiniteSource F)
    {M B : ℝ} (hM : 0 ≤ M)
    (hA : ∀ (i : Fin m) x, ‖A i.succ x‖ ≤ M)
    (hB : ∀ x, (∑ y : Fin m → {e // e ∈ F},
      ‖D (fun i => Pi.single (Fin.cons x y i) (1 : ℂ))‖) ≤ B) :
    ‖D A‖ ≤ (∑ x : {e // e ∈ F}, ‖A 0 x‖) * B * M ^ m := by
  classical
  let E := {e : CoefficientRgEdge // e ∈ F}
  let K (x : E) (y : Fin m → E) :=
    D (fun i => Pi.single (Fin.cons (α := fun _ => E) x y i) (1 : ℂ))
  have hAexp : A = fun i => ∑ x : E, A i x • Pi.single x (1 : ℂ) := by
    funext i x
    simp only [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  have hSum : D A = ∑ x : E, ∑ y : Fin m → E,
      (A 0 x * ∏ i, A i.succ (y i)) * K x y := by
    conv_lhs => rw [hAexp]
    change D.toMultilinearMap _ = _
    rw [D.toMultilinearMap.map_sum]
    simp_rw [D.toMultilinearMap.map_smul_univ, smul_eq_mul]
    let T : E × (Fin m → E) → ℂ := fun xy =>
      (A 0 xy.1 * ∏ i, A i.succ (xy.2 i)) * K xy.1 xy.2
    rw [← Fintype.sum_prod_type T]
    symm
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => E))
    rintro ⟨x, y⟩
    change (A 0 x * ∏ i, A i.succ (y i)) * K x y =
      (∏ i, A i (Fin.cons (α := fun _ => E) x y i)) * K x y
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hProd (y : Fin m → E) : ‖∏ i, A i.succ (y i)‖ ≤ M ^ m := by
    rw [norm_prod]
    calc
      _ ≤ ∏ i : Fin m, M :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA i (y i))
      _ = _ := by simp
  rw [hSum]
  calc
    _ ≤ ∑ x : E, ∑ y : Fin m → E, ‖(A 0 x * ∏ i, A i.succ (y i)) * K x y‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ x : E, (‖A 0 x‖ * M ^ m) * ∑ y : Fin m → E, ‖K x y‖ := by
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hProd y) (norm_nonneg _))
        (norm_nonneg _)
    _ ≤ ∑ x : E, (‖A 0 x‖ * M ^ m) * B := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hB x) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- The reserved integrated-block decay absorbs the number of marks
in the derivatives of the extracted scalar shells. Each direction
is tested separately and coincident marks remain in the derivative. -/
theorem smoothSourceDerivative_integratedShell_of_markedBound
    {q r : ℝ} (hq : 0 ≤ q) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {F G : Finset CoefficientRgEdge}
      (S : CoefficientRgFiniteSourceFunctional F) (R : CoefficientRgFiniteSourceFunctional G)
      {m : ℕ} (v : Fin m → CoefficientRgFiniteSource F) (w : Fin m → CoefficientRgFiniteSource G)
      (J : ℕ) (A : ℝ), 0 ≤ A →
      let Δ ℓ := iteratedFDeriv ℂ m (S.scaleTerm (J+ℓ)) 0 v -
        iteratedFDeriv ℂ m (R.scaleTerm (J+ℓ)) 0 w
      (∀ ℓ, ‖Δ ℓ‖ ≤ A * q ^ ℓ * ((1 + (ℓ : ℝ)) ^ 2 * r ^ ℓ)) →
      ∀ ℓ, ‖Δ ℓ‖ ≤ C * A * q ^ ℓ := by
  obtain ⟨C, hC, h⟩ := smoothSourceIntegratedShell_of_markedBound hq hr₀ hr₁
  refine ⟨C, hC, ?_⟩
  intro F G S R m v w J A hA
  exact h A hA (fun ℓ => iteratedFDeriv ℂ m (S.scaleTerm (J+ℓ)) 0 v -
    iteratedFDeriv ℂ m (R.scaleTerm (J+ℓ)) 0 w)

/-- The before-observation scalar bound and the integrated-block bound
test the actual derivatives of the scale terms in each source
functional. The derivative difference follows by telescoping those
scale terms. -/
theorem smoothSourceDerivative_comparison_of_scalarShellBounds
    {F G : Finset CoefficientRgEdge}
    (S : CoefficientRgFiniteSourceFunctional F) (R : CoefficientRgFiniteSourceFunctional G)
    (hS : ∀ J, AnalyticOnNhd ℂ
      (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) (ball 0 S.smallerRadius))
    (hR : ∀ J, AnalyticOnNhd ℂ
      (coefficientRgSourceTruncation G R.ultraviolet R.scaleTerm J) (ball 0 R.smallerRadius))
    {m : ℕ} (v : Fin m → CoefficientRgFiniteSource F) (w : Fin m → CoefficientRgFiniteSource G)
    (J : ℕ) {k d b Auv Alo Ahi q : ℝ} (hk : 1 ≤ k)
    (hJ₁ : k ≤ (2 : ℝ) ^ J) (hJ₂ : ((2 : ℝ) ^ J) ≤ 2 * k)
    (hb : 0 ≤ b) (hd : b < d) (hlo : 0 ≤ Alo) (hhi : 0 ≤ Ahi) (huv : 0 ≤ Auv)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    let UV := iteratedFDeriv ℂ m S.ultraviolet 0 v - iteratedFDeriv ℂ m R.ultraviolet 0 w
    let Δ j := iteratedFDeriv ℂ m (S.scaleTerm j) 0 v -
      iteratedFDeriv ℂ m (R.scaleTerm j) 0 w
    ‖UV‖ ≤ Auv * k ^ (-d) →
    (∀ j < J, ‖Δ j‖ ≤ Alo * k ^ (-d) * ((2 : ℝ) ^ (d - b)) ^ j) →
    (∀ ℓ, ‖Δ (J + ℓ)‖ ≤ Ahi * (((2 : ℝ) ^ J) ^ (-b)) * q ^ ℓ) →
    ‖iteratedFDeriv ℂ m S.limit 0 v - iteratedFDeriv ℂ m R.limit 0 w‖ ≤
      (Auv + Alo * (2 : ℝ) ^ (d - b) / ((2 : ℝ) ^ (d - b) - 1) +
        Ahi * (1 - q)⁻¹) * k ^ (-b) := by
  intro UV Δ hUV hLow hHigh
  have hTail := (smoothSourceIntegratedTail_of_shellBound (fun ℓ => Δ (J+ℓ)) _ hq₀ hq₁ hHigh).1
  have hSum : Summable Δ := (summable_nat_add_iff J).mp (by simpa only [Nat.add_comm] using hTail.of_norm)
  rw [coefficientRgSourceDerivative_sub_eq_of_summable_shells S R hS hR m v w hSum]
  change ‖UV + ∑' j, Δ j‖ ≤ _
  rw [← hSum.sum_add_tsum_nat_add J, ← add_assoc]
  exact smoothSourceComparison_of_observationBounds J hk hJ₁ hJ₂ hb hd hlo hhi huv hq₀ hq₁
    UV Δ (fun ℓ => Δ (ℓ+J)) hUV hLow (by simpa only [Nat.add_comm] using hHigh)

end TiltedIsing.Impl.RG

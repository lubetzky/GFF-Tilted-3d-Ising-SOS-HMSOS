-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootHaar
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistoryMass
import TiltedIsing.Impl.Reference.LabelledHistoryMass
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters

private theorem wardTwoRoot_integral_le
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant]
    (x y : G) {n : ℕ} (parent : (i : Fin n) → Fin (i.val+2)) (off : Fin n → G)
    (F : Fin n → G → ℝ≥0∞) (hF : ∀ i, Measurable (F i))
    (price cap : ℝ≥0∞) (f cut : (Fin n → G) → ℝ≥0∞)
    (hCut : ∀ z, cut z ≤ cap)
    (h : ∀ z, f z ≤ (cut z * ∏ i : Fin n, F i (z i + (off i -
      Fin.cons (α := fun _ => G) x (Fin.cons (α := fun _ => G) y z)
        ((parent i).castLE (by omega))))) * price) :
    (∫⁻ z, f z ∂Measure.pi (fun _ : Fin n => μ)) ≤
      (cap * ∏ i, ∫⁻ z, F i z ∂μ) * price := by
  calc
    _ ≤ ∫⁻ z, (cut z * price) * ∏ i : Fin n, F i (z i + (off i -
        Fin.cons (α := fun _ => G) x (Fin.cons (α := fun _ => G) y z)
          ((parent i).castLE (by omega)))) ∂Measure.pi (fun _ : Fin n => μ) :=
      lintegral_mono fun z => (h z).trans_eq (mul_right_comm _ _ _)
    _ ≤ (cap * price) * ∏ i, ∫⁻ z, F i z ∂μ :=
      twoRootTree_haarMass_le μ x y n parent off F hF (fun z => cut z * price)
        (cap * price) (fun z => mul_le_mul' (hCut z) le_rfl)
    _ = _ := mul_right_comm _ _ _

private theorem wardTwoRoot_linePrice_le {n : ℕ} (R B J : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (k : Fin (n+1) → ℕ) (kr : ℕ) (M Z : ℝ≥0∞) :
    (ENNReal.ofReal (B * R^(1+k 0)) *
      ∏ i : Fin n, ENNReal.ofReal (B * R^(k i.succ) / R)) *
        (M*Z*ENNReal.ofReal (J*(2*R)^kr)) ≤
      (M*Z) * (ENNReal.ofReal (R^2) * ENNReal.ofReal (B/R)^(n+1) *
        ENNReal.ofReal J * ENNReal.ofReal ((2*R)^((∑ i, k i)+kr))) := by
  have hFactor (i : Fin n) : ENNReal.ofReal (B * R^(k i.succ) / R) =
      ENNReal.ofReal (B/R) * ENNReal.ofReal (R^(k i.succ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hCap : ENNReal.ofReal (B * R^(1+k 0)) =
      ENNReal.ofReal (R^2) * ENNReal.ofReal (B/R) * ENNReal.ofReal (R^(k 0)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_add, pow_one]
    field_simp
  calc
    _ = (M*Z) * (ENNReal.ofReal (R^2) * ENNReal.ofReal (B/R)^(n+1) *
        ENNReal.ofReal J * (ENNReal.ofReal (R^(∑ i, k i)) * ENNReal.ofReal ((2*R)^kr))) := by
      simp_rw [hFactor]
      rw [hCap, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
        Finset.prod_pow_eq_pow_sum, Fin.sum_univ_succ, pow_succ (ENNReal.ofReal (B/R)),
        pow_add R (k 0) (∑ i : Fin n, k i.succ), ENNReal.ofReal_mul hJ,
        ENNReal.ofReal_mul (by positivity : 0 ≤ R^(k 0))]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ ≤ _ := by
      rw [pow_add (2*R) (∑ i, k i) kr,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2*R)^(∑ i, k i))]

      simp only [mul_assoc]
      gcongr
      linarith

/-- A signed history with two fixed translations pays the pointwise
price on the cut edge and the Haar prices on the remaining edges.
The residual determinant keeps all differentiated slots of the minor. -/
theorem wardTwoRootHistory_section_le_of_weightedLines
    {G V : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    [Fintype V] [LinearOrder V]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q t m n : ℕ} (A : GaussianOccurrenceFamily V (q+q+t)) (E : Fin t → GeneratorSpace m)
    (a : Finset (Fin (2*m))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length) (order : Fin (n+1) ≃ Fin S.toList.length)
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (u v : (Fin n → G) → Fin q → ℝ × ℝ)
    (x y : G) (parent : (i : Fin n) → Fin (i.val+2)) (off : Fin n → G)
    (test : (Fin n → G) → ℂ) (M : ℝ≥0∞)
    (W : Fin (n+1) → (Fin n → G) → ℝ≥0∞)
    (F : Fin n → G → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) (B : ℝ) (hB : 0 ≤ B) :
    let C (z : Fin n → G) := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u z) (v z) d e
    let R := ((2 : ℝ)^j)⁻¹
    let bk := jetKernelOneStepHistoryBlackEmbedding H
    let wk := jetKernelOneStepHistoryWhiteEmbedding H
    let k (i : Fin (n+1)) := (d (bk (order i))).length + (e (wk (order i))).length
    let line (i : Fin (n+1)) (z : Fin n → G) := W i z * ‖C z (bk (order i)) (wk (order i))‖ₑ
    (∀ z, ‖test z‖ₑ ≤ M * ∏ i, W i z) →
    (∀ z, line 0 z ≤ ENNReal.ofReal (B * R^(1+k 0))) →
    (∀ z (i : Fin n), line i.succ z ≤ F i (z i + (off i -
      Fin.cons (α := fun _ => G) x (Fin.cons (α := fun _ => G) y z)
        ((parent i).castLE (by omega))))) →
    (∀ i, (∫⁻ z, F i z ∂μ) ≤ ENNReal.ofReal (B * R^(k i.succ) / R)) →
    (∫⁻ z, ‖test z * referenceUV_markedDensity A id id E (C z) a S H‖ₑ
      ∂Measure.pi (fun _ : Fin n => μ)) ≤
      (M * ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ t E)‖ₑ) *
        (ENNReal.ofReal (R^2) * ENNReal.ofReal (B/R)^(n+1) *
          ENNReal.ofReal (((384/Real.pi^2)*R)^(q-S.toList.length)) *
          ENNReal.ofReal ((2*R)^((∑ l, (d l).length) + ∑ l, (e l).length))) := by
  classical
  intro C R bk wk k line hTest hCut hLine hMass
  let Z := ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ t E)‖ₑ
  let kr := (∑ l, (d (contractionResidualBlack H l)).length) +
    ∑ l, (e (contractionResidualWhite H l)).length
  let J := ((384/Real.pi^2)*R)^(q-S.toList.length)
  let price := M * Z * ENNReal.ofReal (J*(2*R)^kr)
  let mid (z : Fin n → G) := line 0 z * ∏ i : Fin n, F i (z i + (off i -
    Fin.cons (α := fun _ => G) x (Fin.cons (α := fun _ => G) y z)
      ((parent i).castLE (by omega))))
  let cap := ENNReal.ofReal (B * R^(1+k 0))
  have hR : 0 < R := by dsimp only [R]; positivity
  have hmid (z : Fin n → G) :
      ‖test z * referenceUV_markedDensity A id id E (C z) a S H‖ₑ ≤ mid z * price := by
    as_aux_lemma =>
      have hD := enorm_nativeOrdinaryLabelled_markedDensity_le D g j hL hz A E a S H χ ψ (u z) (v z) d e
      change _ ≤ ‖contractionCovarianceProduct (C z) H‖ₑ * ENNReal.ofReal (J*(2*R)^kr) * Z at hD
      have hCov : ‖contractionCovarianceProduct (C z) H‖ₑ =
          ∏ i : Fin (n+1), ‖C z (bk (order i)) (wk (order i))‖ₑ := by
        rw [← ofReal_norm, jetKernelOneStep_history_covariance_prod, norm_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
        simp only [ofReal_norm]
        exact (order.prod_comp (fun i => ‖C z (bk i) (wk i)‖ₑ)).symm
      rw [enorm_mul]
      refine (mul_le_mul' (hTest z) (hD.trans_eq (by rw [hCov]))).trans ?_
      calc
        _ = (∏ i, line i z) * price := by
          simp only [line, Finset.prod_mul_distrib, price]
          ac_rfl
        _ ≤ mid z * price := by
          rw [Fin.prod_univ_succ]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (Finset.prod_le_prod fun i _ => hLine z i)) le_rfl
  have hk : (∑ l, (d l).length) + (∑ l, (e l).length) = (∑ i, k i) + kr := by
    rw [labelledHistory_contracted_order H d e]
    congr 1
    exact (order.sum_comp (fun i => (d (bk i)).length + (e (wk i)).length)).symm
  have hIntegral := wardTwoRoot_integral_le μ x y parent off F hF price cap
    (fun z => ‖test z * referenceUV_markedDensity A id id E (C z) a S H‖ₑ) (line 0) hCut hmid
  rw [hk]
  exact (hIntegral.trans (mul_le_mul' (mul_le_mul' le_rfl
    (Finset.prod_le_prod fun i _ => hMass i)) le_rfl)).trans
    (wardTwoRoot_linePrice_le R B J hR hB (by dsimp only [J]; positivity) k kr M Z)

end TiltedIsing.Impl.RG.Weak51.WardMerger

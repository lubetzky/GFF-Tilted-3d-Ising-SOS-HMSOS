-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardNormalization
import Mathlib.Tactic

/-! # From the Ward Taylor coefficients to the Ward values

GMT20 (4.9) at finite `L, N`. The finite Grassmann exponential is a polynomial in
the bare coupling `g`, so every unnormalized Ward insertion `W_Y(g)` is the finite
sum of its Taylor coefficients (`gmt20WardTwoSourceSeries_hasSum`). The connected
two-density value `W_{AB}/W_1 − W_A W_B/W_1²` is a rational function of `g`; it is
the sum of its Taylor series as soon as the Taylor series of `1/W_1` converges
absolutely at `g` (`gmt20WardConnected_hasSum`). Absolute convergence of products
is the Cauchy product (Mertens); no analyticity of the Ward model is used.
-/

@[expose] public section

open Classical PowerSeries
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

namespace PowerSeriesEval

/-- Absolute convergence of the Taylor series of `f` at `z`. -/
def AbsConv (f : PowerSeries ℂ) (z : ℂ) : Prop :=
  Summable fun n => ‖coeff n f * z ^ n‖

theorem absConv_of_coeff_eq_zero {f : PowerSeries ℂ} (z : ℂ) (M : ℕ)
    (hf : ∀ n, M ≤ n → coeff n f = 0) : AbsConv f z := by
  apply summable_of_ne_finset_zero (s := Finset.range M)
  intro n hn
  rw [hf n (by simpa using hn), zero_mul, norm_zero]

theorem absConv_one (z : ℂ) : AbsConv 1 z :=
  absConv_of_coeff_eq_zero z 1 fun n hn => by
    rw [coeff_one, if_neg (by omega)]

theorem hasSum_one (z : ℂ) : HasSum (fun n => coeff n (1 : PowerSeries ℂ) * z ^ n) 1 := by
  have h : (fun n => coeff n (1 : PowerSeries ℂ) * z ^ n) = fun n => if n = 0 then 1 else 0 := by
    funext n
    rw [coeff_one]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 0 1

/-- The Cauchy product of two absolutely convergent Taylor series. -/
theorem hasSum_mul {f h : PowerSeries ℂ} {z a b : ℂ} (hf : AbsConv f z) (hh : AbsConv h z)
    (ha : HasSum (fun n => coeff n f * z ^ n) a) (hb : HasSum (fun n => coeff n h * z ^ n) b) :
    AbsConv (f * h) z ∧ HasSum (fun n => coeff n (f * h) * z ^ n) (a * b) := by
  have hterm : (fun n => coeff n (f * h) * z ^ n) = fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (coeff kl.1 f * z ^ kl.1) * (coeff kl.2 h * z ^ kl.2) := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hh
  refine ⟨by simp only [AbsConv, fun n => congrFun hterm n]; exact hs, ?_⟩
  rw [hterm]
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hh
  rw [ha.tsum_eq, hb.tsum_eq] at h
  rw [h]
  exact hs.of_norm.hasSum

theorem hasSum_sub {f h : PowerSeries ℂ} {z a b : ℂ} (hf : AbsConv f z) (hh : AbsConv h z)
    (ha : HasSum (fun n => coeff n f * z ^ n) a) (hb : HasSum (fun n => coeff n h * z ^ n) b) :
    AbsConv (f - h) z ∧ HasSum (fun n => coeff n (f - h) * z ^ n) (a - b) := by
  have hterm : (fun n => coeff n (f - h) * z ^ n) =
      fun n => coeff n f * z ^ n - coeff n h * z ^ n := by
    funext n
    rw [map_sub, sub_mul]
  refine ⟨?_, by rw [hterm]; exact ha.sub hb⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hf.add hh)
  rw [map_sub, sub_mul]
  exact norm_sub_le _ _

/-- **Evaluation of the connected two-source series.** If the Taylor series of the
polynomials `w_A` converge absolutely to `W_A` and the reciprocal of `w_∅` has an
absolutely convergent Taylor series at `z`, then `W_∅ ≠ 0` and the connected series
`w_{ab} w_∅⁻¹ − w_a w_b w_∅⁻²` sums to `W_{ab}/W_∅ − W_a W_b/W_∅²`. -/
theorem connected_hasSum (wab wa wb w0 : PowerSeries ℂ) (z Wab Wa Wb W0 : ℂ)
    (hw0 : constantCoeff w0 ≠ 0)
    (cab : AbsConv wab z) (ca : AbsConv wa z) (cb : AbsConv wb z) (c0 : AbsConv w0 z)
    (Hab : HasSum (fun n => coeff n wab * z ^ n) Wab)
    (Ha : HasSum (fun n => coeff n wa * z ^ n) Wa)
    (Hb : HasSum (fun n => coeff n wb * z ^ n) Wb)
    (H0 : HasSum (fun n => coeff n w0 * z ^ n) W0)
    (cInv : AbsConv w0⁻¹ z) :
    W0 ≠ 0 ∧ HasSum (fun n => coeff n (wab * w0⁻¹ - wa * wb * (w0⁻¹) ^ 2) * z ^ n)
      (Wab / W0 - Wa * Wb / W0 ^ 2) := by
  have HInv : HasSum (fun n => coeff n w0⁻¹ * z ^ n) (∑' n, coeff n w0⁻¹ * z ^ n) :=
    cInv.of_norm.hasSum
  set I := ∑' n, coeff n w0⁻¹ * z ^ n
  have h1 := (hasSum_mul c0 cInv H0 HInv).2
  rw [PowerSeries.mul_inv_cancel _ hw0] at h1
  have hWI : W0 * I = 1 := h1.unique (hasSum_one z)
  have hW0 : W0 ≠ 0 := left_ne_zero_of_mul_eq_one hWI
  have hI : I = W0⁻¹ := eq_inv_of_mul_eq_one_right hWI
  refine ⟨hW0, ?_⟩
  obtain ⟨cP, HP⟩ := hasSum_mul cab cInv Hab HInv
  obtain ⟨cab', Hab'⟩ := hasSum_mul ca cb Ha Hb
  obtain ⟨cI2, HI2⟩ := hasSum_mul cInv cInv HInv HInv
  obtain ⟨cQ, HQ⟩ := hasSum_mul cab' cI2 Hab' HI2
  rw [← pow_two] at cI2 HI2
  have hQ' : HasSum (fun n => coeff n (wa * wb * (w0⁻¹) ^ 2) * z ^ n) (Wa * Wb * (I * I)) := by
    rw [pow_two]
    exact HQ
  have cQ' : AbsConv (wa * wb * (w0⁻¹) ^ 2) z := by
    rw [pow_two]
    exact cQ
  have h := (hasSum_sub cP cQ' HP hQ').2
  convert h using 1
  rw [hI]
  field_simp

end PowerSeriesEval

/-- The Ward interaction is `g Z²` times the unit-coupling interaction. -/
theorem gmt20WardInteraction_eq_smul (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) :
    gmt20WardInteraction P L hL N = ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) •
      referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L) := by
  simp only [gmt20WardInteraction, referenceDensityTorusInteraction, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [gmt20WardPotentialSample]
  ring

/-- The number of terms of the finite Grassmann exponential. -/
noncomputable def gmt20WardExpDegree (L : ℝ) (hL : 0 < L) (N : ℕ) : ℕ :=
  (Finset.univ : Finset (Finset (Fin (2 * Fintype.card (ReferenceDensityTorusFieldMode L hL N))))).card + 1

theorem referenceDensityTorusUnitInteraction_pow_eq_zero (L : ℝ) (hL : 0 < L) (N : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) (n : ℕ) (hn : gmt20WardExpDegree L hL N ≤ n) :
    referenceDensityTorusInteraction L hL N 1 vHat ^ n = 0 := by
  have h := referenceDensityTorusInteraction_even_zeroScalar L hL N 1 vHat
  apply pow_eq_zero_of_le _ (grassmannEven_zeroScalar_pow _ h.1 h.2)
  refine le_trans ?_ hn
  simp only [gmt20WardExpDegree, add_le_add_iff_right]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- **The Ward insertion is a polynomial in the bare coupling.** -/
theorem gmt20WardInsertion_eq_sum (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (Y : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    gmt20WardInsertion P L hL N Y = ∑ n ∈ Finset.range (gmt20WardExpDegree L hL N),
      (n.factorial : ℂ)⁻¹ * ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) ^ n *
        gaussianExpectation (gmt20WardGaussianKernel P L hL N)
          (gmt20WardGaussianKernel_det_ne_zero P L hL N)
          (referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L) ^ n * Y) := by
  have hexp : grassmannExp (gmt20WardInteraction P L hL N)
      (gmt20WardInteraction_even_zeroScalar P L hL N).1
      (gmt20WardInteraction_even_zeroScalar P L hL N).2 =
      finiteExp (gmt20WardExpDegree L hL N) (((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) •
        referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L)) := by
    rw [← gmt20WardInteraction_eq_smul]
    rfl
  unfold gmt20WardInsertion
  rw [hexp, finiteExp, ← gaussianExpectationLinearMap_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_mul_assoc, smul_pow, smul_mul_assoc, map_smul, map_smul,
    gaussianExpectationLinearMap_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The partition series `Σ (Z²)ⁿ E_ward(Vⁿ)/n!` of the Ward model. -/
noncomputable def gmt20WardPartitionSeries (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) : PowerSeries ℂ :=
  gmt20WardTwoSourceSeries P L hL N (fun _ => ∅) ∅

theorem gmt20WardTwoSourceSeries_empty (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (J : Fin 2 → ReferenceDensityTorusSource) :
    gmt20WardTwoSourceSeries P L hL N J ∅ = gmt20WardPartitionSeries P L hL N := by
  ext n
  simp [gmt20WardPartitionSeries, gmt20WardTwoSourceSeries, LinkedCluster.momentSeries,
    twoSourceEvenMoment]

/-- The coefficients of each moment series vanish beyond the exponential degree, and the
series sums to the Ward insertion of the corresponding source product. -/
theorem gmt20WardTwoSourceSeries_hasSum (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2)) :
    (∀ n, gmt20WardExpDegree L hL N ≤ n →
      coeff n (gmt20WardTwoSourceSeries P L hL N J A) = 0) ∧
    HasSum (fun n => coeff n (gmt20WardTwoSourceSeries P L hL N J A) * (P.bareQuartic : ℂ) ^ n)
      (gmt20WardInsertion P L hL N
        (((∏ i ∈ A, referenceTwoSourceEvenInsertions L hL N J i :
          Grassmann.Algebra.even _) :
            Grassmann.Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))))) := by
  set V := referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L)
  set Y : Grassmann.Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
    ((∏ i ∈ A, referenceTwoSourceEvenInsertions L hL N J i : Grassmann.Algebra.even _) :
      Grassmann.Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
  have hV := referenceDensityTorusInteraction_even_zeroScalar L hL N 1
    (gmt20WardPotentialSample P L)
  have hcoeff (n : ℕ) : coeff n (gmt20WardTwoSourceSeries P L hL N J A) =
      (n.factorial : ℂ)⁻¹ * (((P.wavefunction.val : ℂ)) ^ 2) ^ n *
        gaussianExpectation (gmt20WardGaussianKernel P L hL N)
          (gmt20WardGaussianKernel_det_ne_zero P L hL N) (V ^ n * Y) := by
    simp only [gmt20WardTwoSourceSeries, LinkedCluster.momentSeries, coeff_mk,
      twoSourceEvenMoment, gaussianExpectationLinearMap_apply]
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, ← mul_assoc,
      (Commute.pow_left (hV.1.commute Y) n).eq]
    rfl
  have hzero (n : ℕ) (hn : gmt20WardExpDegree L hL N ≤ n) :
      coeff n (gmt20WardTwoSourceSeries P L hL N J A) = 0 := by
    rw [hcoeff, referenceDensityTorusUnitInteraction_pow_eq_zero L hL N _ n hn, zero_mul,
      ← gaussianExpectationLinearMap_apply, map_zero, mul_zero]
  refine ⟨hzero, ?_⟩
  rw [gmt20WardInsertion_eq_sum]
  have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (f := fun n => coeff n (gmt20WardTwoSourceSeries P L hL N J A) * (P.bareQuartic : ℂ) ^ n)
    (s := Finset.range (gmt20WardExpDegree L hL N))
    (fun n hn => by rw [hzero n (by simpa using hn), zero_mul])
  convert hfin using 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hcoeff]
  push_cast
  ring

/-- **The connected Ward value is the sum of its Taylor series** at the actual coupling,
provided the reciprocal partition series converges absolutely there. The partition
value is then nonzero. -/
theorem gmt20WardConnected_hasSum (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (a b : Bool) (k₀ k₁ : ℤ × ℤ)
    (hInv : PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ (P.bareQuartic : ℂ)) :
    let J : Fin 2 → ReferenceDensityTorusSource :=
      fun i => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}
    let w := gmt20WardTwoSourceSeries P L hL N J
    let A := referenceDensityTorusDensityFourier L hL N a k₀
    let B := referenceDensityTorusDensityFourier L hL N b k₁
    let W := gmt20WardInsertion P L hL N
    W 1 ≠ 0 ∧
    HasSum (fun r => coeff r (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2) *
        (P.bareQuartic : ℂ) ^ r)
      (W (A * B) / W 1 - W A * W B / (W 1) ^ 2) := by
  intro J w A B W
  have hS (i : Fin 2) : ((referenceTwoSourceEvenInsertions L hL N J i :
      Grassmann.Algebra.even _) : Grassmann.Algebra (Fintype.card
        (ReferenceDensityTorusFieldMode L hL N))) = if i = 0 then A else B := by
    change referenceDensityTorusSourceInsertion L hL N (J i) = _
    fin_cases i <;> simp [J, A, B, referenceDensityTorusSourceInsertion]
  have h0 := gmt20WardTwoSourceSeries_hasSum P L hL N J ∅
  have ha := gmt20WardTwoSourceSeries_hasSum P L hL N J {0}
  have hb := gmt20WardTwoSourceSeries_hasSum P L hL N J {1}
  have hab := gmt20WardTwoSourceSeries_hasSum P L hL N J Finset.univ
  simp only [Finset.prod_empty, Finset.prod_singleton, Fin.prod_univ_two, Subalgebra.coe_one,
    Subalgebra.coe_mul, hS] at h0 ha hb hab
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at ha hb hab
  have hw0 : constantCoeff (w ∅) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [w, gmt20WardTwoSourceSeries, LinkedCluster.momentSeries, twoSourceEvenMoment,
      gaussianExpectationLinearMap_apply, Grassmann.gaussianExpectation_one]
  have hInv' : PowerSeriesEval.AbsConv (w ∅)⁻¹ (P.bareQuartic : ℂ) := by
    rw [show w ∅ = _ from gmt20WardTwoSourceSeries_empty P L hL N J]
    exact hInv
  exact PowerSeriesEval.connected_hasSum _ _ _ _ _ _ _ _ _ hw0
    (PowerSeriesEval.absConv_of_coeff_eq_zero _ _ hab.1)
    (PowerSeriesEval.absConv_of_coeff_eq_zero _ _ ha.1)
    (PowerSeriesEval.absConv_of_coeff_eq_zero _ _ hb.1)
    (PowerSeriesEval.absConv_of_coeff_eq_zero _ _ h0.1) hab.2 ha.2 hb.2 h0.2 hInv'

end TiltedIsing.Impl.RG

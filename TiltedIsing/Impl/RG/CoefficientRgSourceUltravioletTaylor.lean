-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMajorizedTaylor
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.Analytic.IteratedFDeriv
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import Mathlib.Tactic

/-! # The ultraviolet Taylor series on a finite source window -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ENNReal BigOperators

private noncomputable def sourceMonomialDegree (m : CoefficientRgFirstStepPlanarMultiIndex) : ℕ :=
  m.toMultiset.toList.length

private theorem sourceMonomial_multiset_prod (m : CoefficientRgFirstStepPlanarMultiIndex)
    (f : CoefficientRgEdge → ℂ) :
    (m.toMultiset.map f).prod = m.prod (fun e n => f e ^ n) := by
  refine m.induction ?_ ?_
  · simp
  · intro e n m _ _ ih
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul,
      Multiset.map_singleton, Multiset.prod_singleton, ih,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    have hs : (Finsupp.single e n).prod (fun x k => f x ^ k) = f e ^ n :=
      Finsupp.prod_single_index (pow_zero _)
    exact congrArg (fun v => v * m.prod (fun x k => f x ^ k)) hs.symm

private noncomputable def sourceMonomialMultilinear
    (F : Finset CoefficientRgEdge) (m : CoefficientRgFirstStepPlanarMultiIndex) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (sourceMonomialDegree m) =>
      CoefficientRgFiniteSource F) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin (sourceMonomialDegree m)) ℂ).compContinuousLinearMap
    (fun i => let e := m.toMultiset.toList.get i
      if h : e ∈ F then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : F => ℂ) ⟨e, h⟩ else 0)

private theorem sourceMonomialMultilinear_norm_le_one
    (F : Finset CoefficientRgEdge) (m : CoefficientRgFirstStepPlanarMultiIndex) :
    ‖sourceMonomialMultilinear F m‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro v
  simp only [sourceMonomialMultilinear, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, norm_prod, one_mul]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
  intro i _
  split_ifs with hi
  · exact norm_le_pi_norm (v i) _
  · simp

private theorem sourceMonomialMultilinear_diag
    (F : Finset CoefficientRgEdge) (m : CoefficientRgFirstStepPlanarMultiIndex)
    (A : CoefficientRgFiniteSource F) :
    sourceMonomialMultilinear F m (fun _ => A) = coefficientRgFirstStepSourceMonomial A m := by
  let f (e : CoefficientRgEdge) := if h : e ∈ F then A ⟨e, h⟩ else 0
  have h (i : Fin (sourceMonomialDegree m)) :
      (if h : m.toMultiset.toList.get i ∈ F then
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : F => ℂ) ⟨_, h⟩ else 0) A =
      f (m.toMultiset.toList.get i) := by
    by_cases he : m.toMultiset.toList.get i ∈ F <;> simp [f, he]
  simp only [sourceMonomialMultilinear, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, h]
  change (∏ i : Fin m.toMultiset.toList.length, f (m.toMultiset.toList.get i)) = _
  rw [← List.prod_ofFn]
  simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map, Multiset.prod_map_toList,
    sourceMonomial_multiset_prod]
  rfl

private noncomputable def sourceUltravioletMultilinear
    (F : Finset CoefficientRgEdge) (m : CoefficientRgFirstStepPlanarMultiIndex)
    (c : CoefficientRgFirstStepPlanarMultiIndex → ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (sourceMonomialDegree m) =>
      CoefficientRgFiniteSource F) ℂ :=
  if m.support ⊆ F then c m • sourceMonomialMultilinear F m else 0

private theorem sourceUltravioletMultilinear_diag
    (F : Finset CoefficientRgEdge) (m : CoefficientRgFirstStepPlanarMultiIndex)
    (c : CoefficientRgFirstStepPlanarMultiIndex → ℂ) (A : CoefficientRgFiniteSource F) :
    sourceUltravioletMultilinear F m c (fun _ => A) =
      c m * coefficientRgFirstStepSourceMonomial A m := by
  unfold sourceUltravioletMultilinear
  split_ifs with hm
  · rw [smul_apply, smul_eq_mul, sourceMonomialMultilinear_diag]
  · have he : ∃ e ∈ m.support, e ∉ F := by
      simpa only [Finset.subset_iff, not_forall, not_imp, exists_prop] using hm
    obtain ⟨e, hes, heF⟩ := he
    have hm0 : m e ≠ 0 := Finsupp.mem_support_iff.mp hes
    have ht : coefficientRgFirstStepSourceMonomial A m = 0 := by
      unfold coefficientRgFirstStepSourceMonomial
      exact Finset.prod_eq_zero hes (by simp [heF, hm0])
    simp [ht]

/-- The spatial multi-index of a labelled source tuple retains all repeated
edge occurrences (Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]). -/
@[expose] noncomputable def coefficientRgSourceTupleMultiIndex
    {F : Finset CoefficientRgEdge} {n : ℕ} (e : Fin n → F) :
    CoefficientRgFirstStepPlanarMultiIndex :=
  (↑(List.ofFn fun i => (e i).val) : Multiset CoefficientRgEdge).toFinsupp

private theorem coefficientRgSourceTupleMultiIndex_perm
    {F : Finset CoefficientRgEdge} {n : ℕ} (e : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    coefficientRgSourceTupleMultiIndex (e ∘ σ) = coefficientRgSourceTupleMultiIndex e := by
  unfold coefficientRgSourceTupleMultiIndex
  exact congrArg (fun l : Multiset CoefficientRgEdge => l.toFinsupp)
    (Quot.sound (σ.ofFn_comp_perm fun i => (e i).val))

private theorem sourceUltravioletMultilinear_basis_norm_le
    (F : Finset CoefficientRgEdge) (m : CoefficientRgFirstStepPlanarMultiIndex)
    (c : CoefficientRgFirstStepPlanarMultiIndex → ℂ) (e : Fin (sourceMonomialDegree m) → F) :
    ‖sourceUltravioletMultilinear F m c (fun i => Pi.single (e i) 1)‖ ≤
      if m = coefficientRgSourceTupleMultiIndex e then ‖c m‖ else 0 := by
  have hnorm (i : Fin (sourceMonomialDegree m)) :
      ‖(Pi.single (e i) 1 : CoefficientRgFiniteSource F)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    by_cases h : v = e i
    · subst v
      simp
    · simp [Pi.single_eq_of_ne h]
  by_cases hm : m = coefficientRgSourceTupleMultiIndex e
  · rw [ite_eq_left hm]
    unfold sourceUltravioletMultilinear
    split_ifs
    · rw [smul_apply, norm_smul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      refine ((sourceMonomialMultilinear F m).le_opNorm _).trans ?_
      have hp := Finset.prod_le_one₀
        (s := Finset.univ) (fun i _ => norm_nonneg (Pi.single (e i) 1 : CoefficientRgFiniteSource F))
        (fun i _ => hnorm i)
      exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans
        (sourceMonomialMultilinear_norm_le_one F m)
    · simp
  rw [ite_eq_right hm]
  unfold sourceUltravioletMultilinear
  split_ifs
  · rw [smul_apply]
    have hbad : ∃ i : Fin (sourceMonomialDegree m),
        m.toMultiset.toList.get i ≠ (e i).val := by
      by_contra! h
      apply hm
      have hlist : m.toMultiset.toList = List.ofFn (fun i => (e i).val) := by
        apply List.ext_getElem (by simp [sourceMonomialDegree])
        intro i hi hj
        simp only [List.getElem_ofFn]
        exact h ⟨i, hi⟩
      unfold coefficientRgSourceTupleMultiIndex
      rw [← hlist, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]
    obtain ⟨i, hi⟩ := hbad
    have hzero : sourceMonomialMultilinear F m (fun i => Pi.single (e i) 1) = 0 := by
      simp only [sourceMonomialMultilinear, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebra_apply]
      apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
      split_ifs with he
      · change (Pi.single (e i) 1 : CoefficientRgFiniteSource F) ⟨_, he⟩ = 0
        exact Pi.single_eq_of_ne (fun h => hi (congrArg Subtype.val h)) _
      · simp
    simp [hzero]
  · simp

private theorem sourceUltravioletMultilinear_transport_basis_norm_le
    (F : Finset CoefficientRgEdge) (m : CoefficientRgFirstStepPlanarMultiIndex)
    (c : CoefficientRgFirstStepPlanarMultiIndex → ℂ) {n : ℕ}
    (hn : sourceMonomialDegree m = n) (e : Fin n → F) :
    let L : ContinuousMultilinearMap ℂ (fun _ : Fin n => CoefficientRgFiniteSource F) ℂ :=
      hn ▸ sourceUltravioletMultilinear F m c
    ‖L (fun i => Pi.single (e i) 1)‖ ≤
      if m = coefficientRgSourceTupleMultiIndex e then ‖c m‖ else 0 := by
  subst n
  exact sourceUltravioletMultilinear_basis_norm_le F m c e

private theorem ultravioletPowerSeries_basisBound_of_weightedCoefficients
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) {R : ℝ} (hR : 0 < R)
    (hcoeff : Summable fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else
        ‖bulkKernel ∅ m‖ * R ^ m.toMultiset.toList.length) :
    ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (coefficientRgFirstStepUltravioletSource bulkKernel F) p 0 (ENNReal.ofReal R) ∧
      ∀ (n : ℕ) (e : Fin n → F), ‖p n (fun i => Pi.single (e i) 1)‖ ≤
        ‖bulkKernel ∅ (coefficientRgSourceTupleMultiIndex e)‖ := by
  let c (m : CoefficientRgFirstStepPlanarMultiIndex) := if m = 0 then 0 else bulkKernel ∅ m
  let τ (n : ℕ) := {m : CoefficientRgFirstStepPlanarMultiIndex // sourceMonomialDegree m = n}
  let L (n : ℕ) (a : τ n) : ContinuousMultilinearMap ℂ (fun _ : Fin n =>
      CoefficientRgFiniteSource F) ℂ := a.property ▸ sourceUltravioletMultilinear F a.val c
  let e := Equiv.sigmaFiberEquiv sourceMonomialDegree
  have hmajor (m : CoefficientRgFirstStepPlanarMultiIndex) :
      ‖sourceUltravioletMultilinear F m c‖ * R ^ sourceMonomialDegree m ≤
        if m = 0 ∨ ¬ m.support ⊆ F then 0 else
          ‖bulkKernel ∅ m‖ * R ^ m.toMultiset.toList.length := by
    unfold sourceUltravioletMultilinear
    by_cases hF : m.support ⊆ F <;> by_cases hm : m = 0
    · simp [hm, c]
    · simp only [hF, hm, c, ite_false, ite_true, not_true_eq_false, or_self, norm_smul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (sourceMonomialMultilinear_norm_le_one F m))
        (pow_nonneg hR.le _)
    · simp [hm, c]
    · simp [hF]
  have hs : Summable fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      ‖sourceUltravioletMultilinear F m c‖ * R ^ sourceMonomialDegree m :=
    hcoeff.of_nonneg_of_le (fun _ => by positivity) hmajor
  have he (a : Σ n, τ n) : ‖L a.1 a.2‖ * R ^ a.1 =
      ‖sourceUltravioletMultilinear F (e a) c‖ * R ^ sourceMonomialDegree (e a) := by
    rcases a with ⟨n, ⟨m, hm⟩⟩
    subst n
    rfl
  have hL := e.summable_iff.mpr hs
  simp only [Function.comp_def, ← he] at hL
  refine ⟨fun n => ∑' a : τ n, L n a, ?_, ?_⟩
  · have h := coefficientRgSource_hasFPowerSeriesOnBall_of_normMajorant L hR hL
    have hfun : (fun A : CoefficientRgFiniteSource F => ∑' a : (Σ n, τ n), L a.1 a.2 (fun _ => A)) =
        coefficientRgFirstStepUltravioletSource bulkKernel F := by
      funext A
      have hd (a : Σ n, τ n) :
          L a.1 a.2 (fun _ => A) = c (e a) * coefficientRgFirstStepSourceMonomial A (e a) := by
        rcases a with ⟨n, ⟨m, hm⟩⟩
        subst n
        exact sourceUltravioletMultilinear_diag F m c A
      simp only [hd]
      rw [e.tsum_eq (fun m => c m * coefficientRgFirstStepSourceMonomial A m)]
      unfold coefficientRgFirstStepUltravioletSource coefficientRgFirstStepSourcePart
      apply tsum_congr
      intro m
      by_cases hm : m = 0 <;> simp [c, hm]
    exact hfun ▸ h
  · intro n e'
    let m₀ := coefficientRgSourceTupleMultiIndex e'
    have hm₀ : sourceMonomialDegree m₀ = n := by
      simp [m₀, coefficientRgSourceTupleMultiIndex, sourceMonomialDegree,
        Multiset.toFinsupp_toMultiset]
    let a₀ : τ n := ⟨m₀, hm₀⟩
    let b (i : Fin n) : CoefficientRgFiniteSource F := Pi.single (e' i) 1
    have hparts := (summable_sigma_of_nonneg (fun (a : Σ n, τ n) =>
      mul_nonneg (norm_nonneg (L a.1 a.2)) (pow_nonneg hR.le a.1))).mp hL
    have hLn : Summable fun a : τ n => ‖L n a‖ := by
      have h := (hparts.1 n).mul_right (R ^ n)⁻¹
      simpa only [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), mul_one] using h
    rw [← (ContinuousMultilinearMap.hasSum_eval hLn.of_norm.hasSum b).tsum_eq]
    have hterm (a : τ n) : ‖L n a b‖ ≤ if a.val = m₀ then ‖c a.val‖ else 0 :=
      sourceUltravioletMultilinear_transport_basis_norm_le F a.val c a.property e'
    rw [tsum_eq_single a₀]
    · have hc : ‖c m₀‖ ≤ ‖bulkKernel ∅ m₀‖ := by
        by_cases hm : m₀ = 0 <;> simp [c, hm]
      exact (by simpa [a₀] using hterm a₀ : ‖L n a₀ b‖ ≤ ‖c m₀‖).trans hc
    · intro a ha
      have hne : a.val ≠ m₀ := fun hv => ha (Subtype.ext hv)
      exact norm_le_zero_iff.mp (by simpa [hne] using hterm a)

/-- The absolute first-integration coefficient sum at positive radius
supplies the Taylor ball of the actual ultraviolet source term. The
monomial degree counts repeated occurrences, and coefficients outside
the finite source support do not change the radius
(Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) {R : ℝ} (hR : 0 < R)
    (hcoeff : Summable fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else
        ‖bulkKernel ∅ m‖ * R ^ m.toMultiset.toList.length) :
    ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (coefficientRgFirstStepUltravioletSource bulkKernel F) p 0 (ENNReal.ofReal R) := by
  obtain ⟨p, hp, _⟩ := ultravioletPowerSeries_basisBound_of_weightedCoefficients bulkKernel F hR hcoeff
  exact ⟨p, hp⟩

/-- The intrinsic ordered-tuple Taylor kernel of the actual ultraviolet
term is bounded by the coefficient of its own edge multiplicities.
The factorial in the readout pays for the permutation sum, including
repeated edges (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem norm_coefficientRgUltravioletTaylorReadout_le_of_weightedCoefficients
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) {R : ℝ} (hR : 0 < R)
    (hcoeff : Summable fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else
        ‖bulkKernel ∅ m‖ * R ^ m.toMultiset.toList.length)
    {n : ℕ} (e : Fin n → F) :
    ‖coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource bulkKernel F) e‖ ≤
      ‖bulkKernel ∅ (coefficientRgSourceTupleMultiIndex e)‖ := by
  obtain ⟨p, hp, hpoint⟩ := ultravioletPowerSeries_basisBound_of_weightedCoefficients bulkKernel F hR hcoeff
  let B := ‖bulkKernel ∅ (coefficientRgSourceTupleMultiIndex e)‖
  unfold coefficientRgSourceTaylorReadout
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ ((Nat.factorial n : ℝ)⁻¹) * (∑ σ : Equiv.Perm (Fin n), B) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro σ _
      simpa only [B, Function.comp_apply, coefficientRgSourceTupleMultiIndex_perm] using hpoint n (e ∘ σ)
    _ = B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Absolute convergence at the constant positive source is enough to
produce the ultraviolet Taylor ball because every finite-source
monomial has its exact radial weight there. This is the format supplied
by the moving first-integration expansion. -/
theorem coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_constantSource
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) {R : ℝ} (hR : 0 < R)
    (hs : Summable fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      if m = 0 then 0 else bulkKernel ∅ m *
        coefficientRgFirstStepSourceMonomial (F := F) (fun _ => (R : ℂ)) m) :
    ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (coefficientRgFirstStepUltravioletSource bulkKernel F) p 0 (ENNReal.ofReal R) := by
  apply coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
    bulkKernel F hR
  refine hs.norm.congr fun m => ?_
  by_cases hm : m = 0
  · simp [hm]
  by_cases hF : m.support ⊆ F
  · have hconst : coefficientRgFirstStepSourceMonomial (F := F) (fun _ => (R : ℂ)) m =
        (R : ℂ) ^ m.toMultiset.toList.length := by
      unfold coefficientRgFirstStepSourceMonomial
      rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.sum,
        ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl (fun e he => by simp [hF he])
    simp only [hm, hF, not_true_eq_false, or_self, ite_false, hconst, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  · obtain ⟨e, he, heF⟩ : ∃ e ∈ m.support, e ∉ F := by
      simpa only [Finset.subset_iff, not_forall, not_imp, exists_prop] using hF
    have hn := Finsupp.mem_support_iff.mp he
    have hz : coefficientRgFirstStepSourceMonomial (F := F) (fun _ => (R : ℂ)) m = 0 := by
      unfold coefficientRgFirstStepSourceMonomial
      exact Finset.prod_eq_zero he (by simp [heF, hn])
    simp [hm, hF, hz]

end TiltedIsing.Impl.RG

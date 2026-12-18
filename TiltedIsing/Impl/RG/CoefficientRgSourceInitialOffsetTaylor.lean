-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import all TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTaylor
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportNorm
import Mathlib.Tactic

/-! # Summing ordered Taylor readouts at the physical source endpoint -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal NNReal BigOperators

private theorem ultravioletPowerSeries_with_orderedCoefficients
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) {R : ℝ} (hR : 0 < R)
    (hcoeff : Summable fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else
        ‖bulkKernel ∅ m‖ * R ^ m.toMultiset.toList.length) :
    let c (m : CoefficientRgFirstStepPlanarMultiIndex) := if m = 0 then 0 else bulkKernel ∅ m
    let τ (n : ℕ) := {m : CoefficientRgFirstStepPlanarMultiIndex // sourceMonomialDegree m = n}
    let L (n : ℕ) (a : τ n) : ContinuousMultilinearMap ℂ (fun _ : Fin n =>
      CoefficientRgFiniteSource F) ℂ := a.property ▸ sourceUltravioletMultilinear F a.val c
    HasFPowerSeriesOnBall (𝕜 := ℂ) (coefficientRgFirstStepUltravioletSource bulkKernel F)
      (fun n => ∑' a : τ n, L n a) 0 (ENNReal.ofReal R) ∧
    Summable (fun a : Σ n, τ n => ‖L a.1 a.2‖ * R ^ a.1) := by
  intro c τ L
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
  refine ⟨?_, hL⟩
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

private theorem sourceUltravioletMultilinear_sum_basis_norm_le
    (F : Finset CoefficientRgEdge) (m : CoefficientRgFirstStepPlanarMultiIndex)
    (c : CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (B : CoefficientRgFirstStepPlanarMultiIndex → ℝ≥0∞) {n : ℕ}
    (hn : sourceMonomialDegree m = n) :
    let L : ContinuousMultilinearMap ℂ (fun _ : Fin n => CoefficientRgFiniteSource F) ℂ :=
      hn ▸ sourceUltravioletMultilinear F m c
    (∑ e : Fin n → F, B (coefficientRgSourceTupleMultiIndex e) *
      ENNReal.ofReal ‖L (fun i => Pi.single (e i) 1)‖) ≤ B m * ENNReal.ofReal ‖c m‖ := by
  subst n
  intro L
  change (∑ e : Fin (sourceMonomialDegree m) → F, B (coefficientRgSourceTupleMultiIndex e) *
    ENNReal.ofReal ‖sourceUltravioletMultilinear F m c (fun i => Pi.single (e i) 1)‖) ≤ _
  by_cases hF : m.support ⊆ F
  · let v (i : Fin (sourceMonomialDegree m)) : F :=
      ⟨m.toMultiset.toList.get i, hF (by
        simpa only [Multiset.mem_toList, Finsupp.mem_toMultiset] using
          List.get_mem (l := m.toMultiset.toList) i)⟩
    rw [Finset.sum_eq_single v]
    · have hcoeff := sourceUltravioletMultilinear_basis_norm_le F m c v
      by_cases hv : m = coefficientRgSourceTupleMultiIndex v
      · rw [ite_eq_left hv] at hcoeff
        rw [← hv]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hcoeff)
      · simp only [ite_eq_right hv, norm_le_zero_iff] at hcoeff
        simp [hcoeff]
    · intro e _ hne
      have hbad : ∃ i, e i ≠ v i := by
        by_contra! h
        exact hne (funext h)
      obtain ⟨i, hi⟩ := hbad
      have hzero : sourceMonomialMultilinear F m (fun i => Pi.single (e i) 1) = 0 := by
        simp only [sourceMonomialMultilinear, ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiAlgebra_apply]
        apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
        rw [dite_eq_left (v i).property]
        change (Pi.single (e i) 1 : CoefficientRgFiniteSource F) (v i) = 0
        exact Pi.single_eq_of_ne (fun he => hi he.symm) _
      simp [sourceUltravioletMultilinear, hF, hzero]
    · simp
  · simp [sourceUltravioletMultilinear, hF]

/-- The sum of the absolute ordered Taylor coefficients of one degree
uses each source multi-index only once. An arbitrary nonnegative
weight on multiplicities, such as the marked tree weight, passes
through the permutation average (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgFirstStepUltravioletSource_weightedTaylorSum_le
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) {R : ℝ} (hR : 0 < R)
    (hcoeff : Summable fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else
        ‖w ∅ m‖ * R ^ m.toMultiset.toList.length)
    (n : ℕ) (B : CoefficientRgFirstStepPlanarMultiIndex → ℝ≥0∞) :
    (∑ e : Fin n → F, B (coefficientRgSourceTupleMultiIndex e) * ENNReal.ofReal
      ‖coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource w F) e‖) ≤
      ∑' μ : {m : CoefficientRgFirstStepPlanarMultiIndex // m.toMultiset.toList.length = n},
        B μ.val * ENNReal.ofReal ‖w ∅ μ.val‖ := by
  let c (m : CoefficientRgFirstStepPlanarMultiIndex) := if m = 0 then 0 else w ∅ m
  let τ (j : ℕ) := {m : CoefficientRgFirstStepPlanarMultiIndex // sourceMonomialDegree m = j}
  let L (j : ℕ) (a : τ j) : ContinuousMultilinearMap ℂ (fun _ : Fin j =>
    CoefficientRgFiniteSource F) ℂ := a.property ▸ sourceUltravioletMultilinear F a.val c
  obtain ⟨hp, hL⟩ := ultravioletPowerSeries_with_orderedCoefficients w F hR hcoeff
  change HasFPowerSeriesOnBall (𝕜 := ℂ) _ (fun j => ∑' a : τ j, L j a) 0 _ at hp
  change Summable (fun a : Σ j, τ j => ‖L a.1 a.2‖ * R ^ a.1) at hL
  have hn : Summable (fun a : τ n => ‖L n a‖) := by
    have hh := ((summable_sigma_of_nonneg (f := fun a : Σ j, τ j =>
      ‖L a.1 a.2‖ * R ^ a.1) (fun _ => by positivity)).mp hL).1 n
    simpa only [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), mul_one] using
      hh.mul_right (R ^ n)⁻¹
  let eval (a : τ n) (e : Fin n → F) := L n a (fun i => Pi.single (e i) 1)
  have heval (e : Fin n → F) : Summable (fun a : τ n => ‖eval a e‖) := by
    let v (i : Fin n) : CoefficientRgFiniteSource F := Pi.single (e i) 1
    exact (hn.mul_right (∏ i, ‖v i‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun a => (L n a).le_opNorm v)
  let b (e : Fin n → F) := B (coefficientRgSourceTupleMultiIndex e)
  let mass (e : Fin n → F) := b e * (∑' a : τ n, ENNReal.ofReal ‖eval a e‖)
  have hperm (σ : Equiv.Perm (Fin n)) :
      (∑ e : Fin n → F, b e * ∑' a : τ n, ENNReal.ofReal ‖eval a (e ∘ σ)‖) =
        ∑ e : Fin n → F, mass e := by
    have he (e : Fin n → F) : b e = b (e ∘ σ) :=
      congrArg B (coefficientRgSourceTupleMultiIndex_perm e σ).symm
    calc
      _ = ∑ e : Fin n → F, mass (e ∘ σ) :=
        Finset.sum_congr rfl (fun e _ => congrArg (· * _) (he e))
      _ = _ := (Equiv.arrowCongr σ.symm (Equiv.refl F)).sum_comp mass
  have hpoint (e : Fin n → F) :
      ENNReal.ofReal ‖coefficientRgSourceTaylorReadout
        (coefficientRgFirstStepUltravioletSource w F) e‖ ≤
        (Nat.factorial n : ℝ≥0∞)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), ∑' a : τ n, ENNReal.ofReal ‖eval a (e ∘ σ)‖ := by
    have he (f : Fin n → F) :
        ENNReal.ofReal ‖(∑' a : τ n, L n a) (fun i => Pi.single (f i) 1)‖ ≤
          ∑' a : τ n, ENNReal.ofReal ‖eval a f‖ := by
      rw [← (ContinuousMultilinearMap.hasSum_eval hn.of_norm.hasSum _).tsum_eq,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (heval f)]
      exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (heval f))
    unfold coefficientRgSourceTaylorReadout
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace, norm_mul, norm_inv, Complex.norm_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
    refine mul_le_mul' le_rfl ?_
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    exact Finset.sum_le_sum (fun σ _ => he (e ∘ σ))
  change (∑ e : Fin n → F, b e * _) ≤ _
  calc
    _ ≤ ∑ e : Fin n → F, b e * ((Nat.factorial n : ℝ≥0∞)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ∑' a : τ n, ENNReal.ofReal ‖eval a (e ∘ σ)‖) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul' le_rfl (hpoint e))
    _ = ∑ e : Fin n → F, mass e := by
      simp_rw [mul_left_comm (b _) ((Nat.factorial n : ℝ≥0∞)⁻¹)]
      rw [← Finset.mul_sum]
      simp_rw [Finset.mul_sum _ _ (b _)]
      rw [Finset.sum_comm]
      simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      exact ENNReal.inv_mul_cancel_left (by positivity) (ENNReal.natCast_ne_top _)
    _ = ∑' a : τ n, ∑ e : Fin n → F, b e * ENNReal.ofReal ‖eval a e‖ := by
      calc
        _ = ∑' e : Fin n → F, ∑' a : τ n, b e * ENNReal.ofReal ‖eval a e‖ := by
          rw [tsum_fintype]
          exact Finset.sum_congr rfl (fun e _ => ENNReal.tsum_mul_left.symm)
        _ = _ := by rw [ENNReal.tsum_comm]; simp only [tsum_fintype]
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro a
      apply (sourceUltravioletMultilinear_sum_basis_norm_le F a.val c B a.property).trans
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by
        by_cases hz : a.val = 0 <;> simp [c, hz]))

/-- At fixed fermion coordinates the first running child has a weighted
absolute sum over its ordered source labels. Its bound is the actual
multi-index mass in the marked initial norm. In particular the sum
has no additional factorial in the number of source labels
(the proof of Lemma 5.32 [`lem:marked-source-comparison`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgFirstStepSourceField_weightedTaylorSum_le_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (F : Finset CoefficientRgEdge)
    (k : ℕ) (α : Fin (k + 1) → JetLeg) (x : Fin (k + 1) → ℤ × ℤ)
    (n : ℕ) (B : CoefficientRgFirstStepPlanarMultiIndex → ℝ≥0∞) :
    let S := Finset.univ.image (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i))
    (∑ e : Fin n → F, B (coefficientRgSourceTupleMultiIndex e) * ENNReal.ofReal
      ‖coefficientRgSourceTaylorReadout
        (fun A : CoefficientRgFiniteSource F => coefficientRgFirstStepSourceField w p A
          (k + 1) α x) e‖) ≤
      ∑' μ : {m : CoefficientRgFirstStepPlanarMultiIndex // m.toMultiset.toList.length = n},
        B μ.val * ENNReal.ofReal ‖w S μ.val‖ := by
  let occ := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
  intro S
  by_cases hjet : 2 ≤ k + 1 ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · by_cases hocc : Function.Injective occ
    · have hS : S.Nonempty := ⟨occ 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      let wS : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ := fun _ m => w S m
      let t := initialEndpoint_orderingSign occ * infraredFermiPhase p (fun i => (α i).1) x
      have hfield : (fun A : CoefficientRgFiniteSource F =>
          coefficientRgFirstStepSourceField w p A (k + 1) α x) =
          fun A => t • coefficientRgFirstStepUltravioletSource wS F A := by
        funext A
        simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left hjet,
          coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport,
          coefficientRgFirstStepUltravioletSource, smul_eq_mul, t]
        have hwS : coefficientRgFirstStepSourcePart wS A ∅ =
            coefficientRgFirstStepSourcePart w A S := by
          rfl
        rw [hwS]
        calc
          _ = initialEndpoint_orderingSign occ * coefficientRgFirstStepSourcePart w A S *
              infraredFermiPhase p (fun i => (α i).1) x := by
            apply congrArg (fun T => initialEndpoint_orderingSign occ *
              coefficientRgFirstStepSourcePart w A T * infraredFermiPhase p (fun i => (α i).1) x)
            ext u
            simp only [S, Finset.mem_image]
          _ = _ := by ring
      have ht : ‖t‖ = 1 := by
        obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign occ hocc
        simp only [t, norm_mul, infraredFermiPhase_norm, mul_one, hσ]
        rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
      have hsum := coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c ρ h S hS F
      have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
      obtain ⟨P, hp⟩ :=
        coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
          wS F hr hsum
      have he (e : Fin n → F) :
          ‖coefficientRgSourceTaylorReadout
            (fun A : CoefficientRgFiniteSource F => coefficientRgFirstStepSourceField w p A
              (k + 1) α x) e‖ =
          ‖coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource wS F) e‖ := by
        rw [hfield]
        unfold coefficientRgSourceTaylorReadout
        rw [iteratedFDeriv_const_smul_apply' hp.analyticAt.contDiffAt]
        simp only [smul_apply, smul_eq_mul, norm_mul, ht, one_mul]
      simp only [he]
      exact coefficientRgFirstStepUltravioletSource_weightedTaylorSum_le wS F hr hsum n B
    · have hfield : (fun A : CoefficientRgFiniteSource F =>
          coefficientRgFirstStepSourceField w p A (k + 1) α x) = fun _ => 0 := by
        funext A
        simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left hjet,
          coefficientRgTorusFirstStepOrderedBulkKernel]
        rw [initialEndpoint_orderedSupport_repeated _ _ hocc, zero_mul]
      simp [hfield, coefficientRgSourceTaylorReadout]
  · have hfield : (fun A : CoefficientRgFiniteSource F =>
        coefficientRgFirstStepSourceField w p A (k + 1) α x) = fun _ => 0 := by
      funext A
      simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_right hjet]
    simp [hfield, coefficientRgSourceTaylorReadout]

end TiltedIsing.Impl.RG

end

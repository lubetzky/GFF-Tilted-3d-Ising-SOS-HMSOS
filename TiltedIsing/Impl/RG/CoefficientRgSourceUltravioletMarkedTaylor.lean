-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTaylor
public import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTreeLength
import Mathlib.Tactic

/-! # Taylor data of the marked first integration -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal NNReal

/-- The field-free coefficients supported on a finite source set sum
absolutely at the marked radius. Each nonzero term has a source anchor
in that set, so the finite sum of the anchored rows controls the series
at the original radius (Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgUltraviolet_summable_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (F : Finset CoefficientRgEdge) :
    Summable fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else
        ‖w ∅ m‖ * (ρ : ℝ) ^ m.toMultiset.toList.length := by
  classical
  let mass (m : FirstBulkSourceMultiIndex) :=
    ‖w ∅ m‖ * (ρ : ℝ) ^ firstBulkSourceDegree m
  have hmass (m : FirstBulkSourceMultiIndex) : 0 ≤ mass m := by
    dsimp [mass]
    positivity
  let row (x : FieldOccurrence) (m : FirstBulkSourceMultiIndex) :=
    if x ∈ firstBulkSourceMarkedSupport ∅ m then mass m else 0
  have hrow (x : FieldOccurrence) (m : FirstBulkSourceMultiIndex) : 0 ≤ row x m := by
    unfold row
    split <;> first | exact hmass m | exact le_rfl
  have hsum (x : FieldOccurrence) : Summable (row x) := by
    have hbound : (∑' m, ENNReal.ofReal (row x m)) ≤ firstBulkSourceMarkedNorm w a c ρ := by
      unfold firstBulkSourceMarkedNorm
      refine le_trans ?_ (le_iSup _ x)
      refine le_trans ?_ (ENNReal.le_tsum ∅)
      apply ENNReal.tsum_le_tsum
      intro m
      by_cases hx : x ∈ firstBulkSourceMarkedSupport ∅ m
      · have htree := (Real.sqrt_nonneg _).trans
          (sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength hx hx)
        simp only [row, hx, ite_true, Finset.card_empty, pow_zero, mul_one]
        apply ENNReal.ofReal_le_ofReal
        exact le_mul_of_one_le_right (hmass m)
          (Real.one_le_exp (mul_nonneg a.property.le htree))
      · simp [row, hx]
    simpa only [ENNReal.toReal_ofReal (hrow x _)] using
      ENNReal.summable_toReal (hbound.trans_lt h).ne
  let anchor (e : CoefficientRgEdge) := firstTreePlanarOccurrence (Lozenge.blackVertex e.1)
  have htotal : Summable fun m => ∑ e ∈ F, row (anchor e) m := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert e F he ih =>
      simpa only [Finset.sum_insert he] using (hsum (anchor e)).add ih
  apply htotal.of_nonneg_of_le (fun m => by split <;> positivity)
  intro m
  by_cases hbad : m = 0 ∨ ¬ m.support ⊆ F
  · rw [ite_eq_left hbad]
    exact Finset.sum_nonneg fun e _ => hrow (anchor e) m
  · rw [ite_eq_right hbad]
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun hz => hbad (Or.inl (Finsupp.support_eq_empty.mp hz)))
    have heF : e ∈ F := by
      by_contra hn
      exact hbad (Or.inr (fun hF => hn (hF he)))
    have hanchor : anchor e ∈ firstBulkSourceMarkedSupport ∅ m :=
      (mem_firstBulkSourceMarkedSupport _ _ _).mpr
        (Or.inr ⟨e, Finsupp.mem_support_iff.mp he, by simp [anchor, firstBulkSourceEdgeOccurrences]⟩)
    have hlen : m.toMultiset.toList.length = firstBulkSourceDegree m := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      rfl
    rw [hlen]
    change mass m ≤ _
    rw [← show row (anchor e) m = mass m by simp [row, hanchor]]
    exact Finset.single_le_sum (fun f _ => hrow (anchor f) m) heF

/-- A common marked radius yields a Taylor series for the actual
ultraviolet term on every finite source set (§5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgUltraviolet_hasPowerSeries_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤) :
    ∀ F, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (coefficientRgFirstStepUltravioletSource w F) p 0 (ENNReal.ofReal (ρ : ℝ)) :=
  fun F => coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
    w F (by exact_mod_cast hρ) (coefficientRgUltraviolet_summable_of_markedNorm w a c ρ h F)

/-- The actual ultraviolet Taylor readout has a position-independent
coefficient constant and retains the stretched exponential in the full
source diameter. The prefactor absorbs the marked mass once when the
source degree is positive (Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgUltraviolet_tuple_le_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    {B : ℝ} (h : firstBulkSourceMarkedNorm w a c ρ ≤ ENNReal.ofReal B)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    ‖coefficientRgSourceTupleReadout (coefficientRgFirstStepUltravioletSource w) e‖ ≤
      (max 1 B * (ρ : ℝ)⁻¹) ^ m *
        Real.exp (-a.val * Real.sqrt (coefficientRgEdgeTupleDiameter e)) := by
  classical
  by_cases hm : m = 0
  · subst m
    simp [coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout,
      coefficientRgFirstStepUltravioletSource_zero, coefficientRgEdgeTupleDiameter]
  let F := coefficientRgSourceTupleSupport e
  let u (i : Fin m) : F := ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩
  let n := coefficientRgSourceTupleMultiIndex u
  have hdegree : firstBulkSourceDegree n = m := by
    change (↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp.sum (fun _ => id) = m
    rw [Multiset.toFinsupp_sum_eq]
    simp
  have hmark (i : Fin m) : n (e i) ≠ 0 := by
    change (↑(List.ofFn fun i => e i) : Multiset CoefficientRgEdge).toFinsupp (e i) ≠ 0
    rw [Multiset.toFinsupp_apply, Multiset.count_ne_zero]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have hnonempty : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := by
    let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    exact ⟨(i, i), Finset.mem_univ _⟩
  rw [coefficientRgEdgeTupleDiameter, dite_eq_right hm]
  obtain ⟨ij, _, hij⟩ := Finset.exists_mem_eq_sup' hnonempty
    (fun ij => Real.sqrt ((((e ij.1).1.1 - (e ij.2).1.1 : ℤ) : ℝ) ^ 2 +
      (((e ij.1).1.2 - (e ij.2).1.2 : ℤ) : ℝ) ^ 2))
  rw [hij]
  have hR : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  change ‖coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource w F) u‖ ≤ _
  refine (norm_coefficientRgUltravioletTaylorReadout_le_of_weightedCoefficients w F hR
    (coefficientRgUltraviolet_summable_of_markedNorm w a c ρ
      (h.trans_lt ENNReal.ofReal_lt_top) F) u).trans ?_
  have hbase := norm_firstBulkSourceOnlyCoefficient_le_of_markedNorm_and_anchors w a c ρ hρ
    (B := max 1 B) (zero_le_one.trans (le_max_left _ _))
    (h.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) (hmark ij.1) (hmark ij.2)
  dsimp only at hbase
  rw [hdegree] at hbase
  refine hbase.trans ?_
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ (le_max_left (1 : ℝ) B) hm

/-- At the fixed scale of the matched cutoff the ultraviolet spatial
constant uses the same dimensionless distance as the running shells
(Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgUltraviolet_tuple_scaled_le_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    {B : ℝ} (h : firstBulkSourceMarkedNorm w a c ρ ≤ ENNReal.ofReal B)
    {s : ℝ} (hs : 0 < s) {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    ‖coefficientRgSourceTupleReadout (coefficientRgFirstStepUltravioletSource w) e‖ ≤
      (max 1 B * (ρ : ℝ)⁻¹) ^ m *
        Real.exp (-(a.val / Real.sqrt s) *
          Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) := by
  rw [Real.sqrt_mul hs.le]
  have he :
      -(a.val / Real.sqrt s) * (Real.sqrt s * Real.sqrt (coefficientRgEdgeTupleDiameter e)) =
        -a.val * Real.sqrt (coefficientRgEdgeTupleDiameter e) := by
    rw [← mul_assoc, neg_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 hs).ne']
  rw [he]
  exact coefficientRgUltraviolet_tuple_le_of_markedNorm w a c ρ hρ h e

end TiltedIsing.Impl.RG

end

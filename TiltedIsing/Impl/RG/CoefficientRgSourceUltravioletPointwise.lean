-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport
import Mathlib.Tactic

/-! # Extracting ultraviolet source-only coefficients from the marked norm -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal NNReal

/-- For a nonzero source multiplicity, the marked norm controls the
individual field-free coefficient at the same radius and tree weight.
The anchor is supplied by any positively marked edge, even though the
retained field set is empty (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem norm_firstBulkSourceOnlyCoefficient_le_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ) {B : ℝ} (hB : 0 ≤ B)
    (h : firstBulkSourceMarkedNorm w a c ρ ≤ ENNReal.ofReal B)
    {m : FirstBulkSourceMultiIndex} (hm : m ≠ 0) :
    ‖w ∅ m‖ ≤ B * (ρ : ℝ)⁻¹ ^ firstBulkSourceDegree m *
      Real.exp (-a.val * anchoredTreeLength (firstBulkSourceMarkedSupport ∅ m)) := by
  classical
  have hs : m.support.Nonempty := by
    by_contra hn
    exact hm (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨e, he⟩ := hs
  let x := firstTreePlanarOccurrence (Lozenge.blackVertex e.1)
  have hx : x ∈ firstBulkSourceMarkedSupport ∅ m := by
    apply (mem_firstBulkSourceMarkedSupport _ _ _).mpr
    exact Or.inr ⟨e, Finsupp.mem_support_iff.mp he, by simp [x, firstBulkSourceEdgeOccurrences]⟩
  let term (S : Finset FieldOccurrence) (n : FirstBulkSourceMultiIndex) : ℝ≥0∞ :=
    if x ∈ firstBulkSourceMarkedSupport S n then ENNReal.ofReal
      (‖w S n‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree n *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S n))) else 0
  have ht : term ∅ m ≤ ENNReal.ofReal B :=
    (ENNReal.le_tsum m).trans ((ENNReal.le_tsum (f := fun S => ∑' n, term S n) ∅).trans
      ((le_iSup (fun y : FieldOccurrence => ∑' S : Finset FieldOccurrence,
        ∑' n : FirstBulkSourceMultiIndex,
          if y ∈ firstBulkSourceMarkedSupport S n then ENNReal.ofReal
            (‖w S n‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree n *
              Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S n)))
          else 0) x).trans h))
  have ht' : ‖w ∅ m‖ * (ρ : ℝ) ^ firstBulkSourceDegree m *
      Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport ∅ m)) ≤ B := by
    rw [show term ∅ m = ENNReal.ofReal (‖w ∅ m‖ * (ρ : ℝ) ^ firstBulkSourceDegree m *
      Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport ∅ m))) by
        simp [term, hx]] at ht
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp ht
  let A := a.val * anchoredTreeLength (firstBulkSourceMarkedSupport ∅ m)
  have hp : 0 < (ρ : ℝ) ^ firstBulkSourceDegree m * Real.exp A :=
    mul_pos (pow_pos (by exact_mod_cast hρ) _) (Real.exp_pos _)
  calc
    _ ≤ B / ((ρ : ℝ) ^ firstBulkSourceDegree m * Real.exp A) :=
      (le_div_iff₀ hp).mpr (by simpa only [mul_assoc, A] using ht')
    _ = _ := by rw [div_eq_mul_inv, mul_inv, inv_pow, ← Real.exp_neg, ← mul_assoc, neg_mul]

end TiltedIsing.Impl.RG
